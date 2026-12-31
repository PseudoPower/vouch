use std::collections::BTreeMap;
use std::fmt::Write as _;
use std::io::Write as _;
use std::path::Path;
use std::process::{Command, Stdio};

use crate::table::{BehaviorTableProblem, CrossConstraint, normalized_allowed_outputs};

/// Outcome of invoking an external SMT-LIB2 solver on a behavior-table script.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SmtRunOutcome {
    Sat(Vec<usize>),
    Unsat,
    Unknown(String),
    Unavailable(String),
}

/// Emits a valid, balanced-parenthesis SMT-LIB2 (`QF_LIA`) script encoding `problem`.
pub fn emit_smt2(problem: &BehaviorTableProblem) -> String {
    emit_smt2_internal(problem, None)
}

/// Emits an SMT-LIB2 (`QF_LIA`) script encoding `problem` together with a blocking assertion
/// ruling out `blocked_table`.
pub fn emit_smt2_with_blocking(problem: &BehaviorTableProblem, blocked_table: &[usize]) -> String {
    emit_smt2_internal(problem, Some(blocked_table))
}

fn emit_smt2_internal(problem: &BehaviorTableProblem, blocked_table: Option<&[usize]>) -> String {
    let mut out = String::new();
    out.push_str("(set-option :produce-models true)\n");
    out.push_str("(set-logic QF_LIA)\n");

    for i in 0..problem.num_inputs {
        let _ = writeln!(out, "(declare-const t_{i} Int)");
    }

    let allowed_per_input = normalized_allowed_outputs(problem);
    for (i, allowed) in allowed_per_input.iter().enumerate() {
        match allowed.as_slice() {
            [] => {
                out.push_str("(assert false)\n");
            }
            [only] => {
                let _ = writeln!(out, "(assert (= t_{i} {only}))");
            }
            many => {
                out.push_str("(assert (or");
                for &y in many {
                    let _ = write!(out, " (= t_{i} {y})");
                }
                out.push_str("))\n");
            }
        }
    }

    for constraint in &problem.cross_constraints {
        match constraint {
            CrossConstraint::EqualOutputs { a, b } => {
                let _ = writeln!(out, "(assert (= t_{a} t_{b}))");
            }
            CrossConstraint::NotEqualOutputs { a, b } => {
                let _ = writeln!(out, "(assert (not (= t_{a} t_{b})))");
            }
            CrossConstraint::DisallowedCombo { assignments } => match assignments.as_slice() {
                [] => {
                    out.push_str("(assert false)\n");
                }
                [(i, y)] => {
                    let _ = writeln!(out, "(assert (not (= t_{i} {y})))");
                }
                many => {
                    out.push_str("(assert (not (and");
                    for &(i, y) in many {
                        let _ = write!(out, " (= t_{i} {y})");
                    }
                    out.push_str(")))\n");
                }
            },
        }
    }

    if let Some(blocked) = blocked_table {
        match blocked {
            [] => {
                out.push_str("(assert false)\n");
            }
            [y0] => {
                let _ = writeln!(out, "(assert (not (= t_0 {y0})))");
            }
            many => {
                out.push_str("(assert (not (and");
                for (i, &y) in many.iter().enumerate() {
                    let _ = write!(out, " (= t_{i} {y})");
                }
                out.push_str(")))\n");
            }
        }
    }

    out.push_str("(check-sat)\n");
    if problem.num_inputs > 0 {
        out.push_str("(get-value (");
        for i in 0..problem.num_inputs {
            if i > 0 {
                out.push(' ');
            }
            let _ = write!(out, "t_{i}");
        }
        out.push_str("))\n");
    }
    out
}

/// Checks whether an SMT-LIB2 script has balanced parentheses (respecting `;` comments and
/// double-quoted string literals).
pub fn check_balanced_parens(script: &str) -> bool {
    let mut depth: i64 = 0;
    let mut in_string = false;
    let mut in_comment = false;
    let mut chars = script.chars().peekable();

    while let Some(ch) = chars.next() {
        if in_comment {
            if ch == '\n' {
                in_comment = false;
            }
            continue;
        }
        if in_string {
            if ch == '"' {
                // In SMT-LIB2, `""` is an escaped quote inside a string literal.
                if chars.peek() == Some(&'"') {
                    chars.next();
                } else {
                    in_string = false;
                }
            }
            continue;
        }
        match ch {
            ';' => in_comment = true,
            '"' => in_string = true,
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                if depth < 0 {
                    return false;
                }
            }
            _ => {}
        }
    }

    !in_string && depth == 0
}

/// Invokes an external SMT-LIB2 solver command on `script` via stdin and parses its stdout.
/// Returns `SmtRunOutcome::Unavailable` cleanly if the binary is missing or fails to launch.
pub fn run_smtlib_solver(cmd: &str, script: &str, num_inputs: usize) -> SmtRunOutcome {
    let mut parts = cmd.split_whitespace();
    let Some(program) = parts.next() else {
        return SmtRunOutcome::Unavailable("empty SMT-LIB2 solver command".to_string());
    };
    let extra_args: Vec<&str> = parts.collect();

    let mut command = Command::new(program);
    if extra_args.is_empty() {
        let base = Path::new(program)
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or(program);
        match base {
            "z3" => {
                command.args(["-smt2", "-in"]);
            }
            "cvc5" => {
                command.args(["--lang", "smt2"]);
            }
            _ => {}
        }
    } else {
        command.args(&extra_args);
    }

    command
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());

    let mut child = match command.spawn() {
        Ok(c) => c,
        Err(err) => {
            return SmtRunOutcome::Unavailable(format!(
                "failed to invoke SMT solver '{program}': {err}"
            ));
        }
    };

    if let Some(mut stdin) = child.stdin.take()
        && let Err(err) = stdin.write_all(script.as_bytes())
    {
        return SmtRunOutcome::Unavailable(format!(
            "failed to write SMT-LIB2 script to '{program}': {err}"
        ));
    }

    let output = match child.wait_with_output() {
        Ok(o) => o,
        Err(err) => {
            return SmtRunOutcome::Unavailable(format!(
                "failed waiting for SMT solver '{program}': {err}"
            ));
        }
    };

    let stdout = String::from_utf8_lossy(&output.stdout);
    let stderr = String::from_utf8_lossy(&output.stderr);

    match parse_smtlib_output(&stdout, num_inputs) {
        SmtRunOutcome::Unavailable(msg)
            if !output.status.success() && !stderr.trim().is_empty() =>
        {
            SmtRunOutcome::Unavailable(format!("{msg}; stderr: {}", stderr.trim()))
        }
        other => other,
    }
}

/// Parses stdout produced by an SMT-LIB2 solver in response to `(check-sat)` followed by
/// `(get-value (t_0 ... t_{n-1}))`.
pub fn parse_smtlib_output(stdout: &str, num_inputs: usize) -> SmtRunOutcome {
    let mut rest_slice = stdout;
    let status_token = loop {
        rest_slice = rest_slice.trim_start();
        if rest_slice.is_empty() {
            return SmtRunOutcome::Unavailable("SMT solver produced empty output".to_string());
        }
        if rest_slice.starts_with(';') {
            match rest_slice.find('\n') {
                Some(nl) => rest_slice = &rest_slice[nl + 1..],
                None => {
                    return SmtRunOutcome::Unavailable(
                        "SMT solver produced comment-only output".to_string(),
                    );
                }
            }
            continue;
        }
        let end = rest_slice
            .find(|c: char| c.is_whitespace() || c == '(' || c == ')')
            .unwrap_or(rest_slice.len());
        let token = &rest_slice[..end];
        rest_slice = &rest_slice[end..];
        break token;
    };

    match status_token {
        "unsat" => SmtRunOutcome::Unsat,
        "unknown" => SmtRunOutcome::Unknown("SMT solver returned unknown".to_string()),
        "sat" => {
            if num_inputs == 0 {
                return SmtRunOutcome::Sat(Vec::new());
            }
            match parse_get_value_table(rest_slice, num_inputs) {
                Ok(table) => SmtRunOutcome::Sat(table),
                Err(err) => SmtRunOutcome::Unavailable(err),
            }
        }
        other => {
            SmtRunOutcome::Unavailable(format!("unexpected SMT solver status token: '{other}'"))
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum SExpr {
    Atom(String),
    List(Vec<SExpr>),
}

fn tokenize_sexpr(input: &str) -> Result<Vec<String>, String> {
    let mut tokens = Vec::new();
    let mut chars = input.chars().peekable();
    while let Some(&ch) = chars.peek() {
        if ch.is_whitespace() {
            chars.next();
            continue;
        }
        if ch == ';' {
            for c in chars.by_ref() {
                if c == '\n' {
                    break;
                }
            }
            continue;
        }
        if ch == '(' || ch == ')' {
            tokens.push(ch.to_string());
            chars.next();
            continue;
        }
        if ch == '"' {
            chars.next();
            let mut s = String::from("\"");
            let mut closed = false;
            while let Some(c) = chars.next() {
                s.push(c);
                if c == '"' {
                    if chars.peek() == Some(&'"') {
                        s.push(chars.next().expect("peeked quote"));
                    } else {
                        closed = true;
                        break;
                    }
                }
            }
            if !closed {
                return Err("unterminated string literal in SMT solver output".to_string());
            }
            tokens.push(s);
            continue;
        }
        let mut atom = String::new();
        while let Some(&c) = chars.peek() {
            if c.is_whitespace() || c == '(' || c == ')' || c == ';' {
                break;
            }
            atom.push(c);
            chars.next();
        }
        tokens.push(atom);
    }
    Ok(tokens)
}

fn parse_sexpr(tokens: &[String], pos: &mut usize) -> Result<SExpr, String> {
    let Some(tok) = tokens.get(*pos) else {
        return Err("unexpected end of SMT solver output".to_string());
    };
    *pos += 1;
    if tok == "(" {
        let mut items = Vec::new();
        while let Some(next) = tokens.get(*pos) {
            if next == ")" {
                *pos += 1;
                return Ok(SExpr::List(items));
            }
            items.push(parse_sexpr(tokens, pos)?);
        }
        Err("unclosed '(' in SMT solver output".to_string())
    } else if tok == ")" {
        Err("unexpected ')' in SMT solver output".to_string())
    } else {
        Ok(SExpr::Atom(tok.clone()))
    }
}

fn parse_get_value_table(rest: &str, num_inputs: usize) -> Result<Vec<usize>, String> {
    let tokens = tokenize_sexpr(rest)?;
    if tokens.is_empty() {
        return Err("missing (get-value ...) response after sat".to_string());
    }
    let mut pos = 0;
    let expr = parse_sexpr(&tokens, &mut pos)?;
    let SExpr::List(pairs) = expr else {
        return Err("expected S-expression list from (get-value ...)".to_string());
    };

    let mut values: BTreeMap<usize, usize> = BTreeMap::new();
    for pair in pairs {
        let SExpr::List(items) = pair else {
            return Err("expected (var value) pair in (get-value ...)".to_string());
        };
        if items.len() != 2 {
            return Err("expected 2-element (var value) pair in (get-value ...)".to_string());
        }
        let SExpr::Atom(name) = &items[0] else {
            return Err("expected variable name atom in (get-value ...)".to_string());
        };
        let Some(idx_str) = name.strip_prefix("t_") else {
            return Err(format!(
                "unexpected variable name '{name}' in (get-value ...)"
            ));
        };
        let idx: usize = idx_str
            .parse()
            .map_err(|_| format!("invalid input index in variable '{name}'"))?;

        let val: usize = match &items[1] {
            SExpr::Atom(num) => num
                .parse()
                .map_err(|_| format!("non-integer or negative value '{num}' for '{name}'"))?,
            SExpr::List(_) => {
                return Err(format!("expected non-negative integer value for '{name}'"));
            }
        };
        values.insert(idx, val);
    }

    let mut table = Vec::with_capacity(num_inputs);
    for i in 0..num_inputs {
        let Some(&v) = values.get(&i) else {
            return Err(format!("missing assignment for t_{i} in SMT solver output"));
        };
        table.push(v);
    }
    Ok(table)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn emit_smt2_balanced_parens_and_syntax() {
        let problem = BehaviorTableProblem {
            num_inputs: 3,
            num_outputs: 3,
            allowed_outputs: vec![vec![1], vec![0, 2], vec![0, 1, 2]],
            cross_constraints: vec![
                CrossConstraint::EqualOutputs { a: 0, b: 2 },
                CrossConstraint::NotEqualOutputs { a: 1, b: 2 },
                CrossConstraint::DisallowedCombo {
                    assignments: vec![(0, 1), (1, 0)],
                },
            ],
            output_exhausts_type: true,
        };

        let script = emit_smt2(&problem);
        assert!(check_balanced_parens(&script));
        assert!(script.contains("(set-option :produce-models true)"));
        assert!(script.contains("(set-logic QF_LIA)"));
        assert!(script.contains("(declare-const t_0 Int)"));
        assert!(script.contains("(declare-const t_1 Int)"));
        assert!(script.contains("(declare-const t_2 Int)"));
        assert!(script.contains("(assert (= t_0 1))"));
        assert!(script.contains("(assert (or (= t_1 0) (= t_1 2)))"));
        assert!(script.contains("(assert (= t_0 t_2))"));
        assert!(script.contains("(assert (not (= t_1 t_2)))"));
        assert!(script.contains("(assert (not (and (= t_0 1) (= t_1 0))))"));
        assert!(script.contains("(check-sat)"));
        assert!(script.contains("(get-value (t_0 t_1 t_2))"));

        let blocked = emit_smt2_with_blocking(&problem, &[1, 2, 1]);
        assert!(check_balanced_parens(&blocked));
        assert!(blocked.contains("(assert (not (and (= t_0 1) (= t_1 2) (= t_2 1))))"));
    }

    #[test]
    fn emit_smt2_empty_domain_and_zero_inputs() {
        let empty_dom = BehaviorTableProblem {
            num_inputs: 1,
            num_outputs: 2,
            allowed_outputs: vec![vec![]],
            cross_constraints: vec![],
            output_exhausts_type: true,
        };
        let script = emit_smt2(&empty_dom);
        assert!(check_balanced_parens(&script));
        assert!(script.contains("(assert false)"));

        let zero_in = BehaviorTableProblem {
            num_inputs: 0,
            num_outputs: 2,
            allowed_outputs: vec![],
            cross_constraints: vec![],
            output_exhausts_type: true,
        };
        let script0 = emit_smt2(&zero_in);
        assert!(check_balanced_parens(&script0));
        assert!(!script0.contains("(get-value"));

        let blocked0 = emit_smt2_with_blocking(&zero_in, &[]);
        assert!(check_balanced_parens(&blocked0));
        assert!(blocked0.contains("(assert false)"));
    }

    #[test]
    fn parse_smtlib_output_variants() {
        let z3_sat = "sat\n((t_0 2)\n (t_1 0)\n (t_2 1))\n";
        assert_eq!(
            parse_smtlib_output(z3_sat, 3),
            SmtRunOutcome::Sat(vec![2, 0, 1])
        );

        let cvc5_sat = "sat\n((t_1 1) (t_0 0))\n";
        assert_eq!(
            parse_smtlib_output(cvc5_sat, 2),
            SmtRunOutcome::Sat(vec![0, 1])
        );

        let unsat_with_err = "unsat\n(error \"line 10 column 10: model is not available\")\n";
        assert_eq!(parse_smtlib_output(unsat_with_err, 3), SmtRunOutcome::Unsat);

        assert!(matches!(
            parse_smtlib_output("unknown\n", 2),
            SmtRunOutcome::Unknown(_)
        ));

        assert!(matches!(
            parse_smtlib_output("sat\n((t_0 1))\n", 2),
            SmtRunOutcome::Unavailable(_)
        ));

        assert_eq!(parse_smtlib_output("sat\n", 0), SmtRunOutcome::Sat(vec![]));
    }

    #[test]
    fn paren_checker_handles_comments_and_strings() {
        assert!(check_balanced_parens(
            "(assert true) ; ) unmatched in comment\n"
        ));
        assert!(check_balanced_parens("(echo \"unmatched ( in string\")"));
        assert!(!check_balanced_parens("(assert (= t_0 1)"));
        assert!(!check_balanced_parens(")(assert true)"));
    }

    #[test]
    fn run_smtlib_solver_missing_binary_is_unavailable() {
        let outcome =
            run_smtlib_solver("definitely-missing-smt-solver-bin-12345", "(check-sat)", 0);
        assert!(matches!(outcome, SmtRunOutcome::Unavailable(_)));
    }
}
