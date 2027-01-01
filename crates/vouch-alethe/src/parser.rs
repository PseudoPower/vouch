use std::collections::BTreeSet;

use num_bigint::BigInt;
use num_traits::{Signed, Zero};

use crate::ast::{AletheCommand, AletheProof, AnchorArg, SExpr, Span};
use crate::error::AletheError;

/// Maximum permitted S-expression nesting depth to guarantee stack safety on adversarial input.
pub const MAX_SEXPR_DEPTH: usize = 512;

#[derive(Debug, Clone)]
enum TokenKind {
    LParen,
    RParen,
    Symbol(String),
    Numeral(BigInt),
    Rational(BigInt, BigInt),
    StringLit(String),
}

#[derive(Debug, Clone)]
struct Token {
    kind: TokenKind,
    span: Span,
}

#[derive(Debug, Clone)]
struct SpannedSExpr {
    expr: SExpr,
    span: Span,
}

fn parse_err(span: Span, message: impl Into<String>) -> AletheError {
    AletheError::ParseError {
        line: span.line,
        col: span.col,
        message: message.into(),
    }
}

fn tokenize(src: &str) -> Result<Vec<Token>, AletheError> {
    let mut tokens = Vec::new();
    let bytes = src.as_bytes();
    let len = bytes.len();
    let mut i = 0;
    let mut line = 1usize;
    let mut col = 1usize;

    let advance_char = |idx: &mut usize, line: &mut usize, col: &mut usize| -> Option<char> {
        if *idx >= len {
            return None;
        }
        let ch = src[*idx..].chars().next()?;
        *idx += ch.len_utf8();
        if ch == '\n' {
            *line += 1;
            *col = 1;
        } else {
            *col += 1;
        }
        Some(ch)
    };

    while i < len {
        let Some(ch) = src[i..].chars().next() else {
            return Err(parse_err(
                Span { line, col },
                "invalid UTF-8 boundary in Alethe input",
            ));
        };
        if ch.is_whitespace() {
            advance_char(&mut i, &mut line, &mut col);
            continue;
        }
        if ch == ';' {
            while let Some(c) = advance_char(&mut i, &mut line, &mut col) {
                if c == '\n' {
                    break;
                }
            }
            continue;
        }

        let start = Span { line, col };
        match ch {
            '(' => {
                advance_char(&mut i, &mut line, &mut col);
                tokens.push(Token {
                    kind: TokenKind::LParen,
                    span: start,
                });
            }
            ')' => {
                advance_char(&mut i, &mut line, &mut col);
                tokens.push(Token {
                    kind: TokenKind::RParen,
                    span: start,
                });
            }
            '|' => {
                advance_char(&mut i, &mut line, &mut col);
                let mut sym = String::new();
                let mut closed = false;
                while let Some(c) = advance_char(&mut i, &mut line, &mut col) {
                    if c == '|' {
                        closed = true;
                        break;
                    }
                    if c == '\\' {
                        return Err(parse_err(
                            Span { line, col },
                            "backslash is not allowed inside SMT-LIB2 quoted symbol `|...|`",
                        ));
                    }
                    sym.push(c);
                }
                if !closed {
                    return Err(parse_err(start, "unterminated quoted symbol `|...|`"));
                }
                tokens.push(Token {
                    kind: TokenKind::Symbol(sym),
                    span: start,
                });
            }
            '"' => {
                advance_char(&mut i, &mut line, &mut col);
                let mut s = String::new();
                let mut closed = false;
                while let Some(c) = advance_char(&mut i, &mut line, &mut col) {
                    if c == '"' {
                        if i < len && src[i..].starts_with('"') {
                            advance_char(&mut i, &mut line, &mut col);
                            s.push('"');
                        } else {
                            closed = true;
                            break;
                        }
                    } else {
                        s.push(c);
                    }
                }
                if !closed {
                    return Err(parse_err(start, "unterminated string literal"));
                }
                tokens.push(Token {
                    kind: TokenKind::StringLit(s),
                    span: start,
                });
            }
            _ => {
                let mut raw = String::new();
                while i < len {
                    let Some(c) = src[i..].chars().next() else {
                        return Err(parse_err(
                            Span { line, col },
                            "invalid UTF-8 boundary in Alethe input",
                        ));
                    };
                    if c.is_whitespace() || matches!(c, '(' | ')' | ';' | '"' | '|') {
                        break;
                    }
                    advance_char(&mut i, &mut line, &mut col);
                    raw.push(c);
                }
                if raw.is_empty() {
                    return Err(parse_err(start, format!("unexpected character '{ch}'")));
                }
                let kind = classify_atom(&raw, start)?;
                tokens.push(Token { kind, span: start });
            }
        }
    }

    Ok(tokens)
}

fn classify_atom(raw: &str, span: Span) -> Result<TokenKind, AletheError> {
    if raw == "-" || raw == "/" {
        return Ok(TokenKind::Symbol(raw.to_string()));
    }

    // Integer numeral: `[0-9]+` or `-[0-9]+`
    let (neg, unsigned) = match raw.strip_prefix('-') {
        Some(rest) if !rest.is_empty() => (true, rest),
        _ => (false, raw),
    };

    if !unsigned.is_empty() && unsigned.bytes().all(|b| b.is_ascii_digit()) {
        let mut n = unsigned
            .parse::<BigInt>()
            .map_err(|_| parse_err(span, format!("invalid integer numeral '{raw}'")))?;
        if neg {
            n = -n;
        }
        return Ok(TokenKind::Numeral(n));
    }

    // Rational literal `p/q` or `-p/q`
    if let Some((num_s, den_s)) = unsigned.split_once('/')
        && !num_s.is_empty()
        && !den_s.is_empty()
        && num_s.bytes().all(|b| b.is_ascii_digit())
        && den_s.bytes().all(|b| b.is_ascii_digit())
    {
        let mut num = num_s
            .parse::<BigInt>()
            .map_err(|_| parse_err(span, format!("invalid rational numerator in '{raw}'")))?;
        let den = den_s
            .parse::<BigInt>()
            .map_err(|_| parse_err(span, format!("invalid rational denominator in '{raw}'")))?;
        if den.is_zero() || !den.is_positive() {
            return Err(parse_err(
                span,
                format!("rational literal '{raw}' has zero denominator"),
            ));
        }
        if neg {
            num = -num;
        }
        return Ok(TokenKind::Rational(num, den));
    }

    // Decimal literal `a.b` or `-a.b` -> exact rational
    if let Some((int_s, frac_s)) = unsigned.split_once('.')
        && !int_s.is_empty()
        && !frac_s.is_empty()
        && int_s.bytes().all(|b| b.is_ascii_digit())
        && frac_s.bytes().all(|b| b.is_ascii_digit())
    {
        let combined = format!("{int_s}{frac_s}");
        let mut num = combined
            .parse::<BigInt>()
            .map_err(|_| parse_err(span, format!("invalid decimal literal '{raw}'")))?;
        let den = BigInt::from(10u8).pow(frac_s.len() as u32);
        if neg {
            num = -num;
        }
        return Ok(TokenKind::Rational(num, den));
    }

    Ok(TokenKind::Symbol(raw.to_string()))
}

fn parse_sexprs(tokens: &[Token]) -> Result<Vec<SpannedSExpr>, AletheError> {
    let mut top = Vec::new();
    let mut stack: Vec<(Span, Vec<SExpr>)> = Vec::new();

    for tok in tokens {
        match &tok.kind {
            TokenKind::LParen => {
                if stack.len() >= MAX_SEXPR_DEPTH {
                    return Err(parse_err(
                        tok.span,
                        format!(
                            "S-expression nesting depth exceeds maximum limit ({MAX_SEXPR_DEPTH})"
                        ),
                    ));
                }
                stack.push((tok.span, Vec::new()));
            }
            TokenKind::RParen => {
                let Some((open_span, items)) = stack.pop() else {
                    return Err(parse_err(tok.span, "unexpected closing parenthesis `)`"));
                };
                let expr = SExpr::List(items);
                if let Some((_, parent)) = stack.last_mut() {
                    parent.push(expr);
                } else {
                    top.push(SpannedSExpr {
                        expr,
                        span: open_span,
                    });
                }
            }
            TokenKind::Symbol(s) => {
                let expr = SExpr::Symbol(s.clone());
                if let Some((_, parent)) = stack.last_mut() {
                    parent.push(expr);
                } else {
                    top.push(SpannedSExpr {
                        expr,
                        span: tok.span,
                    });
                }
            }
            TokenKind::Numeral(n) => {
                let expr = SExpr::Numeral(n.clone());
                if let Some((_, parent)) = stack.last_mut() {
                    parent.push(expr);
                } else {
                    top.push(SpannedSExpr {
                        expr,
                        span: tok.span,
                    });
                }
            }
            TokenKind::Rational(p, q) => {
                let expr = SExpr::Rational(p.clone(), q.clone());
                if let Some((_, parent)) = stack.last_mut() {
                    parent.push(expr);
                } else {
                    top.push(SpannedSExpr {
                        expr,
                        span: tok.span,
                    });
                }
            }
            TokenKind::StringLit(s) => {
                let expr = SExpr::StringLit(s.clone());
                if let Some((_, parent)) = stack.last_mut() {
                    parent.push(expr);
                } else {
                    top.push(SpannedSExpr {
                        expr,
                        span: tok.span,
                    });
                }
            }
        }
    }

    if let Some((open_span, _)) = stack.last() {
        return Err(parse_err(
            *open_span,
            "unclosed opening parenthesis `(` at end of input",
        ));
    }

    Ok(top)
}

fn is_unsat_header(item: &SpannedSExpr) -> bool {
    match &item.expr {
        SExpr::Symbol(s) => s == "unsat",
        SExpr::List(items) if items.len() == 1 => items[0].as_symbol() == Some("unsat"),
        _ => false,
    }
}

fn is_wrapped_proof_list(item: &SpannedSExpr) -> bool {
    match &item.expr {
        SExpr::List(inner) => inner
            .first()
            .is_some_and(|first| matches!(first, SExpr::List(_))),
        _ => false,
    }
}

fn unwrap_wrapped_proof(form: SpannedSExpr) -> Result<Vec<SpannedSExpr>, AletheError> {
    let outer_span = form.span;
    let SExpr::List(inner_items) = form.expr else {
        return Err(parse_err(
            outer_span,
            "expected wrapped Alethe proof list `(...)`",
        ));
    };
    Ok(inner_items
        .into_iter()
        .map(|expr| SpannedSExpr {
            expr,
            span: outer_span,
        })
        .collect())
}

/// Parse an Alethe 2.0 proof stream and strictly validate command syntax, step ID
/// uniqueness, premise visibility (forbidding forward/cyclic references), and
/// `anchor` open/close scoping.
pub fn parse_alethe(src: &str) -> Result<AletheProof, AletheError> {
    let tokens = tokenize(src)?;
    let mut forms = parse_sexprs(&tokens)?;

    // Strip optional leading `unsat` or `(unsat)` line (standard `cvc5` output).
    if let Some(first) = forms.first()
        && is_unsat_header(first)
    {
        forms.remove(0);
    }

    // Unwrap optional outer `((assume ...) (step ...))` list emitted by `cvc5`.
    // `(get-proof)` yields one wrapped proof; `--dump-proofs` plus an SMT `(get-proof)`
    // command can emit the same wrapped proof twice. Keep the first complete proof.
    if !forms.is_empty() && forms.iter().all(is_wrapped_proof_list) {
        let first = forms.remove(0);
        forms = unwrap_wrapped_proof(first)?;
    }

    if forms.is_empty() {
        return Err(parse_err(Span { line: 1, col: 1 }, "empty Alethe proof"));
    }

    let mut commands = Vec::with_capacity(forms.len());
    let mut seen_define_funs = BTreeSet::new();
    let mut all_step_ids = BTreeSet::new();
    let mut open_anchors: Vec<(String, Span)> = Vec::new();
    let mut visible_scopes: Vec<BTreeSet<String>> = vec![BTreeSet::new()];

    let is_visible =
        |id: &str, scopes: &[BTreeSet<String>]| -> bool { scopes.iter().any(|s| s.contains(id)) };

    for form in forms {
        let span = form.span;
        let SExpr::List(items) = form.expr else {
            return Err(parse_err(
                span,
                "expected top-level Alethe command list `(...)`",
            ));
        };
        if items.is_empty() {
            return Err(parse_err(span, "empty command `()` is not valid Alethe"));
        }
        let Some(head) = items[0].as_symbol() else {
            return Err(parse_err(span, "Alethe command head must be a symbol"));
        };

        match head {
            "define-fun" => {
                let cmd = parse_define_fun(&items, span)?;
                if let AletheCommand::DefineFun { ref name, .. } = cmd
                    && !seen_define_funs.insert(name.clone())
                {
                    return Err(parse_err(span, format!("duplicate define-fun '{name}'")));
                }
                commands.push(cmd);
            }
            "assume" => {
                let (id, term) = parse_assume(&items, span)?;
                if all_step_ids.contains(&id) || open_anchors.iter().any(|(a, _)| a == &id) {
                    return Err(parse_err(span, format!("duplicate step/assume id '{id}'")));
                }
                all_step_ids.insert(id.clone());
                visible_scopes
                    .last_mut()
                    .ok_or_else(|| parse_err(span, "parser scope stack is empty"))?
                    .insert(id.clone());
                commands.push(AletheCommand::Assume { id, term });
            }
            "anchor" => {
                let (step_id, args) = parse_anchor(&items, span)?;
                if all_step_ids.contains(&step_id)
                    || open_anchors.iter().any(|(a, _)| a == &step_id)
                {
                    return Err(parse_err(
                        span,
                        format!("duplicate or already-open anchor step id '{step_id}'"),
                    ));
                }
                open_anchors.push((step_id.clone(), span));
                visible_scopes.push(BTreeSet::new());
                commands.push(AletheCommand::Anchor { step_id, args });
            }
            "step" => {
                let (id, clause, rule, premises, args) = parse_step(&items, span)?;
                let closes_innermost_anchor = open_anchors.last().is_some_and(|(a, _)| a == &id);

                if !closes_innermost_anchor {
                    if open_anchors.iter().any(|(a, _)| a == &id) {
                        let innermost = open_anchors
                            .last()
                            .map(|(anchor_id, _)| anchor_id.as_str())
                            .unwrap_or("<none>");
                        return Err(parse_err(
                            span,
                            format!(
                                "step '{id}' attempts to close an outer anchor before closing innermost anchor '{innermost}'"
                            ),
                        ));
                    }
                    if all_step_ids.contains(&id) {
                        return Err(parse_err(span, format!("duplicate step id '{id}'")));
                    }
                }

                // Every premise must already be defined in an enclosing or current scope
                // (forbidding self-references, forward references, cyclic references, and
                // references to steps from already-closed anchors).
                for prem in &premises {
                    if prem == &id {
                        return Err(AletheError::InvalidStep {
                            step_id: id.clone(),
                            message: format!("cyclic self-reference in premise '{prem}'"),
                        });
                    }
                    if !is_visible(prem, &visible_scopes) {
                        return Err(AletheError::InvalidStep {
                            step_id: id.clone(),
                            message: format!(
                                "premise '{prem}' is not in scope (unknown, forward, cyclic, or inside a closed anchor)"
                            ),
                        });
                    }
                }

                if closes_innermost_anchor {
                    open_anchors.pop();
                    visible_scopes.pop();
                }

                if !all_step_ids.insert(id.clone()) {
                    return Err(parse_err(span, format!("duplicate step id '{id}'")));
                }
                visible_scopes
                    .last_mut()
                    .ok_or_else(|| parse_err(span, "parser scope stack is empty"))?
                    .insert(id.clone());

                commands.push(AletheCommand::Step {
                    id,
                    clause,
                    rule,
                    premises,
                    args,
                });
            }
            other => {
                return Err(parse_err(
                    span,
                    format!("unsupported Alethe command '{other}'"),
                ));
            }
        }
    }

    if let Some((unclosed, open_span)) = open_anchors.last() {
        return Err(parse_err(
            *open_span,
            format!("unclosed anchor ':step {unclosed}' has no matching closing step"),
        ));
    }

    Ok(AletheProof { commands })
}

fn parse_define_fun(items: &[SExpr], span: Span) -> Result<AletheCommand, AletheError> {
    if items.len() != 5 {
        return Err(parse_err(
            span,
            format!(
                "define-fun expects 4 arguments (name params ret_sort body), got {}",
                items.len() - 1
            ),
        ));
    }
    let name = items[1]
        .as_symbol()
        .ok_or_else(|| parse_err(span, "define-fun name must be a symbol"))?
        .to_string();
    let param_list = items[2]
        .as_list()
        .ok_or_else(|| parse_err(span, "define-fun parameter list must be a list"))?;
    let mut params = Vec::with_capacity(param_list.len());
    let mut seen_params = BTreeSet::new();
    for p in param_list {
        let pair = p
            .as_list()
            .ok_or_else(|| parse_err(span, "define-fun parameter must be `(name Sort)`"))?;
        if pair.len() != 2 {
            return Err(parse_err(
                span,
                "define-fun parameter must have form `(name Sort)`",
            ));
        }
        let pname = pair[0]
            .as_symbol()
            .ok_or_else(|| parse_err(span, "define-fun parameter name must be a symbol"))?
            .to_string();
        if !seen_params.insert(pname.clone()) {
            return Err(parse_err(
                span,
                format!("duplicate parameter '{pname}' in define-fun '{name}'"),
            ));
        }
        params.push((pname, pair[1].clone()));
    }
    Ok(AletheCommand::DefineFun {
        name,
        params,
        ret_sort: items[3].clone(),
        body: items[4].clone(),
    })
}

fn parse_assume(items: &[SExpr], span: Span) -> Result<(String, SExpr), AletheError> {
    if items.len() != 3 {
        return Err(parse_err(
            span,
            format!(
                "assume expects 2 arguments (id term), got {}",
                items.len() - 1
            ),
        ));
    }
    let id = items[1]
        .as_symbol()
        .ok_or_else(|| parse_err(span, "assume id must be a symbol"))?
        .to_string();
    Ok((id, items[2].clone()))
}

fn parse_anchor(items: &[SExpr], span: Span) -> Result<(String, Vec<AnchorArg>), AletheError> {
    let mut step_id: Option<String> = None;
    let mut args: Option<Vec<AnchorArg>> = None;
    let mut idx = 1usize;

    while idx < items.len() {
        let kw = items[idx]
            .as_symbol()
            .ok_or_else(|| parse_err(span, "expected keyword (:step or :args) in anchor"))?;
        if idx + 1 >= items.len() {
            return Err(parse_err(
                span,
                format!("anchor keyword '{kw}' is missing its value"),
            ));
        }
        match kw {
            ":step" => {
                if step_id.is_some() {
                    return Err(parse_err(span, "duplicate `:step` in anchor"));
                }
                let id = items[idx + 1]
                    .as_symbol()
                    .ok_or_else(|| parse_err(span, "anchor `:step` value must be a symbol"))?;
                step_id = Some(id.to_string());
            }
            ":args" => {
                if args.is_some() {
                    return Err(parse_err(span, "duplicate `:args` in anchor"));
                }
                let raw_args = items[idx + 1]
                    .as_list()
                    .ok_or_else(|| parse_err(span, "anchor `:args` value must be a list"))?;
                let mut parsed = Vec::with_capacity(raw_args.len());
                for item in raw_args {
                    let list = item.as_list().ok_or_else(|| {
                        parse_err(
                            span,
                            "anchor `:args` item must be `(:= var term)` or `(var Sort)`",
                        )
                    })?;
                    if list.len() == 3 && list[0].as_symbol() == Some(":=") {
                        // Alethe `(:= var term)` and cvc5's typed `(:= (var Sort) term)`.
                        let var = if let Some(sym) = list[1].as_symbol() {
                            sym.to_string()
                        } else if let Some(typed) = list[1].as_list()
                            && typed.len() == 2
                            && let Some(sym) = typed[0].as_symbol()
                        {
                            sym.to_string()
                        } else {
                            return Err(parse_err(
                                span,
                                "anchor `(:= var term)` variable must be a symbol or `(var Sort)`",
                            ));
                        };
                        parsed.push(AnchorArg::Assign {
                            var,
                            term: list[2].clone(),
                        });
                    } else if list.len() == 2 {
                        let var = list[0]
                            .as_symbol()
                            .ok_or_else(|| {
                                parse_err(span, "anchor `(var Sort)` variable must be a symbol")
                            })?
                            .to_string();
                        parsed.push(AnchorArg::VarDecl {
                            var,
                            sort: list[1].clone(),
                        });
                    } else {
                        return Err(parse_err(
                            span,
                            "anchor `:args` item must be `(:= var term)` or `(var Sort)`",
                        ));
                    }
                }
                args = Some(parsed);
            }
            other => {
                return Err(parse_err(span, format!("unknown anchor keyword '{other}'")));
            }
        }
        idx += 2;
    }

    let step_id =
        step_id.ok_or_else(|| parse_err(span, "anchor is missing required `:step <id>`"))?;
    Ok((step_id, args.unwrap_or_default()))
}

#[allow(clippy::type_complexity)]
fn parse_step(
    items: &[SExpr],
    span: Span,
) -> Result<(String, Vec<SExpr>, String, Vec<String>, Vec<SExpr>), AletheError> {
    if items.len() < 5 {
        return Err(parse_err(
            span,
            "step requires at least `(step <id> (cl ...) :rule <name>)`",
        ));
    }
    let id = items[1]
        .as_symbol()
        .ok_or_else(|| parse_err(span, "step id must be a symbol"))?
        .to_string();

    let cl_list = items[2]
        .as_list()
        .ok_or_else(|| parse_err(span, "step clause must be a `(cl ...)` list"))?;
    if cl_list.first().and_then(SExpr::as_symbol) != Some("cl") {
        return Err(parse_err(span, "step clause list must start with `cl`"));
    }
    let clause = cl_list[1..].to_vec();

    let mut rule: Option<String> = None;
    let mut premises: Option<Vec<String>> = None;
    let mut discharge: Option<Vec<String>> = None;
    let mut args: Option<Vec<SExpr>> = None;

    let mut idx = 3usize;
    while idx < items.len() {
        let kw = items[idx].as_symbol().ok_or_else(|| {
            parse_err(
                span,
                "expected keyword (:rule, :premises, :discharge, :args) in step",
            )
        })?;
        if idx + 1 >= items.len() {
            return Err(parse_err(
                span,
                format!("step keyword '{kw}' is missing its value"),
            ));
        }
        match kw {
            ":rule" => {
                if rule.is_some() {
                    return Err(parse_err(span, "duplicate `:rule` in step"));
                }
                let r = items[idx + 1]
                    .as_symbol()
                    .ok_or_else(|| parse_err(span, "step `:rule` value must be a symbol"))?;
                rule = Some(r.to_string());
            }
            ":premises" => {
                if premises.is_some() {
                    return Err(parse_err(span, "duplicate `:premises` in step"));
                }
                let plist = items[idx + 1]
                    .as_list()
                    .ok_or_else(|| parse_err(span, "step `:premises` value must be a list"))?;
                let mut ids = Vec::with_capacity(plist.len());
                for p in plist {
                    let pid = p
                        .as_symbol()
                        .ok_or_else(|| parse_err(span, "step premise id must be a symbol"))?;
                    ids.push(pid.to_string());
                }
                premises = Some(ids);
            }
            ":discharge" => {
                if discharge.is_some() {
                    return Err(parse_err(span, "duplicate `:discharge` in step"));
                }
                let dlist = items[idx + 1]
                    .as_list()
                    .ok_or_else(|| parse_err(span, "step `:discharge` value must be a list"))?;
                let mut ids = Vec::with_capacity(dlist.len());
                for p in dlist {
                    let pid = p
                        .as_symbol()
                        .ok_or_else(|| parse_err(span, "step `:discharge` id must be a symbol"))?;
                    ids.push(pid.to_string());
                }
                discharge = Some(ids);
            }
            ":args" => {
                if args.is_some() {
                    return Err(parse_err(span, "duplicate `:args` in step"));
                }
                let alist = items[idx + 1]
                    .as_list()
                    .ok_or_else(|| parse_err(span, "step `:args` value must be a list"))?;
                args = Some(alist.to_vec());
            }
            other => {
                return Err(parse_err(span, format!("unknown step keyword '{other}'")));
            }
        }
        idx += 2;
    }

    let rule = rule.ok_or_else(|| parse_err(span, "step is missing required `:rule <name>`"))?;
    let mut premises = premises.unwrap_or_default();
    if let Some(discharged) = discharge {
        for id in discharged {
            if !premises.iter().any(|prem| prem == &id) {
                premises.push(id);
            }
        }
    }
    Ok((id, clause, rule, premises, args.unwrap_or_default()))
}
