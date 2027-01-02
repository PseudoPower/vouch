use std::collections::BTreeMap;

use serde::{Deserialize, Serialize};
use vouch_self_core::smt_verify as self_smt_verify;

use crate::cdcl::{CnfFormula, Lit, SatResult, SolverBudget, SolverStats, Var, solve_cnf};
use crate::smtlib::{SmtRunOutcome, emit_smt2, emit_smt2_with_blocking, run_smtlib_solver};

/// Backend used to solve a `BehaviorTableProblem`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum SolverBackend {
    /// Built-in deterministic pure-Rust CDCL SAT solver (zero external dependencies).
    Cdcl,
    /// Optional SMT-LIB2 external solver channel (e.g. `z3` or `cvc5`).
    SmtLib { cmd: Option<String> },
}

/// Cross-input constraint over a finite behavior table `T: [0..num_inputs) -> [0..num_outputs)`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum CrossConstraint {
    /// Enforces `T[a] == T[b]`.
    EqualOutputs { a: usize, b: usize },
    /// Enforces `T[a] != T[b]`.
    NotEqualOutputs { a: usize, b: usize },
    /// Enforces `!(AND_{(i, y) in assignments} (T[i] == y))`.
    DisallowedCombo { assignments: Vec<(usize, usize)> },
}

/// Finite behavior-table satisfaction and uniqueness problem.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct BehaviorTableProblem {
    pub num_inputs: usize,
    pub num_outputs: usize,
    /// For each input `i in 0..num_inputs`, the list of output indices permitted by single-point rules.
    pub allowed_outputs: Vec<Vec<usize>>,
    /// Grounded cross-input laws over input indices in `0..num_inputs`.
    pub cross_constraints: Vec<CrossConstraint>,
    /// Whether the finite candidate output set exhausts the entire output type (required to
    /// distinguish `GlobalInfeasible` from `NoGlobalSolutionInDomain`).
    pub output_exhausts_type: bool,
}

/// Outcome of two-step global behavior-table solving (feasibility + uniqueness via blocking clause).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum TableSolveResult {
    /// Globally unsatisfiable and the candidate output set exhausts the output type.
    GlobalInfeasible {
        stats: SolverStats,
        smt2: Option<String>,
    },
    /// Unsatisfiable within the truncated candidate output domain (cannot claim global contradiction).
    NoGlobalSolutionInDomain {
        stats: SolverStats,
        smt2: Option<String>,
    },
    /// Exactly one valid behavior table exists in the given finite domain.
    BoundedGlobalUnique {
        table: Vec<usize>,
        stats: SolverStats,
        smt2: Option<String>,
    },
    /// At least two distinct valid behavior tables exist; `diff_input_idx` is the first differing input.
    GlobalAmbiguous {
        table_a: Vec<usize>,
        table_b: Vec<usize>,
        diff_input_idx: usize,
        stats: SolverStats,
        smt2: Option<String>,
    },
    /// Solver conflict or decision budget was exhausted before reaching a verdict.
    BudgetExhausted {
        stats: SolverStats,
        smt2: Option<String>,
    },
    /// Requested external backend was unavailable or failed to execute.
    BackendUnavailable {
        reason: String,
        smt2: Option<String>,
    },
}

/// Result of encoding a `BehaviorTableProblem` into CNF.
#[derive(Debug, Clone)]
pub struct EncodedBehaviorTable {
    pub formula: CnfFormula,
    /// Deterministic mapping from `(input_idx, output_idx)` to the corresponding SAT variable.
    pub var_map: BTreeMap<(usize, usize), Var>,
    /// Sorted, deduplicated allowed outputs for each input `0..num_inputs`.
    pub allowed_per_input: Vec<Vec<usize>>,
    /// `true` if at least one input has zero allowed outputs.
    pub has_empty_domain: bool,
}

/// Threshold up to which pairwise at-most-one clauses are emitted; larger domains use Sinz (2005)
/// sequential counter encoding (`O(|S_i|)` variables and clauses).
const PAIRWISE_AMO_THRESHOLD: usize = 8;

/// Normalizes `problem.allowed_outputs` into `num_inputs` sorted, deduplicated output lists.
pub(crate) fn normalized_allowed_outputs(problem: &BehaviorTableProblem) -> Vec<Vec<usize>> {
    let mut out = Vec::with_capacity(problem.num_inputs);
    for i in 0..problem.num_inputs {
        let mut allowed = problem.allowed_outputs.get(i).cloned().unwrap_or_default();
        allowed.sort_unstable();
        allowed.dedup();
        out.push(allowed);
    }
    out
}

/// Encodes a `BehaviorTableProblem` into an equisatisfiable CNF formula.
pub fn encode_behavior_table_cnf(problem: &BehaviorTableProblem) -> EncodedBehaviorTable {
    let allowed_per_input = normalized_allowed_outputs(problem);
    let mut formula = CnfFormula::new();
    let mut var_map = BTreeMap::new();
    let mut has_empty_domain = false;

    for (i, allowed) in allowed_per_input.iter().enumerate() {
        if allowed.is_empty() {
            has_empty_domain = true;
            formula.add_clause(vec![]);
            continue;
        }

        let mut vars_i = Vec::with_capacity(allowed.len());
        for &y in allowed {
            let v = formula.new_var();
            var_map.insert((i, y), v);
            vars_i.push(v);
        }

        // At-least-one output for input `i`.
        formula.add_clause(vars_i.iter().map(|&v| Lit::pos(v)).collect());

        // At-most-one output for input `i`.
        encode_at_most_one(&mut formula, &vars_i);
    }

    if !has_empty_domain {
        for constraint in &problem.cross_constraints {
            encode_cross_constraint(constraint, &allowed_per_input, &var_map, &mut formula);
        }
    }

    EncodedBehaviorTable {
        formula,
        var_map,
        allowed_per_input,
        has_empty_domain,
    }
}

/// Encodes `sum(vars) <= 1`: pairwise for `len <= 8`, Sinz (2005) sequential counter for `len > 8`.
fn encode_at_most_one(formula: &mut CnfFormula, vars: &[Var]) {
    let k = vars.len();
    if k <= 1 {
        return;
    }
    if k <= PAIRWISE_AMO_THRESHOLD {
        for p in 0..k {
            for q in (p + 1)..k {
                formula.add_clause(vec![Lit::neg(vars[p]), Lit::neg(vars[q])]);
            }
        }
        return;
    }

    // Sinz (2005) sequential counter encoding using `k - 1` auxiliary registers `s[0..k-1]`.
    let mut s = Vec::with_capacity(k - 1);
    for _ in 0..(k - 1) {
        s.push(formula.new_var());
    }

    // (!x_0 || s_0)
    formula.add_clause(vec![Lit::neg(vars[0]), Lit::pos(s[0])]);

    for j in 1..(k - 1) {
        // (!x_j || s_j)
        formula.add_clause(vec![Lit::neg(vars[j]), Lit::pos(s[j])]);
        // (!s_{j-1} || s_j)
        formula.add_clause(vec![Lit::neg(s[j - 1]), Lit::pos(s[j])]);
        // (!x_j || !s_{j-1})
        formula.add_clause(vec![Lit::neg(vars[j]), Lit::neg(s[j - 1])]);
    }

    // (!x_{k-1} || !s_{k-2})
    formula.add_clause(vec![Lit::neg(vars[k - 1]), Lit::neg(s[k - 2])]);
}

fn encode_cross_constraint(
    constraint: &CrossConstraint,
    allowed_per_input: &[Vec<usize>],
    var_map: &BTreeMap<(usize, usize), Var>,
    formula: &mut CnfFormula,
) {
    match constraint {
        CrossConstraint::EqualOutputs { a, b } => {
            if a == b {
                return;
            }
            let Some(allowed_a) = allowed_per_input.get(*a) else {
                return;
            };
            let Some(allowed_b) = allowed_per_input.get(*b) else {
                return;
            };

            for &y in allowed_a {
                let va = var_map[&(*a, y)];
                if let Some(&vb) = var_map.get(&(*b, y)) {
                    formula.add_clause(vec![Lit::neg(va), Lit::pos(vb)]);
                    formula.add_clause(vec![Lit::neg(vb), Lit::pos(va)]);
                } else {
                    formula.add_clause(vec![Lit::neg(va)]);
                }
            }
            for &y in allowed_b {
                if !var_map.contains_key(&(*a, y)) {
                    let vb = var_map[&(*b, y)];
                    formula.add_clause(vec![Lit::neg(vb)]);
                }
            }
        }
        CrossConstraint::NotEqualOutputs { a, b } => {
            if a == b {
                // T[a] != T[a] is impossible.
                formula.add_clause(vec![]);
                return;
            }
            let Some(allowed_a) = allowed_per_input.get(*a) else {
                return;
            };
            for &y in allowed_a {
                if let Some(&vb) = var_map.get(&(*b, y)) {
                    let va = var_map[&(*a, y)];
                    formula.add_clause(vec![Lit::neg(va), Lit::neg(vb)]);
                }
            }
        }
        CrossConstraint::DisallowedCombo { assignments } => {
            if assignments.is_empty() {
                formula.add_clause(vec![]);
                return;
            }

            // If the combination assigns two distinct outputs to the same input, it is already
            // impossible for any deterministic behavior table.
            let mut seen_inputs: BTreeMap<usize, usize> = BTreeMap::new();
            let mut clause = Vec::with_capacity(assignments.len());
            for &(i, y) in assignments {
                if let Some(&prev_y) = seen_inputs.get(&i) {
                    if prev_y != y {
                        return;
                    }
                    continue;
                }
                seen_inputs.insert(i, y);

                // If any `(i, y)` is already disallowed by single-point rules, skip emitting.
                let Some(&var) = var_map.get(&(i, y)) else {
                    return;
                };
                clause.push(Lit::neg(var));
            }
            formula.add_clause(clause);
        }
    }
}

/// Verifies that a candidate behavior table satisfies every single-point domain and cross-input
/// constraint in `problem`.
pub fn verify_table_solution(problem: &BehaviorTableProblem, table: &[usize]) -> bool {
    let num_inputs = vouch_rt::Int::from(problem.num_inputs);
    let allowed_outputs: Vec<Vec<vouch_rt::Int>> = (0..problem.num_inputs)
        .map(|i| {
            problem
                .allowed_outputs
                .get(i)
                .map(|ys| ys.iter().map(|&y| vouch_rt::Int::from(y)).collect())
                .unwrap_or_default()
        })
        .collect();
    let cross_constraints: Vec<self_smt_verify::CrossConstraintSpec> = problem
        .cross_constraints
        .iter()
        .map(|constraint| match constraint {
            CrossConstraint::EqualOutputs { a, b } => {
                self_smt_verify::CrossConstraintSpec::EqualOutputs((
                    vouch_rt::Int::from(*a),
                    vouch_rt::Int::from(*b),
                ))
            }
            CrossConstraint::NotEqualOutputs { a, b } => {
                self_smt_verify::CrossConstraintSpec::NotEqualOutputs((
                    vouch_rt::Int::from(*a),
                    vouch_rt::Int::from(*b),
                ))
            }
            CrossConstraint::DisallowedCombo { assignments } => {
                self_smt_verify::CrossConstraintSpec::DisallowedCombo(
                    assignments
                        .iter()
                        .map(|&(i, y)| self_smt_verify::TableAssignmentSpec {
                            input_idx: vouch_rt::Int::from(i),
                            output_idx: vouch_rt::Int::from(y),
                        })
                        .collect(),
                )
            }
        })
        .collect();
    let table_vec: Vec<vouch_rt::Int> = table.iter().map(|&y| vouch_rt::Int::from(y)).collect();
    self_smt_verify::verify_table_solution(
        &num_inputs,
        &allowed_outputs,
        &cross_constraints,
        &table_vec,
    )
}

fn decode_table(encoded: &EncodedBehaviorTable, model: &[bool]) -> Vec<usize> {
    let mut table = Vec::with_capacity(encoded.allowed_per_input.len());
    for (i, allowed) in encoded.allowed_per_input.iter().enumerate() {
        let mut chosen = None;
        for &y in allowed {
            let v = encoded.var_map[&(i, y)];
            if model[v.index()] {
                assert!(
                    chosen.is_none(),
                    "AMO violated for input {i}: multiple outputs set true"
                );
                chosen = Some(y);
            }
        }
        table.push(chosen.expect("ALO violated: no output set true for input"));
    }
    table
}

fn infeasibility_result(
    output_exhausts_type: bool,
    stats: SolverStats,
    smt2: Option<String>,
) -> TableSolveResult {
    if output_exhausts_type {
        TableSolveResult::GlobalInfeasible { stats, smt2 }
    } else {
        TableSolveResult::NoGlobalSolutionInDomain { stats, smt2 }
    }
}

/// Solves a finite behavior-table problem in two steps (feasibility + blocking-clause uniqueness).
pub fn solve_behavior_table(
    problem: &BehaviorTableProblem,
    backend: &SolverBackend,
    emit_smt2_script: bool,
    budget: SolverBudget,
) -> TableSolveResult {
    let smt2 = if emit_smt2_script || matches!(backend, SolverBackend::SmtLib { .. }) {
        Some(emit_smt2(problem))
    } else {
        None
    };

    match backend {
        SolverBackend::Cdcl => solve_with_cdcl(problem, budget, smt2),
        SolverBackend::SmtLib { cmd } => solve_with_smtlib(problem, cmd.as_deref(), smt2),
    }
}

fn solve_with_cdcl(
    problem: &BehaviorTableProblem,
    budget: SolverBudget,
    smt2: Option<String>,
) -> TableSolveResult {
    let mut encoded = encode_behavior_table_cnf(problem);
    if encoded.has_empty_domain {
        let stats = SolverStats {
            num_vars: encoded.formula.num_vars,
            num_clauses: encoded.formula.clauses.len(),
            conflicts: 0,
            decisions: 0,
            propagations: 0,
        };
        return infeasibility_result(problem.output_exhausts_type, stats, smt2);
    }

    // Step 1: check global feasibility.
    let (table_a, stats1) = match solve_cnf(&encoded.formula, budget) {
        SatResult::Unsat { stats } => {
            return infeasibility_result(problem.output_exhausts_type, stats, smt2);
        }
        SatResult::BudgetExhausted { stats } => {
            return TableSolveResult::BudgetExhausted { stats, smt2 };
        }
        SatResult::Sat { model, stats } => {
            let table_a = decode_table(&encoded, &model);
            assert!(
                verify_table_solution(problem, &table_a),
                "decoded table_a violates BehaviorTableProblem"
            );
            (table_a, stats)
        }
    };

    // Step 2: add blocking clause `OR_i !b_{i, table_a[i]}` and re-solve with remaining budget.
    let blocking_clause: Vec<Lit> = table_a
        .iter()
        .enumerate()
        .map(|(i, &y)| Lit::neg(encoded.var_map[&(i, y)]))
        .collect();
    encoded.formula.add_clause(blocking_clause);

    let remaining_budget = SolverBudget {
        max_conflicts: budget.max_conflicts.saturating_sub(stats1.conflicts),
        max_decisions: budget.max_decisions.saturating_sub(stats1.decisions),
    };

    match solve_cnf(&encoded.formula, remaining_budget) {
        SatResult::Unsat { stats: stats2 } => TableSolveResult::BoundedGlobalUnique {
            table: table_a,
            stats: combine_stats(&stats1, &stats2),
            smt2,
        },
        SatResult::BudgetExhausted { stats: stats2 } => TableSolveResult::BudgetExhausted {
            stats: combine_stats(&stats1, &stats2),
            smt2,
        },
        SatResult::Sat {
            model: model_2,
            stats: stats2,
        } => {
            let table_b = decode_table(&encoded, &model_2);
            assert!(
                verify_table_solution(problem, &table_b),
                "decoded table_b violates BehaviorTableProblem"
            );
            let diff_input_idx = table_a
                .iter()
                .zip(table_b.iter())
                .position(|(a, b)| a != b)
                .expect(
                    "blocking clause guarantees table_a and table_b differ on at least one input",
                );
            TableSolveResult::GlobalAmbiguous {
                table_a,
                table_b,
                diff_input_idx,
                stats: combine_stats(&stats1, &stats2),
                smt2,
            }
        }
    }
}

fn solve_with_smtlib(
    problem: &BehaviorTableProblem,
    cmd: Option<&str>,
    smt2: Option<String>,
) -> TableSolveResult {
    let Some(cmd_str) = cmd.map(str::trim).filter(|s| !s.is_empty()) else {
        return TableSolveResult::BackendUnavailable {
            reason: "no SMT-LIB2 solver command specified (pass --solver-cmd <bin>)".to_string(),
            smt2,
        };
    };

    let script1 = smt2.clone().unwrap_or_else(|| emit_smt2(problem));
    let empty_stats = SolverStats::default();

    let table_a = match run_smtlib_solver(cmd_str, &script1, problem.num_inputs) {
        SmtRunOutcome::Unavailable(reason) => {
            return TableSolveResult::BackendUnavailable { reason, smt2 };
        }
        SmtRunOutcome::Unknown(_) => {
            return TableSolveResult::BudgetExhausted {
                stats: empty_stats,
                smt2,
            };
        }
        SmtRunOutcome::Unsat => {
            return infeasibility_result(problem.output_exhausts_type, empty_stats, smt2);
        }
        SmtRunOutcome::Sat(table) => {
            if !verify_table_solution(problem, &table) {
                return TableSolveResult::BackendUnavailable {
                    reason: format!(
                        "external SMT solver '{cmd_str}' returned a model that does not satisfy the behavior-table constraints"
                    ),
                    smt2,
                };
            }
            table
        }
    };

    // Second query with blocking assertion to distinguish uniqueness from ambiguity.
    let script2 = emit_smt2_with_blocking(problem, &table_a);
    match run_smtlib_solver(cmd_str, &script2, problem.num_inputs) {
        SmtRunOutcome::Unavailable(reason) => TableSolveResult::BackendUnavailable { reason, smt2 },
        SmtRunOutcome::Unknown(_) => TableSolveResult::BudgetExhausted {
            stats: empty_stats,
            smt2,
        },
        SmtRunOutcome::Unsat => TableSolveResult::BoundedGlobalUnique {
            table: table_a,
            stats: empty_stats,
            smt2,
        },
        SmtRunOutcome::Sat(table_b) => {
            if !verify_table_solution(problem, &table_b) {
                return TableSolveResult::BackendUnavailable {
                    reason: format!(
                        "external SMT solver '{cmd_str}' returned an invalid second model"
                    ),
                    smt2,
                };
            }
            let Some(diff_input_idx) = table_a.iter().zip(table_b.iter()).position(|(a, b)| a != b)
            else {
                return TableSolveResult::BackendUnavailable {
                    reason: format!(
                        "external SMT solver '{cmd_str}' ignored the blocking assertion and returned the same table"
                    ),
                    smt2,
                };
            };
            TableSolveResult::GlobalAmbiguous {
                table_a,
                table_b,
                diff_input_idx,
                stats: empty_stats,
                smt2,
            }
        }
    }
}

fn combine_stats(a: &SolverStats, b: &SolverStats) -> SolverStats {
    SolverStats {
        num_vars: b.num_vars,
        num_clauses: b.num_clauses,
        conflicts: a.conflicts.saturating_add(b.conflicts),
        decisions: a.decisions.saturating_add(b.decisions),
        propagations: a.propagations.saturating_add(b.propagations),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Builds `f(0) < f(1) < f(2) < f(0)` on output domain `{0, 1, 2}`.
    fn cyclic_strict_order_problem(output_exhausts_type: bool) -> BehaviorTableProblem {
        let mut cross_constraints = Vec::new();
        for &(i, j) in &[(0usize, 1usize), (1, 2), (2, 0)] {
            for yi in 0..3 {
                for yj in 0..3 {
                    if yi >= yj {
                        cross_constraints.push(CrossConstraint::DisallowedCombo {
                            assignments: vec![(i, yi), (j, yj)],
                        });
                    }
                }
            }
        }
        BehaviorTableProblem {
            num_inputs: 3,
            num_outputs: 3,
            allowed_outputs: vec![vec![0, 1, 2]; 3],
            cross_constraints,
            output_exhausts_type,
        }
    }

    #[test]
    fn cyclic_three_input_impossibility_honest_exhaustiveness() {
        let exhaustive = cyclic_strict_order_problem(true);
        match solve_behavior_table(
            &exhaustive,
            &SolverBackend::Cdcl,
            false,
            SolverBudget::default(),
        ) {
            TableSolveResult::GlobalInfeasible { smt2, .. } => {
                assert!(smt2.is_none());
            }
            other => panic!("expected GlobalInfeasible, got {other:?}"),
        }

        let truncated = cyclic_strict_order_problem(false);
        match solve_behavior_table(
            &truncated,
            &SolverBackend::Cdcl,
            true,
            SolverBudget::default(),
        ) {
            TableSolveResult::NoGlobalSolutionInDomain { smt2, .. } => {
                assert!(smt2.is_some());
            }
            other => panic!("expected NoGlobalSolutionInDomain, got {other:?}"),
        }
    }

    #[test]
    fn underconstrained_even_sym_global_ambiguous() {
        // Inputs represent x in {-1, 1} (indices 0, 1); allowed outputs {0, 1}; law f(-1) == f(1).
        let problem = BehaviorTableProblem {
            num_inputs: 2,
            num_outputs: 2,
            allowed_outputs: vec![vec![0, 1], vec![0, 1]],
            cross_constraints: vec![CrossConstraint::EqualOutputs { a: 0, b: 1 }],
            output_exhausts_type: true,
        };

        match solve_behavior_table(
            &problem,
            &SolverBackend::Cdcl,
            false,
            SolverBudget::default(),
        ) {
            TableSolveResult::GlobalAmbiguous {
                table_a,
                table_b,
                diff_input_idx,
                ..
            } => {
                assert!(verify_table_solution(&problem, &table_a));
                assert!(verify_table_solution(&problem, &table_b));
                assert_ne!(table_a, table_b);
                assert_eq!(table_a[0], table_a[1]);
                assert_eq!(table_b[0], table_b[1]);
                assert_eq!(diff_input_idx, 0);
                assert_ne!(table_a[diff_input_idx], table_b[diff_input_idx]);
            }
            other => panic!("expected GlobalAmbiguous, got {other:?}"),
        }
    }

    #[test]
    fn uniquely_pinned_cross_input_bounded_global_unique() {
        // f(0) = 1, f(1) == f(0), f(2) == f(1)
        let problem = BehaviorTableProblem {
            num_inputs: 3,
            num_outputs: 3,
            allowed_outputs: vec![vec![1], vec![0, 1, 2], vec![0, 1, 2]],
            cross_constraints: vec![
                CrossConstraint::EqualOutputs { a: 1, b: 0 },
                CrossConstraint::EqualOutputs { a: 2, b: 1 },
            ],
            output_exhausts_type: false,
        };

        match solve_behavior_table(
            &problem,
            &SolverBackend::Cdcl,
            false,
            SolverBudget::default(),
        ) {
            TableSolveResult::BoundedGlobalUnique { table, .. } => {
                assert_eq!(table, vec![1, 1, 1]);
                assert!(verify_table_solution(&problem, &table));
            }
            other => panic!("expected BoundedGlobalUnique, got {other:?}"),
        }
    }

    #[test]
    fn large_domain_sinz_sequential_counter_encoding() {
        // 12 outputs (> 8 threshold) exercises Sinz sequential counter AMO encoding.
        let domain: Vec<usize> = (0..12).collect();

        // Case 1: Unique pinning across 4 inputs with 12-output domains.
        let unique_problem = BehaviorTableProblem {
            num_inputs: 4,
            num_outputs: 12,
            allowed_outputs: vec![vec![9], domain.clone(), domain.clone(), domain.clone()],
            cross_constraints: vec![
                CrossConstraint::EqualOutputs { a: 0, b: 1 },
                CrossConstraint::EqualOutputs { a: 1, b: 2 },
                CrossConstraint::EqualOutputs { a: 2, b: 3 },
            ],
            output_exhausts_type: false,
        };

        let encoded = encode_behavior_table_cnf(&unique_problem);
        // 1 + 12*3 primary vars + 11*3 Sinz auxiliary vars = 70 vars.
        assert_eq!(encoded.formula.num_vars, 1 + 12 * 3 + 11 * 3);

        match solve_behavior_table(
            &unique_problem,
            &SolverBackend::Cdcl,
            false,
            SolverBudget::default(),
        ) {
            TableSolveResult::BoundedGlobalUnique { table, .. } => {
                assert_eq!(table, vec![9, 9, 9, 9]);
            }
            other => panic!("expected BoundedGlobalUnique with Sinz AMO, got {other:?}"),
        }

        // Case 2: Ambiguous on 12-output domain with NotEqualOutputs.
        let ambig_problem = BehaviorTableProblem {
            num_inputs: 2,
            num_outputs: 12,
            allowed_outputs: vec![domain.clone(), domain],
            cross_constraints: vec![CrossConstraint::NotEqualOutputs { a: 0, b: 1 }],
            output_exhausts_type: true,
        };
        match solve_behavior_table(
            &ambig_problem,
            &SolverBackend::Cdcl,
            false,
            SolverBudget::default(),
        ) {
            TableSolveResult::GlobalAmbiguous {
                table_a,
                table_b,
                diff_input_idx,
                ..
            } => {
                assert_ne!(table_a[0], table_a[1]);
                assert_ne!(table_b[0], table_b[1]);
                assert_ne!(table_a[diff_input_idx], table_b[diff_input_idx]);
            }
            other => panic!("expected GlobalAmbiguous with Sinz AMO, got {other:?}"),
        }
    }

    #[test]
    fn not_equal_pigeonhole_and_budget_exhaustion() {
        // 4 inputs into 3 outputs, pairwise NotEqualOutputs => PHP(4,3) UNSAT.
        let mut cross = Vec::new();
        for a in 0..4 {
            for b in (a + 1)..4 {
                cross.push(CrossConstraint::NotEqualOutputs { a, b });
            }
        }
        let problem = BehaviorTableProblem {
            num_inputs: 4,
            num_outputs: 3,
            allowed_outputs: vec![vec![0, 1, 2]; 4],
            cross_constraints: cross,
            output_exhausts_type: true,
        };

        assert!(matches!(
            solve_behavior_table(
                &problem,
                &SolverBackend::Cdcl,
                false,
                SolverBudget::default()
            ),
            TableSolveResult::GlobalInfeasible { .. }
        ));

        let tight = SolverBudget {
            max_conflicts: 1,
            max_decisions: 1_000_000,
        };
        assert!(matches!(
            solve_behavior_table(&problem, &SolverBackend::Cdcl, false, tight),
            TableSolveResult::BudgetExhausted { .. }
        ));
    }

    #[test]
    fn empty_single_point_domain_and_zero_inputs() {
        let empty_point = BehaviorTableProblem {
            num_inputs: 2,
            num_outputs: 2,
            allowed_outputs: vec![vec![0, 1], vec![]],
            cross_constraints: vec![],
            output_exhausts_type: true,
        };
        assert!(matches!(
            solve_behavior_table(
                &empty_point,
                &SolverBackend::Cdcl,
                false,
                SolverBudget::default()
            ),
            TableSolveResult::GlobalInfeasible { .. }
        ));

        let zero_inputs = BehaviorTableProblem {
            num_inputs: 0,
            num_outputs: 2,
            allowed_outputs: vec![],
            cross_constraints: vec![],
            output_exhausts_type: true,
        };
        assert!(matches!(
            solve_behavior_table(
                &zero_inputs,
                &SolverBackend::Cdcl,
                false,
                SolverBudget::default()
            ),
            TableSolveResult::BoundedGlobalUnique { table, .. } if table.is_empty()
        ));
    }

    #[test]
    fn smtlib_missing_binary_returns_backend_unavailable_cleanly() {
        let problem = BehaviorTableProblem {
            num_inputs: 2,
            num_outputs: 2,
            allowed_outputs: vec![vec![0, 1], vec![0, 1]],
            cross_constraints: vec![CrossConstraint::EqualOutputs { a: 0, b: 1 }],
            output_exhausts_type: true,
        };

        // Case 1: cmd is None
        match solve_behavior_table(
            &problem,
            &SolverBackend::SmtLib { cmd: None },
            false,
            SolverBudget::default(),
        ) {
            TableSolveResult::BackendUnavailable { reason, smt2 } => {
                assert!(!reason.is_empty());
                assert!(smt2.is_some());
            }
            other => panic!("expected BackendUnavailable for None cmd, got {other:?}"),
        }

        // Case 2: nonexistent binary
        match solve_behavior_table(
            &problem,
            &SolverBackend::SmtLib {
                cmd: Some("vouch-nonexistent-smt-solver-binary-xyz".to_string()),
            },
            false,
            SolverBudget::default(),
        ) {
            TableSolveResult::BackendUnavailable { reason, smt2 } => {
                assert!(!reason.is_empty());
                assert!(smt2.is_some());
            }
            other => panic!("expected BackendUnavailable for missing binary, got {other:?}"),
        }
    }

    #[test]
    fn serde_json_roundtrip_and_determinism() {
        let problem = BehaviorTableProblem {
            num_inputs: 3,
            num_outputs: 3,
            allowed_outputs: vec![vec![0, 1], vec![0, 1, 2], vec![1, 2]],
            cross_constraints: vec![
                CrossConstraint::EqualOutputs { a: 0, b: 1 },
                CrossConstraint::NotEqualOutputs { a: 1, b: 2 },
                CrossConstraint::DisallowedCombo {
                    assignments: vec![(0, 0), (2, 2)],
                },
            ],
            output_exhausts_type: true,
        };

        let res1 = solve_behavior_table(
            &problem,
            &SolverBackend::Cdcl,
            true,
            SolverBudget::default(),
        );
        let res2 = solve_behavior_table(
            &problem,
            &SolverBackend::Cdcl,
            true,
            SolverBudget::default(),
        );
        assert_eq!(res1, res2);

        let json = serde_json::to_string(&res1).expect("serialize TableSolveResult");
        let parsed: TableSolveResult =
            serde_json::from_str(&json).expect("deserialize TableSolveResult");
        assert_eq!(res1, parsed);
    }
}
