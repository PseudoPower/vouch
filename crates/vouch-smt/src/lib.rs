#![forbid(unsafe_code)]

//! Pure-Rust CDCL SAT solver, finite behavior-table encoder/solver, and SMT-LIB2 exporter
//! for Vouch S1.2b.
//!
//! Design invariants:
//! - `#![forbid(unsafe_code)]` across the entire crate.
//! - 100% deterministic execution (no `HashMap`/`HashSet`, no randomness).
//! - Zero external binary requirements for the default `SolverBackend::Cdcl` backend.

pub mod cdcl;
pub mod smtlib;
pub mod table;

pub use cdcl::{
    CnfFormula, Lit, SatResult, SolverBudget, SolverStats, Var, solve_cnf, verify_model,
};
pub use smtlib::{
    SmtRunOutcome, check_balanced_parens, emit_smt2, emit_smt2_with_blocking, parse_smtlib_output,
    run_smtlib_solver,
};
pub use table::{
    BehaviorTableProblem, CrossConstraint, EncodedBehaviorTable, SolverBackend, TableSolveResult,
    encode_behavior_table_cnf, solve_behavior_table, verify_table_solution,
};
