#![forbid(unsafe_code)]

pub mod ast;
pub mod error;
pub mod parser;
pub mod reconstruct;
pub mod smt_driver;
pub mod terms;

pub use ast::{AletheCommand, AletheProof, AnchorArg, SExpr, Span};
pub use error::AletheError;
pub use parser::{MAX_SEXPR_DEPTH, parse_alethe};
pub use reconstruct::{
    AletheProveOutput, ReconstructedAlethe, prove_alethe_for_unadmitted_env,
    prove_alethe_obligation, reconstruct_for_obligation, resolve_obligation,
};
pub use smt_driver::{emit_obligation_smt2, run_cvc5_alethe};
