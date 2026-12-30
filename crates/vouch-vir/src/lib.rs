#![forbid(unsafe_code)]

//! Verified Execution IR (`vouch-vir`).
//!
//! `vouch-vir` represents executable Vouch modules with specifications,
//! quantifiers, and contracts stripped away, integer representations made
//! explicit, parameter passing modes fixed, and in-place container updates
//! represented directly.

pub mod ir;
pub mod lower;

pub use ir::*;
pub use lower::{VirLowerError, lower_sir_to_vir};
