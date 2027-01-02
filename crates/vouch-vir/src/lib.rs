#![forbid(unsafe_code)]

//! Verified Execution IR (`vouch-vir`).
//!
//! `vouch-vir` represents executable Vouch modules with specifications,
//! quantifiers, and contracts stripped away, integer representations made
//! explicit, parameter passing modes fixed, and in-place container updates
//! represented directly, together with multi-backend ABI boundary checking.

pub mod ir;
pub mod lower;

pub use ir::{
    VIR_VERSION, VirBackendBoundaryReport, VirBackendTarget, VirBinOp, VirCallArg, VirContainerOp,
    VirEnumDecl, VirExpr, VirFn, VirIntRepr, VirIsolationMode, VirMatchArm, VirModule,
    VirNonAbiItem, VirParam, VirPassMode, VirPattern, VirStagedParam, VirStmt, VirStructDecl,
    VirType, VirUnaryOp, VirViaArmSpec, VirViaSpec, VirWasmExportEntry, VirWasmExportParam,
    VirWasmScalarKind, VirWitnessWrapper, check_backend_boundary,
};
pub use lower::{VirLowerError, lower_sir_to_vir};
