#![forbid(unsafe_code)]

//! Zero-heap ISO C11 value-layout contract (`vouch-c11-abi-v1`) and Route A
//! oracle test-vector header emitter.
//!
//! This crate maps Vouch `ValType`s and `SirValue`s deterministically to plain
//! C11 structs, tagged unions, pointer-length slice views, and canonical
//! ascending-key map views with no dynamic allocation (`malloc`/`free`).

use std::fmt;

pub mod codegen;
pub mod layout;
pub mod oracle;
pub mod vectors;

pub use codegen::{C11CodegenError, C11CodegenOptions, C11CodegenOutput, emit_c11_header};
pub use layout::{
    C11_ABI_VERSION, C11LayoutRegistry, C11Prefix, EnumLayoutInfo, LayoutNode, StructLayoutInfo,
    TypeCInfo, is_c11_keyword, sanitize_c_ident, validate_prefix,
};
pub use oracle::{
    C11CaseCounts, C11ExportErrorKind, C11ExportOptions, C11ExportOutput, C11ResolvedTarget,
    export_c11_header, resolve_target_signature,
};
pub use vectors::{C11CaseKind, C11OracleCase, emit_c11_oracle_header};

/// Fail-closed error returned during C11 layout resolution, oracle evaluation,
/// or static test-vector header emission.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum C11ExportError {
    InvalidPrefix {
        prefix: String,
        reason: String,
    },
    UnknownTarget {
        target: String,
    },
    UnknownOracle {
        oracle: String,
    },
    IncompatibleOracle {
        target: String,
        oracle: String,
        reason: String,
    },
    UnknownTypeDecl {
        kind: &'static str,
        name: String,
    },
    CyclicValueLayout {
        cycle: Vec<String>,
    },
    IntOutOfI64Range {
        value: String,
        context: String,
    },
    TypeValueMismatch {
        expected: String,
        context: String,
    },
    MissingOracle {
        reason: String,
    },
    PreconditionViolated {
        context: String,
        condition: String,
    },
    OracleEvalFailed {
        context: String,
        detail: String,
    },
    OracleContractViolation {
        context: String,
        detail: String,
    },
}

impl C11ExportError {
    pub fn kind(&self) -> C11ExportErrorKind {
        match self {
            C11ExportError::InvalidPrefix { .. } => C11ExportErrorKind::CliOrInput,
            C11ExportError::UnknownTarget { .. } | C11ExportError::UnknownOracle { .. } => {
                C11ExportErrorKind::UnknownSymbol
            }
            C11ExportError::IncompatibleOracle { .. } => C11ExportErrorKind::SignatureMismatch,
            C11ExportError::UnknownTypeDecl { .. }
            | C11ExportError::CyclicValueLayout { .. }
            | C11ExportError::IntOutOfI64Range { .. }
            | C11ExportError::TypeValueMismatch { .. }
            | C11ExportError::MissingOracle { .. }
            | C11ExportError::PreconditionViolated { .. }
            | C11ExportError::OracleEvalFailed { .. }
            | C11ExportError::OracleContractViolation { .. } => C11ExportErrorKind::ExportRejected,
        }
    }
}

impl fmt::Display for C11ExportError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            C11ExportError::InvalidPrefix { prefix, reason } => {
                write!(f, "invalid C11 prefix '{prefix}': {reason}")
            }
            C11ExportError::UnknownTarget { target } => {
                write!(f, "unknown C11 export target '{target}'")
            }
            C11ExportError::UnknownOracle { oracle } => {
                write!(f, "unknown C11 oracle function '{oracle}'")
            }
            C11ExportError::IncompatibleOracle {
                target,
                oracle,
                reason,
            } => {
                write!(
                    f,
                    "oracle '{oracle}' is incompatible with target '{target}': {reason}"
                )
            }
            C11ExportError::UnknownTypeDecl { kind, name } => {
                write!(f, "unknown {kind} declaration '{name}' in SIR module")
            }
            C11ExportError::CyclicValueLayout { cycle } => {
                write!(
                    f,
                    "unboxed by-value type cycle cannot be laid out in C11: {}",
                    cycle.join(" -> ")
                )
            }
            C11ExportError::IntOutOfI64Range { value, context } => {
                write!(
                    f,
                    "integer value {value} in {context} is outside signed 64-bit C11 range ({}..={})",
                    i64::MIN,
                    i64::MAX
                )
            }
            C11ExportError::TypeValueMismatch { expected, context } => {
                write!(
                    f,
                    "SIR value in {context} does not match expected type {expected}"
                )
            }
            C11ExportError::MissingOracle { reason } => {
                write!(f, "cannot export C11 vectors without an oracle: {reason}")
            }
            C11ExportError::PreconditionViolated { context, condition } => {
                write!(f, "{context} violates precondition ({condition})")
            }
            C11ExportError::OracleEvalFailed { context, detail } => {
                write!(f, "oracle evaluation failed on {context}: {detail}")
            }
            C11ExportError::OracleContractViolation { context, detail } => {
                write!(f, "oracle violated contract on {context}: {detail}")
            }
        }
    }
}

impl std::error::Error for C11ExportError {}
