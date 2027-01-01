use std::fmt;

use vouch_kernel::KernelError;

/// Structured error returned by the untrusted Alethe 2.0 parser, reconstructor,
/// SMT-LIB2 exporter, optional solver driver, or downstream `vouch-kernel` verification.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AletheError {
    ParseError {
        line: usize,
        col: usize,
        message: String,
    },
    UnknownSymbol {
        step_id: Option<String>,
        symbol: String,
    },
    TypeMismatch {
        step_id: Option<String>,
        message: String,
    },
    InvalidStep {
        step_id: String,
        message: String,
    },
    UntrustedAssume {
        step_id: String,
        message: String,
    },
    InvalidFarkasCertificate {
        step_id: String,
        message: String,
    },
    ResolutionMismatch {
        step_id: String,
        message: String,
    },
    UnsupportedRule {
        step_id: String,
        rule: String,
    },
    UnsupportedObligation {
        reason: String,
    },
    ObligationNotFound {
        selector: String,
    },
    AmbiguousObligation {
        selector: String,
        matches: Vec<String>,
    },
    SolverUnavailable {
        command: String,
        message: String,
    },
    SolverFailed {
        message: String,
    },
    Kernel(KernelError),
}

impl AletheError {
    /// Returns `true` for fail-closed `Unknown` outcomes (unsupported Alethe rule,
    /// unsupported obligation fragment, missing solver binary, or solver failure).
    /// CLI callers map `is_unknown() == true` to exit code `3` and emit zero certificates.
    pub fn is_unknown(&self) -> bool {
        matches!(
            self,
            AletheError::UnsupportedRule { .. }
                | AletheError::UnsupportedObligation { .. }
                | AletheError::SolverUnavailable { .. }
                | AletheError::SolverFailed { .. }
        )
    }

    /// Returns `true` when the kernel rejected the reconstructed proof because the
    /// target definition digest or goal binding diverged.
    pub fn is_binding_divergence(&self) -> bool {
        matches!(
            self,
            AletheError::Kernel(KernelError::GoalBindingMismatch { .. })
        )
    }
}

impl From<KernelError> for AletheError {
    fn from(err: KernelError) -> Self {
        AletheError::Kernel(err)
    }
}

impl fmt::Display for AletheError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            AletheError::ParseError { line, col, message } => {
                write!(f, "alethe parse error at {line}:{col}: {message}")
            }
            AletheError::UnknownSymbol {
                step_id: Some(id),
                symbol,
            } => write!(f, "alethe step '{id}': unknown symbol '{symbol}'"),
            AletheError::UnknownSymbol {
                step_id: None,
                symbol,
            } => write!(f, "alethe unknown symbol '{symbol}'"),
            AletheError::TypeMismatch {
                step_id: Some(id),
                message,
            } => write!(f, "alethe step '{id}': type mismatch: {message}"),
            AletheError::TypeMismatch {
                step_id: None,
                message,
            } => write!(f, "alethe type mismatch: {message}"),
            AletheError::InvalidStep { step_id, message } => {
                write!(f, "alethe invalid step '{step_id}': {message}")
            }
            AletheError::UntrustedAssume { step_id, message } => {
                write!(f, "alethe untrusted assume '{step_id}': {message}")
            }
            AletheError::InvalidFarkasCertificate { step_id, message } => {
                write!(
                    f,
                    "alethe step '{step_id}': invalid Farkas certificate: {message}"
                )
            }
            AletheError::ResolutionMismatch { step_id, message } => {
                write!(f, "alethe step '{step_id}': resolution mismatch: {message}")
            }
            AletheError::UnsupportedRule { step_id, rule } => {
                write!(f, "alethe step '{step_id}': unsupported rule '{rule}'")
            }
            AletheError::UnsupportedObligation { reason } => {
                write!(f, "unsupported obligation for Alethe/SMT-LIB2: {reason}")
            }
            AletheError::ObligationNotFound { selector } => {
                write!(f, "obligation matching '{selector}' not found")
            }
            AletheError::AmbiguousObligation { selector, matches } => {
                write!(
                    f,
                    "obligation selector '{selector}' ambiguously matches {} obligations: {}",
                    matches.len(),
                    matches.join(", ")
                )
            }
            AletheError::SolverUnavailable { command, message } => {
                write!(f, "SMT solver '{command}' unavailable: {message}")
            }
            AletheError::SolverFailed { message } => {
                write!(f, "SMT solver failed: {message}")
            }
            AletheError::Kernel(err) => write!(f, "kernel verification failed: {err}"),
        }
    }
}

impl std::error::Error for AletheError {
    fn source(&self) -> Option<&(dyn std::error::Error + 'static)> {
        match self {
            AletheError::Kernel(err) => Some(err),
            _ => None,
        }
    }
}
