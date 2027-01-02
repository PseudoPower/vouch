pub mod clarify;
pub mod domain;
pub mod export_rust;
pub mod gate;
pub mod local_diag;

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::fs;
use std::path::{Path, PathBuf};

use clap::{Parser, Subcommand, ValueEnum};
use serde::Serialize;

use vouch_codegen_c::{
    C11_ABI_VERSION, C11CodegenError, C11CodegenOptions, C11ExportError, C11ExportErrorKind,
    C11ExportOptions, emit_c11_header, export_c11_header, resolve_target_signature,
    validate_prefix,
};
use vouch_explore::{
    CheckFinding, CheckReport, ContractDiffReport, CorpusCase, CrossProbeReport, FalsifyReport,
    OutputDomainSpec, ProbeFinding, ProbeReport, ScalarDomain, SearchBudget, ShrinkBudget,
    SirValue, check_candidate_with_corpus, diff_candidates, diff_contracts, evaluate_candidate_via,
    evaluate_function, falsify_candidate, load_corpus, probe_contract, probe_contract_cross_laws,
    save_corpus,
};
use vouch_front::ast::ValType;
use vouch_front::sema::{TypedContainerOp, TypedExpr, TypedExprKind, TypedStmt};
use vouch_front::span::{DiagCode, Diagnostic, SourceLocation, SourceMap};
use vouch_kernel::{
    AdmittedEnv, DefId, EnumId, KernelError, ObligationId, ProofModule, ProofObligation,
    PropertyKind, StructId, UniversalCertificate, VclCertificate, VclEnv, VclValue, admit_env,
    admit_env_with_proof_module, admit_prefix_for_obligations, check_eval_eq, check_eval_pred,
    compute_obligation_digest, compute_vcl_env_digests, format_def, format_prop,
};
use vouch_lower::{
    LoweredDecisionGoal, lower_decision_goal_any, lower_function_env,
    lower_function_env_with_obligations, lower_val_type, make_closed_value_goal,
    make_closed_via_goal,
};
use vouch_sir::{DecisionExpect, SirFunction, SirModule, SirParamMode, compile};
use vouch_smt::{SolverBackend, SolverBudget};

use crate::clarify::{ClarifyOptions, exec_clarify};
use crate::domain::{load_toml_domains, parse_inline_input_domain, parse_scalar_domain};
use crate::export_rust::{RustExportOptions, export_rust_vectors, resolve_rust_target_signature};
use crate::gate::{GateOptions, exec_gate};
use crate::local_diag::{LocalDiagStatus, LocalDiagnosticsReport, diagnose_obligations};
use vouch_vir::{VirBackendTarget, check_backend_boundary};

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum OutputFormat {
    Text,
    Json,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum CodegenTarget {
    Rust,
    Wasm,
    C,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum RustCodegenMode {
    Crate,
    Module,
}

impl RustCodegenMode {
    fn as_str(self) -> &'static str {
        match self {
            RustCodegenMode::Crate => "crate",
            RustCodegenMode::Module => "module",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum SolverChoice {
    Cdcl,
    Smtlib,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum ProveSolverChoice {
    Cvc5,
}

#[derive(Debug, Parser)]
#[command(
    name = "vouch",
    version,
    about = "Vouch Contract-first verifier (vcl-k3-v0)"
)]
pub struct Cli {
    #[arg(long, value_enum, default_value_t = OutputFormat::Text, global = true)]
    pub format: OutputFormat,

    #[command(subcommand)]
    pub command: Command,
}

#[derive(Debug, Subcommand)]
pub enum Command {
    /// Explore a contract for ambiguity or infeasibility without running candidate implementations.
    Probe {
        #[arg(required = true)]
        files: Vec<PathBuf>,

        #[arg(long)]
        target: String,

        #[arg(long, allow_hyphen_values = true)]
        input: Option<String>,

        #[arg(long, allow_hyphen_values = true)]
        output: Option<String>,

        #[arg(long)]
        domain: Option<PathBuf>,

        /// Solve cross-input laws jointly over the finite behavior table using SAT/SMT.
        #[arg(long)]
        solve_cross_laws: bool,

        /// Backend solver for `--solve-cross-laws` (default: built-in pure-Rust CDCL).
        #[arg(long, value_enum, default_value_t = SolverChoice::Cdcl)]
        solver: SolverChoice,

        /// External SMT-LIB2 solver command (e.g. `z3` or `cvc5`) when `--solver smtlib`.
        #[arg(long)]
        solver_cmd: Option<String>,

        /// Write the generated SMT-LIB2 behavior-table query to a file.
        #[arg(long)]
        emit_smt2: Option<PathBuf>,

        #[arg(long, default_value_t = 100_000)]
        max_conflicts: u64,

        #[arg(long, default_value_t = 1_000_000)]
        max_decisions: u64,

        #[arg(long, default_value_t = 100_000)]
        max_inputs: u64,

        #[arg(long, default_value_t = 100_000)]
        max_outputs: u64,

        #[arg(long, default_value_t = 10_000_000)]
        max_pairs: u64,

        #[arg(long, default_value_t = 20_000)]
        fuel: u64,
    },

    /// Check a candidate function (or `spec`) against its contract, laws, and decisions.
    Check {
        #[arg(required = true)]
        files: Vec<PathBuf>,

        #[arg(long)]
        target: String,

        #[arg(long, allow_hyphen_values = true)]
        input: Option<String>,

        #[arg(long)]
        domain: Option<PathBuf>,

        #[arg(long)]
        decisions: Option<PathBuf>,

        /// Replay saved historical counterexamples from a `.vcases.json` corpus before regular checks.
        #[arg(long)]
        corpus: Option<PathBuf>,

        #[arg(long)]
        kernel: bool,

        #[arg(long)]
        show_vcl: bool,

        #[arg(long, default_value_t = 100_000)]
        max_inputs: u64,

        #[arg(long, default_value_t = 20_000)]
        fuel: u64,
    },

    /// Search for a counterexample, deterministically shrink it, and optionally save to a corpus.
    Falsify {
        #[arg(required = true)]
        files: Vec<PathBuf>,

        #[arg(long)]
        target: String,

        #[arg(long, allow_hyphen_values = true)]
        input: Option<String>,

        #[arg(long)]
        domain: Option<PathBuf>,

        #[arg(long)]
        decisions: Option<PathBuf>,

        /// Optional `.vcases.json` corpus path (replayed first if present; updated with shrunk counterexample on hit).
        #[arg(long)]
        corpus: Option<PathBuf>,

        #[arg(long, default_value_t = 100_000)]
        max_inputs: u64,

        #[arg(long, default_value_t = 20_000)]
        fuel: u64,

        #[arg(long, default_value_t = 500)]
        max_shrink_steps: u64,

        /// Diagnose unproved `ProofObligation`s locally (`known ∧ ¬goal`) and attempt entry replay (§6.1).
        #[arg(long)]
        local_obligations: bool,

        /// Filter local obligation diagnostics to a specific obligation (`display_id`, `theorem_key`, or unique suffix).
        #[arg(long)]
        obligation: Option<String>,
    },

    /// Compare two candidate implementations or two contracts semantically over bounded domains.
    Diff {
        #[arg(long)]
        semantic: bool,

        /// Compare two abstract contracts (`P_old` vs `P_new`, `S_old \ S_new`, `S_new \ S_old`) instead of candidates.
        #[arg(long)]
        contracts: bool,

        old_file: PathBuf,

        new_file: PathBuf,

        #[arg(long)]
        target: String,

        #[arg(long)]
        new_target: Option<String>,

        /// Additional shared spec/type files loaded alongside both `old_file` and `new_file`.
        #[arg(long)]
        shared: Vec<PathBuf>,

        #[arg(long, allow_hyphen_values = true)]
        input: Option<String>,

        #[arg(long, allow_hyphen_values = true)]
        output: Option<String>,

        #[arg(long)]
        domain: Option<PathBuf>,

        #[arg(long)]
        decisions: Option<PathBuf>,

        #[arg(long, default_value_t = 100_000)]
        max_inputs: u64,

        #[arg(long, default_value_t = 100_000)]
        max_outputs: u64,

        #[arg(long, default_value_t = 10_000_000)]
        max_pairs: u64,

        #[arg(long, default_value_t = 20_000)]
        fuel: u64,
    },

    /// Inspect or re-audit VCL kernel terms, closed DEC goals, and universal `.vpf` / `.alethe` / `.vcert` proofs.
    Audit {
        #[arg(long)]
        show: Option<String>,

        #[arg(long)]
        decisions: Option<PathBuf>,

        /// Re-check a `.vpf` proof script from source through `vouch-kernel`.
        #[arg(long)]
        proof: Option<PathBuf>,

        /// Reconstruct and re-check an external Alethe 2.0 proof file through `vouch-kernel`.
        #[arg(long)]
        alethe: Option<PathBuf>,

        /// Select a specific source obligation (display ID, theorem key, or unique suffix) for `--alethe`.
        #[arg(long)]
        obligation: Option<String>,

        /// Verify an existing `.vcert` certificate file against freshly re-verified kernel digests.
        #[arg(long)]
        cert: Option<PathBuf>,

        #[arg(long, default_value_t = 20_000)]
        fuel: u64,

        #[arg(long)]
        no_cache: bool,

        /// Run local counterexample diagnostics (§6.1) on unproved universal obligations.
        #[arg(long)]
        diagnose_unproved: bool,

        /// Optional inline input domain when `--diagnose-unproved` is enabled.
        #[arg(long, allow_hyphen_values = true)]
        input: Option<String>,

        /// Optional TOML domain file when `--diagnose-unproved` is enabled.
        #[arg(long)]
        domain: Option<PathBuf>,

        #[arg(required = true)]
        files: Vec<PathBuf>,
    },

    /// Check a `.vpf` or Alethe 2.0 proof in `vouch-kernel` (`vcl-k3-v0`) and optionally emit a `.vcert` certificate.
    Prove {
        #[arg(required = true)]
        files: Vec<PathBuf>,

        #[arg(long)]
        proof: Option<PathBuf>,

        /// External Alethe 2.0 proof file to reconstruct via untrusted `vouch-alethe` and verify in `vouch-kernel`.
        #[arg(long)]
        alethe: Option<PathBuf>,

        /// Target function or `spec` name (required with `--alethe`, `--solver`, or `--emit-smt2`).
        #[arg(long)]
        target: Option<String>,

        /// Source obligation selector (display ID, theorem key, or unique suffix) for `--alethe` / `--solver`.
        #[arg(long)]
        obligation: Option<String>,

        /// Optional external SMT solver producing Alethe 2.0 proofs (e.g. `cvc5`).
        #[arg(long, value_enum)]
        solver: Option<ProveSolverChoice>,

        /// Explicit command path for `--solver cvc5` (default: `cvc5`).
        #[arg(long)]
        solver_cmd: Option<String>,

        /// External solver timeout in milliseconds.
        #[arg(long, default_value_t = 10_000)]
        solver_timeout_ms: u64,

        /// Write the exported SMT-LIB2 obligation query to a file.
        #[arg(long)]
        emit_smt2: Option<PathBuf>,

        /// Write the solver-produced Alethe proof text to a file.
        #[arg(long)]
        emit_alethe: Option<PathBuf>,

        #[arg(long)]
        cert_out: Option<PathBuf>,

        #[arg(long, default_value_t = 20_000)]
        fuel: u64,
    },

    /// Lower executable Vouch definitions through VIR and emit target-language source code.
    Codegen {
        #[arg(required = true)]
        files: Vec<PathBuf>,

        #[arg(long, value_enum)]
        target: CodegenTarget,

        /// C11 symbol prefix (valid `[a-zA-Z_][a-zA-Z0-9_]*`, default: `vouch`; only valid with `--target c`).
        #[arg(long)]
        prefix: Option<String>,

        /// Rust emission mode (`crate` or `module`; default: `crate`; only valid with `--target rust`).
        #[arg(long, value_enum)]
        rust_mode: Option<RustCodegenMode>,

        #[arg(short = 'o', long)]
        output: Option<PathBuf>,

        /// Optional `.vpf` proof script(s) discharging static `Checked::from_proved` obligations before codegen.
        #[arg(long)]
        proof: Vec<PathBuf>,

        /// Optional Alethe 2.0 proof file(s) discharging static `Checked::from_proved` obligations before codegen.
        #[arg(long)]
        alethe: Vec<PathBuf>,

        /// Target function name(s) for `--alethe` proof verification on codegen.
        #[arg(long = "proof-target", visible_alias = "alethe-target")]
        proof_target: Vec<String>,

        /// Source obligation selector(s) for `--alethe` proof verification on codegen.
        #[arg(long)]
        obligation: Vec<String>,

        #[arg(long, default_value_t = 20_000)]
        fuel: u64,
    },

    /// Export a contract, `spec`, or `fn` to a zero-heap ISO C11 ABI + oracle vector header.
    ExportC {
        #[arg(required = true)]
        files: Vec<PathBuf>,

        #[arg(long)]
        target: String,

        /// Optional verified model / candidate `fn` name used to compute expected outputs.
        #[arg(long)]
        oracle: Option<String>,

        /// C11 symbol prefix (valid `[a-zA-Z_][a-zA-Z0-9_]*`, default: `vouch`).
        #[arg(long, default_value = "vouch")]
        prefix: String,

        #[arg(long, allow_hyphen_values = true)]
        input: Option<String>,

        #[arg(long)]
        domain: Option<PathBuf>,

        #[arg(long)]
        decisions: Option<PathBuf>,

        /// Optional `.vcases.json` regression corpus loaded via `vouch_explore::load_corpus`.
        #[arg(long)]
        corpus: Option<PathBuf>,

        /// Disable automatic type-directed oracle sampling when no `--input`/`--domain` is given.
        #[arg(long)]
        no_sample: bool,

        #[arg(long, default_value_t = 32)]
        max_inputs: u64,

        #[arg(long, default_value_t = 20_000)]
        fuel: u64,

        #[arg(short = 'o', long)]
        output: Option<PathBuf>,
    },

    /// Export a contract, `spec`, or `fn` to a self-contained `#![forbid(unsafe_code)]` Rust test-vector module.
    ExportRust {
        #[arg(required = true)]
        files: Vec<PathBuf>,

        #[arg(long)]
        target: String,

        /// Optional verified model / candidate `fn` name used to compute expected outputs.
        #[arg(long)]
        oracle: Option<String>,

        #[arg(long, allow_hyphen_values = true)]
        input: Option<String>,

        #[arg(long)]
        domain: Option<PathBuf>,

        #[arg(long)]
        decisions: Option<PathBuf>,

        /// Optional `.vcases.json` regression corpus loaded via `vouch_explore::load_corpus`.
        #[arg(long)]
        corpus: Option<PathBuf>,

        /// Disable automatic type-directed oracle sampling when no `--input`/`--domain` is given.
        #[arg(long)]
        no_sample: bool,

        #[arg(long, default_value_t = 32)]
        max_inputs: u64,

        #[arg(long, default_value_t = 20_000)]
        fuel: u64,

        #[arg(short = 'o', long)]
        output: Option<PathBuf>,
    },

    /// Enforce property-level release gates (`vouch.toml`) and verify/update `vouch.certs.lock`.
    Gate {
        /// Path to `vouch.toml` release gate manifest.
        #[arg(long, default_value = "vouch.toml")]
        config: PathBuf,

        /// Ignore certificate lockfile as cached trust and replay all proofs from source in `vouch-kernel` while verifying digests.
        #[arg(long)]
        no_cache: bool,

        /// Replay all proofs from source and write an updated `vouch.certs.lock` on clean verification.
        #[arg(long)]
        write_lock: bool,

        /// Override the `vouch.certs.lock` path configured in `vouch.toml`.
        #[arg(long)]
        lockfile: Option<PathBuf>,

        #[arg(long, default_value_t = 20_000)]
        fuel: u64,
    },

    /// Search distinguishing contract/draft inputs and record human-approved `decision` cases (§2.2, §3.1).
    Clarify {
        #[arg(required = true)]
        files: Vec<PathBuf>,

        /// Optional competing `.vch` draft file to compare against `files` instead of probing a single under-constrained contract.
        #[arg(long)]
        draft_b: Option<PathBuf>,

        #[arg(long)]
        target: String,

        /// Optional target name inside `--draft-b` (defaults to `--target`).
        #[arg(long)]
        new_target: Option<String>,

        #[arg(long, allow_hyphen_values = true)]
        input: Option<String>,

        #[arg(long, allow_hyphen_values = true)]
        output: Option<String>,

        #[arg(long)]
        domain: Option<PathBuf>,

        #[arg(long)]
        decisions: Option<PathBuf>,

        #[arg(long)]
        solve_cross_laws: bool,

        #[arg(long, default_value_t = 100_000)]
        max_inputs: u64,

        #[arg(long, default_value_t = 100_000)]
        max_outputs: u64,

        #[arg(long, default_value_t = 10_000_000)]
        max_pairs: u64,

        #[arg(long, default_value_t = 20_000)]
        fuel: u64,

        /// New decision identifier (e.g. `DEC_004`) to synthesize/write.
        #[arg(long)]
        decide_id: Option<String>,

        /// 1-based candidate index (`1` or `2`) among the surfaced distinguishing outputs.
        #[arg(long)]
        select: Option<usize>,

        /// Human rationale explaining the approved decision.
        #[arg(long)]
        rationale: Option<String>,

        /// Path to write the approved `.vch` decision file (requires `--confirm-human`).
        #[arg(long)]
        write_decision: Option<PathBuf>,

        /// Optional prior approved decision ID superseded by this new decision.
        #[arg(long)]
        supersedes: Option<String>,

        /// Explicit confirmation flag required before writing any decision file to disk.
        #[arg(long)]
        confirm_human: bool,
    },
}

pub struct CliOutcome {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
}

pub fn run_from_iter<I, T>(args: I) -> CliOutcome
where
    I: IntoIterator<Item = T>,
    T: Into<std::ffi::OsString> + Clone,
{
    let collected: Vec<std::ffi::OsString> = args.into_iter().map(Into::into).collect();
    let wants_json = collected
        .windows(2)
        .any(|w| w[0] == "--format" && w[1] == "json")
        || collected.iter().any(|a| a == "--format=json");

    let cli = match Cli::try_parse_from(&collected) {
        Ok(c) => c,
        Err(e) => {
            if e.use_stderr() {
                if wants_json {
                    let payload = serde_json::json!({
                        "error": {
                            "code": "E0001",
                            "message": e.to_string().trim(),
                        },
                        "exit_code": 2
                    });
                    return CliOutcome {
                        exit_code: 2,
                        stdout: serde_json::to_string_pretty(&payload).unwrap(),
                        stderr: String::new(),
                    };
                }
                return CliOutcome {
                    exit_code: 2,
                    stdout: String::new(),
                    stderr: e.to_string(),
                };
            } else {
                return CliOutcome {
                    exit_code: 0,
                    stdout: e.to_string(),
                    stderr: String::new(),
                };
            }
        }
    };

    match std::thread::Builder::new()
        .name("vouch-cli".to_string())
        .stack_size(16 * 1024 * 1024)
        .spawn(move || execute_cli(cli))
    {
        Ok(handle) => match handle.join() {
            Ok(outcome) => outcome,
            Err(payload) => std::panic::resume_unwind(payload),
        },
        Err(_) => unreachable!("failed to spawn vouch-cli worker thread"),
    }
}

fn execute_cli(cli: Cli) -> CliOutcome {
    let format = cli.format;
    match cli.command {
        Command::Probe {
            files,
            target,
            input,
            output,
            domain,
            solve_cross_laws,
            solver,
            solver_cmd,
            emit_smt2,
            max_conflicts,
            max_decisions,
            max_inputs,
            max_outputs,
            max_pairs,
            fuel,
        } => exec_probe(
            format,
            &files,
            &target,
            input.as_deref(),
            output.as_deref(),
            domain.as_deref(),
            solve_cross_laws,
            solver,
            solver_cmd.as_deref(),
            emit_smt2.as_deref(),
            SolverBudget {
                max_conflicts,
                max_decisions,
            },
            SearchBudget {
                max_inputs,
                max_outputs_per_input: max_outputs,
                max_total_pairs: max_pairs,
                fuel_per_eval: fuel,
            },
        ),
        Command::Check {
            files,
            target,
            input,
            domain,
            decisions,
            corpus,
            kernel,
            show_vcl,
            max_inputs,
            fuel,
        } => exec_check(
            format,
            &files,
            decisions.as_deref(),
            corpus.as_deref(),
            &target,
            input.as_deref(),
            domain.as_deref(),
            kernel,
            show_vcl,
            SearchBudget {
                max_inputs,
                max_outputs_per_input: 1,
                max_total_pairs: max_inputs,
                fuel_per_eval: fuel,
            },
        ),
        Command::Falsify {
            files,
            target,
            input,
            domain,
            decisions,
            corpus,
            max_inputs,
            fuel,
            max_shrink_steps,
            local_obligations,
            obligation,
        } => exec_falsify(
            format,
            &files,
            decisions.as_deref(),
            corpus.as_deref(),
            &target,
            input.as_deref(),
            domain.as_deref(),
            SearchBudget {
                max_inputs,
                max_outputs_per_input: 1,
                max_total_pairs: max_inputs,
                fuel_per_eval: fuel,
            },
            ShrinkBudget {
                max_steps: max_shrink_steps,
                fuel_per_eval: fuel,
            },
            local_obligations,
            obligation.as_deref(),
        ),
        Command::Diff {
            semantic: _,
            contracts,
            old_file,
            new_file,
            target,
            new_target,
            shared,
            input,
            output,
            domain,
            decisions,
            max_inputs,
            max_outputs,
            max_pairs,
            fuel,
        } => {
            if contracts {
                exec_diff_contracts(
                    format,
                    &old_file,
                    &new_file,
                    &shared,
                    &target,
                    new_target.as_deref().unwrap_or(&target),
                    input.as_deref(),
                    output.as_deref(),
                    domain.as_deref(),
                    decisions.as_deref(),
                    SearchBudget {
                        max_inputs,
                        max_outputs_per_input: max_outputs,
                        max_total_pairs: max_pairs,
                        fuel_per_eval: fuel,
                    },
                )
            } else {
                exec_diff(
                    format,
                    &old_file,
                    &new_file,
                    &shared,
                    &target,
                    new_target.as_deref().unwrap_or(&target),
                    input.as_deref(),
                    domain.as_deref(),
                    decisions.as_deref(),
                    SearchBudget {
                        max_inputs,
                        max_outputs_per_input: 1,
                        max_total_pairs: max_inputs,
                        fuel_per_eval: fuel,
                    },
                )
            }
        }
        Command::Audit {
            show,
            decisions,
            proof,
            alethe,
            obligation,
            cert,
            fuel,
            no_cache,
            diagnose_unproved,
            input,
            domain,
            files,
        } => exec_audit(
            format,
            &files,
            decisions.as_deref(),
            show.as_deref(),
            proof.as_deref(),
            alethe.as_deref(),
            obligation.as_deref(),
            cert.as_deref(),
            no_cache,
            diagnose_unproved,
            input.as_deref(),
            domain.as_deref(),
            fuel,
        ),
        Command::Prove {
            files,
            proof,
            alethe,
            target,
            obligation,
            solver,
            solver_cmd,
            solver_timeout_ms,
            emit_smt2,
            emit_alethe,
            cert_out,
            fuel,
        } => exec_prove(
            format,
            &files,
            proof.as_deref(),
            alethe.as_deref(),
            target.as_deref(),
            obligation.as_deref(),
            solver,
            solver_cmd.as_deref(),
            solver_timeout_ms,
            emit_smt2.as_deref(),
            emit_alethe.as_deref(),
            cert_out.as_deref(),
            fuel,
        ),
        Command::Codegen {
            files,
            target,
            prefix,
            rust_mode,
            output,
            proof,
            alethe,
            proof_target,
            obligation,
            fuel,
        } => exec_codegen(
            format,
            &files,
            target,
            prefix.as_deref(),
            rust_mode,
            output.as_deref(),
            &proof,
            &alethe,
            &proof_target,
            &obligation,
            fuel,
        ),
        Command::ExportC {
            files,
            target,
            oracle,
            prefix,
            input,
            domain,
            decisions,
            corpus,
            no_sample,
            max_inputs,
            fuel,
            output,
        } => exec_export_c(
            format,
            &files,
            &target,
            oracle.as_deref(),
            &prefix,
            input.as_deref(),
            domain.as_deref(),
            decisions.as_deref(),
            corpus.as_deref(),
            no_sample,
            max_inputs,
            fuel,
            output.as_deref(),
        ),
        Command::ExportRust {
            files,
            target,
            oracle,
            input,
            domain,
            decisions,
            corpus,
            no_sample,
            max_inputs,
            fuel,
            output,
        } => exec_export_rust(
            format,
            &files,
            &target,
            oracle.as_deref(),
            input.as_deref(),
            domain.as_deref(),
            decisions.as_deref(),
            corpus.as_deref(),
            no_sample,
            max_inputs,
            fuel,
            output.as_deref(),
        ),
        Command::Gate {
            config,
            no_cache,
            write_lock,
            lockfile,
            fuel,
        } => exec_gate(
            format,
            &GateOptions {
                config_path: config,
                no_cache,
                write_lock,
                lockfile_override: lockfile,
                fuel,
            },
        ),
        Command::Clarify {
            files,
            draft_b,
            target,
            new_target,
            input,
            output,
            domain,
            decisions,
            solve_cross_laws,
            max_inputs,
            max_outputs,
            max_pairs,
            fuel,
            decide_id,
            select,
            rationale,
            write_decision,
            supersedes,
            confirm_human,
        } => exec_clarify(
            format,
            &ClarifyOptions {
                files,
                draft_b,
                target,
                new_target,
                inline_input: input,
                inline_output: output,
                domain_file: domain,
                decisions_path: decisions,
                solve_cross_laws,
                max_inputs,
                max_outputs,
                max_pairs,
                fuel,
                decide_id,
                select,
                rationale,
                write_decision,
                supersedes,
                confirm_human,
            },
        ),
    }
}

fn load_source_files(paths: &[PathBuf]) -> Result<Vec<(String, String)>, Diagnostic> {
    let mut out = Vec::new();
    for p in paths {
        if p.is_dir() {
            let mut entries: Vec<PathBuf> = fs::read_dir(p)
                .map_err(|e| {
                    Diagnostic::new(
                        DiagCode::E0001IoOrCli,
                        format!("failed to read directory '{}': {e}", p.display()),
                        None,
                    )
                })?
                .filter_map(|e| e.ok().map(|de| de.path()))
                .filter(|path| path.extension().and_then(|s| s.to_str()) == Some("vch"))
                .collect();
            entries.sort();
            for ep in entries {
                let content = fs::read_to_string(&ep).map_err(|e| {
                    Diagnostic::new(
                        DiagCode::E0001IoOrCli,
                        format!("failed to read '{}': {e}", ep.display()),
                        None,
                    )
                })?;
                out.push((ep.display().to_string(), content));
            }
        } else {
            let content = fs::read_to_string(p).map_err(|e| {
                Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read '{}': {e}", p.display()),
                    None,
                )
            })?;
            out.push((p.display().to_string(), content));
        }
    }
    expand_out_of_line_mod_sources(&mut out)?;
    Ok(out)
}

pub(crate) fn expand_out_of_line_mod_sources(
    sources: &mut Vec<(String, String)>,
) -> Result<(), Diagnostic> {
    use vouch_front::ast::ItemAst;
    use vouch_front::parse_source;
    use vouch_front::span::FileId;

    fn normalize_lex(path: &Path) -> PathBuf {
        let mut out = PathBuf::new();
        for comp in path.components() {
            match comp {
                std::path::Component::CurDir => {}
                std::path::Component::ParentDir => {
                    if !out.pop() {
                        out.push(std::path::Component::ParentDir);
                    }
                }
                other => out.push(other),
            }
        }
        out
    }

    fn base_dir_for_source(file_name: &str, is_mod_rs_style: bool) -> PathBuf {
        let p = Path::new(file_name);
        let parent = p.parent().unwrap_or_else(|| Path::new(""));
        if is_mod_rs_style {
            parent.to_path_buf()
        } else {
            let stem = p.file_stem().and_then(|s| s.to_str()).unwrap_or("");
            if parent.as_os_str().is_empty() {
                PathBuf::from(stem)
            } else {
                parent.join(stem)
            }
        }
    }

    fn register_disk_candidate(
        cand: PathBuf,
        is_mod_rs_style: bool,
        sources: &mut Vec<(String, String)>,
        canon_to_idx: &mut BTreeMap<PathBuf, usize>,
        visited_scans: &mut BTreeSet<(usize, bool)>,
        queue: &mut VecDeque<(usize, bool)>,
    ) -> Result<(), Diagnostic> {
        if !cand.is_file() {
            return Ok(());
        }
        let canon = fs::canonicalize(&cand).unwrap_or_else(|_| normalize_lex(&cand));
        let idx = if let Some(&existing) = canon_to_idx.get(&canon) {
            existing
        } else {
            let content = fs::read_to_string(&cand).map_err(|e| {
                Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read '{}': {e}", cand.display()),
                    None,
                )
            })?;
            let new_idx = sources.len();
            sources.push((cand.display().to_string(), content));
            canon_to_idx.insert(canon, new_idx);
            new_idx
        };
        if visited_scans.insert((idx, is_mod_rs_style)) {
            queue.push_back((idx, is_mod_rs_style));
        }
        Ok(())
    }

    fn scan_items(
        items: &[ItemAst],
        cur_dir: &Path,
        sources: &mut Vec<(String, String)>,
        canon_to_idx: &mut BTreeMap<PathBuf, usize>,
        visited_scans: &mut BTreeSet<(usize, bool)>,
        queue: &mut VecDeque<(usize, bool)>,
    ) -> Result<(), Diagnostic> {
        for item in items {
            let ItemAst::Mod(m) = item else {
                continue;
            };
            if matches!(m.name.as_str(), "self" | "super" | "crate") {
                continue;
            }
            match &m.items {
                Some(inner) => {
                    let sub_dir = if cur_dir.as_os_str().is_empty() {
                        PathBuf::from(&m.name)
                    } else {
                        cur_dir.join(&m.name)
                    };
                    scan_items(inner, &sub_dir, sources, canon_to_idx, visited_scans, queue)?;
                }
                None => {
                    let file_cand = if cur_dir.as_os_str().is_empty() {
                        PathBuf::from(format!("{}.vch", m.name))
                    } else {
                        cur_dir.join(format!("{}.vch", m.name))
                    };
                    let dir_cand = if cur_dir.as_os_str().is_empty() {
                        PathBuf::from(&m.name).join("mod.vch")
                    } else {
                        cur_dir.join(&m.name).join("mod.vch")
                    };
                    register_disk_candidate(
                        file_cand,
                        false,
                        sources,
                        canon_to_idx,
                        visited_scans,
                        queue,
                    )?;
                    register_disk_candidate(
                        dir_cand,
                        true,
                        sources,
                        canon_to_idx,
                        visited_scans,
                        queue,
                    )?;
                }
            }
        }
        Ok(())
    }

    let mut canon_to_idx: BTreeMap<PathBuf, usize> = BTreeMap::new();
    let mut visited_scans: BTreeSet<(usize, bool)> = BTreeSet::new();
    let mut queue: VecDeque<(usize, bool)> = VecDeque::new();
    for (idx, (fname, _)) in sources.iter().enumerate() {
        let p = Path::new(fname);
        let canon = fs::canonicalize(p).unwrap_or_else(|_| normalize_lex(p));
        canon_to_idx.entry(canon).or_insert(idx);
        visited_scans.insert((idx, true));
        queue.push_back((idx, true));
    }

    while let Some((idx, is_mod_rs_style)) = queue.pop_front() {
        let (fname, src) = (&sources[idx].0.clone(), &sources[idx].1.clone());
        let Ok(ast) = parse_source(FileId(0), src) else {
            continue;
        };
        let cur_dir = base_dir_for_source(fname, is_mod_rs_style);
        scan_items(
            &ast.items,
            &cur_dir,
            sources,
            &mut canon_to_idx,
            &mut visited_scans,
            &mut queue,
        )?;
    }

    Ok(())
}

#[derive(Serialize)]
struct JsonDiagnostic {
    code: String,
    message: String,
    location: Option<SourceLocation>,
}

fn render_diagnostics(
    format: OutputFormat,
    sm: Option<&SourceMap>,
    diags: &[Diagnostic],
) -> CliOutcome {
    match format {
        OutputFormat::Text => {
            let mut lines = Vec::with_capacity(diags.len());
            for d in diags {
                if let Some(sm) = sm {
                    lines.push(sm.format_diagnostic(d));
                } else {
                    lines.push(format!("error[{}]: {}", d.code, d.message));
                }
            }
            CliOutcome {
                exit_code: 2,
                stdout: String::new(),
                stderr: lines.join("\n") + "\n",
            }
        }
        OutputFormat::Json => {
            let items: Vec<JsonDiagnostic> = diags
                .iter()
                .map(|d| JsonDiagnostic {
                    code: d.code.to_string(),
                    message: d.message.clone(),
                    location: d.span.and_then(|sp| sm.and_then(|m| m.locate(sp))),
                })
                .collect();
            let payload = serde_json::json!({
                "diagnostics": items,
                "exit_code": 2,
            });
            CliOutcome {
                exit_code: 2,
                stdout: serde_json::to_string_pretty(&payload).unwrap() + "\n",
                stderr: String::new(),
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn exec_probe(
    format: OutputFormat,
    files: &[PathBuf],
    target: &str,
    inline_input: Option<&str>,
    inline_output: Option<&str>,
    domain_file: Option<&Path>,
    solve_cross_laws: bool,
    solver: SolverChoice,
    solver_cmd: Option<&str>,
    emit_smt2: Option<&Path>,
    solver_budget: SolverBudget,
    budget: SearchBudget,
) -> CliOutcome {
    let sources = match load_source_files(files) {
        Ok(s) => s,
        Err(d) => return render_diagnostics(format, None, &[d]),
    };
    let (sm, sir_res) = compile(&sources);
    let module = match sir_res {
        Ok(m) => m,
        Err(diags) => return render_diagnostics(format, Some(&sm), &diags),
    };

    let Some(contract) = module.find_contract(target) else {
        let diag = Diagnostic::new(
            DiagCode::E0202UnknownSymbol,
            format!("unknown contract '{target}'"),
            None,
        );
        return render_diagnostics(format, Some(&sm), &[diag]);
    };

    let loaded = if let Some(df) = domain_file {
        let raw = match fs::read_to_string(df) {
            Ok(s) => s,
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read domain file '{}': {e}", df.display()),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        match load_toml_domains(&module, &raw, &contract.params, Some(&contract.ret_ty)) {
            Ok(l) => l,
            Err(d) => return render_diagnostics(format, Some(&sm), &[d]),
        }
    } else {
        domain::LoadedDomains {
            input: None,
            output: None,
            sampling: None,
        }
    };

    let input_domain = if let Some(raw_in) = inline_input {
        match parse_inline_input_domain(raw_in, &contract.params) {
            Ok(d) => d,
            Err(diag) => return render_diagnostics(format, Some(&sm), &[diag]),
        }
    } else if let Some(d) = loaded.input {
        d
    } else if contract.params.is_empty() {
        vouch_explore::InputDomainSpec::Product {
            param_domains: vec![],
        }
    } else if contract.params.iter().all(|p| p.ty == ValType::Bool) {
        vouch_explore::InputDomainSpec::Product {
            param_domains: contract
                .params
                .iter()
                .map(|p| (p.name.clone(), ScalarDomain::bool_full()))
                .collect(),
        }
    } else {
        let diag = Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            format!("missing `--input` or `--domain` for contract '{target}'"),
            Some(contract.span),
        );
        return render_diagnostics(format, Some(&sm), &[diag]);
    };

    let output_domain = if let Some(raw_out) = inline_output {
        match parse_scalar_domain(raw_out, &contract.ret_ty) {
            Ok(d) => OutputDomainSpec::Scalar(d),
            Err(diag) => return render_diagnostics(format, Some(&sm), &[diag]),
        }
    } else if let Some(d) = loaded.output {
        d
    } else if contract.ret_ty == ValType::Bool {
        OutputDomainSpec::Scalar(ScalarDomain::bool_full())
    } else {
        let diag = Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            format!(
                "missing `--output` or `--domain` to bound return type {} of '{target}'",
                contract.ret_ty
            ),
            Some(contract.span),
        );
        return render_diagnostics(format, Some(&sm), &[diag]);
    };

    if solve_cross_laws {
        let backend = match solver {
            SolverChoice::Cdcl => SolverBackend::Cdcl,
            SolverChoice::Smtlib => SolverBackend::SmtLib {
                cmd: solver_cmd.map(ToString::to_string),
            },
        };
        let want_smt2 = emit_smt2.is_some() || matches!(backend, SolverBackend::SmtLib { .. });
        let report = probe_contract_cross_laws(
            &module,
            contract,
            &input_domain,
            &output_domain,
            &backend,
            want_smt2,
            budget,
            solver_budget,
        );
        if let (Some(smt_path), Some(script)) = (emit_smt2, &report.smt2) {
            if let Some(parent) = smt_path.parent()
                && !parent.as_os_str().is_empty()
                && let Err(e) = fs::create_dir_all(parent)
            {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to create directory '{}': {e}", parent.display()),
                    None,
                );
                return render_diagnostics(format, None, &[d]);
            }
            if let Err(e) = fs::write(smt_path, script) {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to write '{}': {e}", smt_path.display()),
                    None,
                );
                return render_diagnostics(format, None, &[d]);
            }
        }
        let exit_code = report.finding.exit_code();
        return match format {
            OutputFormat::Json => {
                let mut val = serde_json::to_value(&report).unwrap();
                if let Some(obj) = val.as_object_mut() {
                    obj.insert("exit_code".to_string(), serde_json::json!(exit_code));
                }
                CliOutcome {
                    exit_code,
                    stdout: serde_json::to_string_pretty(&val).unwrap() + "\n",
                    stderr: String::new(),
                }
            }
            OutputFormat::Text => CliOutcome {
                exit_code,
                stdout: format_cross_probe_text(&report),
                stderr: String::new(),
            },
        };
    }

    let report = probe_contract(&module, contract, &input_domain, &output_domain, budget);
    let exit_code = report.finding.exit_code();
    let location = sm.locate(report.target_span);

    match format {
        OutputFormat::Json => {
            let mut val = serde_json::to_value(&report).unwrap();
            if let Some(obj) = val.as_object_mut() {
                obj.remove("target_span");
                obj.insert(
                    "location".to_string(),
                    serde_json::to_value(&location).unwrap(),
                );
                obj.insert("exit_code".to_string(), serde_json::json!(exit_code));
            }
            CliOutcome {
                exit_code,
                stdout: serde_json::to_string_pretty(&val).unwrap() + "\n",
                stderr: String::new(),
            }
        }
        OutputFormat::Text => CliOutcome {
            exit_code,
            stdout: format_probe_text(&report, location.as_ref()),
            stderr: String::new(),
        },
    }
}

fn format_probe_text(report: &ProbeReport, loc: Option<&SourceLocation>) -> String {
    let mut out = String::new();
    use std::fmt::Write;
    let _ = writeln!(
        &mut out,
        "probe {} => {:?} (contract digest: {})",
        report.target,
        report.finding,
        &report.contract_digest[..12]
    );
    if let Some(l) = loc {
        let _ = writeln!(&mut out, "  location: {}:{}:{}", l.file, l.line, l.column);
    }
    let _ = writeln!(
        &mut out,
        "  input domain: {} (exhausts type: {})",
        report.input_domain, report.input_exhausts_type
    );
    let _ = writeln!(
        &mut out,
        "  output domain: {} (exhausts type: {}, domain exhausted: {})",
        report.output_domain, report.output_exhausts_type, report.exhausted
    );
    let _ = writeln!(
        &mut out,
        "  counts: inputs_tried={}, valid_inputs={}, outputs_tried={}, pairs_checked={}",
        report.inputs_tried, report.valid_inputs, report.outputs_tried, report.pairs_checked
    );
    if !report.active_rules.is_empty() {
        let _ = writeln!(
            &mut out,
            "  active rules: {}",
            report.active_rules.join("; ")
        );
    }
    if !report.omitted_laws.is_empty() {
        let _ = writeln!(
            &mut out,
            "  omitted cross-input laws (local candidate only): {}",
            report.omitted_laws.join(", ")
        );
    }
    if let Some(inp) = &report.input {
        let rendered = inp
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(&mut out, "  input: ({rendered})");
    }
    if !report.witnesses.is_empty() {
        let rendered = report
            .witnesses
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(&mut out, "  witnesses: [{rendered}]");
    }
    if report.finding == ProbeFinding::BoundedUnique {
        let _ = writeln!(
            &mut out,
            "  scope: bounded uniqueness within explicit input/output intervals only (not universal Proved)"
        );
    }
    out
}

fn format_cross_probe_text(report: &CrossProbeReport) -> String {
    let mut out = String::new();
    use std::fmt::Write;
    let _ = writeln!(
        &mut out,
        "probe {} [cross-law solver={}] => {:?} (contract digest: {})",
        report.target,
        report.solver_backend,
        report.finding,
        &report.contract_digest[..12]
    );
    let _ = writeln!(
        &mut out,
        "  input domain: {} (exhausts type: {}, valid inputs: {})",
        report.input_domain, report.input_exhausts_type, report.valid_inputs
    );
    let _ = writeln!(
        &mut out,
        "  output domain: {} (exhausts type: {}, outputs per input: {})",
        report.output_domain, report.output_exhausts_type, report.outputs_per_input
    );
    if !report.grounded_laws.is_empty() {
        let _ = writeln!(
            &mut out,
            "  grounded cross-input laws ({} instances): {}",
            report.grounded_instances,
            report.grounded_laws.join(", ")
        );
    }
    if !report.partially_grounded_laws.is_empty() {
        let _ = writeln!(
            &mut out,
            "  partially grounded laws (some calls fall outside input domain): {}",
            report.partially_grounded_laws.join(", ")
        );
    }
    if let Some(diff) = &report.diff_input {
        let rendered = diff
            .iter()
            .map(|(k, v)| format!("{k}={v}"))
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(&mut out, "  distinguishing input: ({rendered})");
    }
    if !report.witnesses.is_empty() {
        let rendered = report
            .witnesses
            .iter()
            .map(ToString::to_string)
            .collect::<Vec<_>>()
            .join(", ");
        let _ = writeln!(&mut out, "  global table witnesses: [{rendered}]");
    }
    if let Some(msg) = &report.backend_message {
        let _ = writeln!(&mut out, "  backend note: {msg}");
    }
    if report.finding == vouch_explore::CrossProbeFinding::BoundedGlobalUnique {
        let _ = writeln!(
            &mut out,
            "  scope: bounded global uniqueness within explicit domain only (not universal Proved)"
        );
    }
    out
}

fn resolve_target_function<'a>(module: &'a SirModule, name: &str) -> Option<&'a SirFunction> {
    if let Some(f) = module.find_function(name) {
        return Some(f);
    }
    if let Some(c) = module.find_contract(name)
        && let Some(body_fid) = c.spec_body_fn
    {
        return module.function(body_fid);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn exec_check(
    format: OutputFormat,
    files: &[PathBuf],
    decisions_path: Option<&Path>,
    corpus_path: Option<&Path>,
    target: &str,
    inline_input: Option<&str>,
    domain_file: Option<&Path>,
    run_kernel: bool,
    show_vcl: bool,
    budget: SearchBudget,
) -> CliOutcome {
    let mut all_paths: Vec<PathBuf> = files.to_vec();
    if let Some(dp) = decisions_path {
        all_paths.push(dp.to_path_buf());
    }
    let sources = match load_source_files(&all_paths) {
        Ok(s) => s,
        Err(d) => return render_diagnostics(format, None, &[d]),
    };
    let (sm, sir_res) = compile(&sources);
    let module = match sir_res {
        Ok(m) => m,
        Err(diags) => return render_diagnostics(format, Some(&sm), &diags),
    };

    let Some(target_fn) = resolve_target_function(&module, target) else {
        let msg = if module.find_contract(target).is_some() {
            format!(
                "'{target}' is an abstract contract with no executable body; use `vouch probe --target {target}` or check a candidate function"
            )
        } else {
            format!("unknown candidate function '{target}'")
        };
        let diag = Diagnostic::new(DiagCode::E0202UnknownSymbol, msg, None);
        return render_diagnostics(format, Some(&sm), &[diag]);
    };

    let loaded = if let Some(df) = domain_file {
        let raw = match fs::read_to_string(df) {
            Ok(s) => s,
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read domain file '{}': {e}", df.display()),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        match load_toml_domains(&module, &raw, &target_fn.params, None) {
            Ok(l) => l,
            Err(d) => return render_diagnostics(format, Some(&sm), &[d]),
        }
    } else {
        domain::LoadedDomains {
            input: None,
            output: None,
            sampling: None,
        }
    };

    let input_domain = if let Some(raw_in) = inline_input {
        match parse_inline_input_domain(raw_in, &target_fn.params) {
            Ok(d) => Some(d),
            Err(diag) => return render_diagnostics(format, Some(&sm), &[diag]),
        }
    } else {
        loaded.input
    };

    let corpus_cases: Vec<CorpusCase> = if let Some(cp) = corpus_path {
        match load_corpus(cp, &module) {
            Ok(cs) => cs,
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to load corpus '{}': {e}", cp.display()),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        }
    } else {
        Vec::new()
    };

    let mut kernel_certs: Vec<VclCertificate> = Vec::new();
    let mut dec_verifications: Vec<DecisionDualVerification> = Vec::new();
    let mut rendered_vcl: Vec<String> = Vec::new();

    if run_kernel {
        let mut lowered = match lower_function_env(&module, &sm, target_fn.id) {
            Ok(l) => l,
            Err(e) => {
                let diag = Diagnostic::new(
                    DiagCode::E0301KernelAdmission,
                    e.to_string(),
                    Some(e.span()),
                );
                return render_diagnostics(format, Some(&sm), &[diag]);
            }
        };

        let report = check_candidate_with_corpus(
            &module,
            target_fn,
            input_domain.as_ref(),
            loaded.sampling.as_ref(),
            &[],
            &corpus_cases,
            budget,
        );

        let mut dec_goals = Vec::new();
        if let vouch_front::sema::FnRole::Candidate(cid) | vouch_front::sema::FnRole::SpecBody(cid) =
            target_fn.role
            && let Some(contract) = module.contract(cid)
        {
            for &did in &contract.decisions {
                if let Some(dec) = module.decision(did) {
                    match lower_decision_goal_any(&module, &sm, target_fn, dec, &mut lowered.env) {
                        Ok(g) => dec_goals.push((dec, g)),
                        Err(e) => {
                            let diag = Diagnostic::new(
                                DiagCode::E0301KernelAdmission,
                                e.to_string(),
                                Some(e.span()),
                            );
                            return render_diagnostics(format, Some(&sm), &[diag]);
                        }
                    }
                }
            }
        }

        if show_vcl {
            for d in &lowered.env.defs {
                rendered_vcl.push(format_def(d, &lowered.env));
            }
        }

        let admitted = match admit_env(&lowered.env) {
            Ok(a) => a,
            Err(ke) => {
                let diag = Diagnostic::new(
                    DiagCode::E0301KernelAdmission,
                    ke.to_string(),
                    Some(target_fn.span),
                );
                return render_diagnostics(format, Some(&sm), &[diag]);
            }
        };

        // Either evaluator may run out of fuel first. Only completed comparisons
        // can contribute evidence when the overall verdict is inconclusive.
        let budget_exhausted = |certs: &[VclCertificate], checks: &[DecisionDualVerification]| {
            let incomplete = CheckReport {
                finding: CheckFinding::BudgetExhausted,
                failure: None,
                error: None,
                ..report.clone()
            };
            render_check_output(format, &sm, &incomplete, 3, certs, checks, &rendered_vcl)
        };
        if report.finding == CheckFinding::BudgetExhausted {
            return budget_exhausted(&[], &[]);
        }

        let cert_target_def = lowered.via_dec_eval_def.unwrap_or(lowered.target_def);
        let bound_contract_ret_ty: Option<&ValType> = target_fn
            .via
            .as_ref()
            .and_then(|v| module.contract(v.contract_id))
            .map(|c| &c.ret_ty);

        for (dec, lowered_goal) in dec_goals {
            let empty = BTreeMap::new();
            let x_sir: Vec<SirValue> = dec
                .inputs
                .iter()
                .filter_map(|ie| {
                    vouch_explore::evaluate_expr_with_locals(
                        &module,
                        ie,
                        &empty,
                        budget.fuel_per_eval,
                        None,
                    )
                    .ok()
                })
                .collect();

            match (&dec.expect, lowered_goal) {
                (DecisionExpect::Exact(exp_expr), LoweredDecisionGoal::EvalEq(goal)) => {
                    let dec_expect_sir = vouch_explore::evaluate_expr_with_locals(
                        &module,
                        exp_expr,
                        &empty,
                        budget.fuel_per_eval,
                        None,
                    )
                    .ok();

                    if let (Some(_via), Some(c_ret_ty)) = (&target_fn.via, bound_contract_ret_ty) {
                        let via_eval_opt = if x_sir.len() == dec.inputs.len() {
                            evaluate_candidate_via(&module, target_fn, &x_sir, budget.fuel_per_eval)
                                .ok()
                        } else {
                            None
                        };

                        match check_eval_eq(&admitted, &goal, budget.fuel_per_eval) {
                            Ok(cert) => {
                                if let Err(bind_err) = verify_certificate_binding(
                                    &cert,
                                    &goal.goal_id,
                                    &admitted,
                                    cert_target_def,
                                ) {
                                    return render_divergence(format, &bind_err);
                                }
                                let Some(ve) = &via_eval_opt else {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "dual-eval divergence on '{}': SIR evaluation unavailable while VCL proved {}",
                                            dec.name, cert.canonical_value
                                        ),
                                    );
                                };
                                let Some(exp_sir) = &dec_expect_sir else {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "dual-eval divergence on '{}': SIR expectation unavailable while VCL proved {}",
                                            dec.name, cert.canonical_value
                                        ),
                                    );
                                };
                                let expected_sir_tuple = match (&ve.projected, ve.adapter_ok) {
                                    (Some(proj), true) => Some(VclValue::Tuple(vec![
                                        VclValue::Bool(true),
                                        sir_to_vcl_val_in_module(&module, proj, c_ret_ty),
                                    ])),
                                    _ => None,
                                };
                                if expected_sir_tuple.as_ref() != Some(&cert.canonical_value) {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "dual-eval divergence on '{}': SIR adapter_ok={} raw={} inout_after={:?}, VCL={}",
                                            dec.name,
                                            ve.adapter_ok,
                                            ve.raw_return,
                                            ve.inout_after,
                                            cert.canonical_value
                                        ),
                                    );
                                }
                                let expected_rhs_tuple = VclValue::Tuple(vec![
                                    VclValue::Bool(true),
                                    sir_to_vcl_val_in_module(&module, exp_sir, c_ret_ty),
                                ]);
                                if expected_rhs_tuple != cert.canonical_value {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "dual-eval expectation divergence on '{}': SIR expect={}, VCL proved={}",
                                            dec.name, exp_sir, cert.canonical_value
                                        ),
                                    );
                                }
                                dec_verifications.push(DecisionDualVerification {
                                    decision: dec.name.clone(),
                                    goal_id: cert.goal_id.clone(),
                                    sir_result: ve
                                        .projected
                                        .as_ref()
                                        .map(ToString::to_string)
                                        .unwrap_or_else(|| "<unavailable>".to_string()),
                                    vcl_result: cert.canonical_value.to_string(),
                                    dec_expect: exp_sir.to_string(),
                                    evidence_scope:
                                        "ClosedInputEvalEq (single closed DEC input + AdapterOk only; not universal Proved)"
                                            .to_string(),
                                    raw_return: Some(ve.raw_return.to_string()),
                                    inout_after: Some(ve.inout_after.clone()),
                                    adapter_ok: Some(ve.adapter_ok),
                                    projected_output: ve.projected.as_ref().map(ToString::to_string),
                                });
                                kernel_certs.push(cert);
                            }
                            Err(KernelError::EvalNotEqual {
                                lhs_value,
                                rhs_value,
                                ..
                            }) => {
                                if let Some(exp_sir) = &dec_expect_sir {
                                    let expected_rhs_tuple = VclValue::Tuple(vec![
                                        VclValue::Bool(true),
                                        sir_to_vcl_val_in_module(&module, exp_sir, c_ret_ty),
                                    ]);
                                    if expected_rhs_tuple != *rhs_value {
                                        return render_divergence(
                                            format,
                                            &format!(
                                                "dual-eval expectation divergence on '{}': SIR expect={}, VCL rhs={}",
                                                dec.name, exp_sir, rhs_value
                                            ),
                                        );
                                    }
                                }
                                if let Some(ve) = &via_eval_opt
                                    && let VclValue::Tuple(items) = lhs_value.as_ref()
                                    && items.len() == 2
                                    && let VclValue::Bool(vcl_ok) = items[0]
                                {
                                    let vcl_obs = &items[1];
                                    if ve.adapter_ok != vcl_ok {
                                        return render_divergence(
                                            format,
                                            &format!(
                                                "dual-eval AdapterOk divergence on '{}': SIR adapter_ok={}, VCL={} (expect={})",
                                                dec.name, ve.adapter_ok, lhs_value, rhs_value
                                            ),
                                        );
                                    }
                                    if ve.adapter_ok
                                        && let Some(proj) = &ve.projected
                                        && sir_to_vcl_val_in_module(&module, proj, c_ret_ty)
                                            != *vcl_obs
                                    {
                                        return render_divergence(
                                            format,
                                            &format!(
                                                "dual-eval observation divergence on '{}': SIR={}, VCL={} (expect={})",
                                                dec.name, proj, vcl_obs, rhs_value
                                            ),
                                        );
                                    }
                                }
                            }
                            Err(KernelError::GoalBindingMismatch { reason }) => {
                                return render_divergence(format, &reason);
                            }
                            Err(KernelError::BudgetExhausted { .. }) => {
                                return budget_exhausted(&kernel_certs, &dec_verifications);
                            }
                            Err(other) => {
                                let diag = Diagnostic::new(
                                    DiagCode::E0301KernelAdmission,
                                    other.to_string(),
                                    Some(dec.span),
                                );
                                return render_diagnostics(format, Some(&sm), &[diag]);
                            }
                        }
                        continue;
                    }

                    let sir_eval_opt = if x_sir.len() == dec.inputs.len() {
                        evaluate_function(&module, target_fn.id, &x_sir, budget.fuel_per_eval)
                            .ok()
                            .map(|(v, _)| v)
                    } else {
                        None
                    };

                    match check_eval_eq(&admitted, &goal, budget.fuel_per_eval) {
                        Ok(cert) => {
                            if let Err(bind_err) = verify_certificate_binding(
                                &cert,
                                &goal.goal_id,
                                &admitted,
                                lowered.target_def,
                            ) {
                                return render_divergence(format, &bind_err);
                            }
                            let Some(sir_val) = &sir_eval_opt else {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "dual-eval divergence on '{}': SIR evaluation unavailable while VCL proved {}",
                                        dec.name, cert.canonical_value
                                    ),
                                );
                            };
                            let Some(exp_sir) = &dec_expect_sir else {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "dual-eval divergence on '{}': SIR expectation unavailable while VCL proved {}",
                                        dec.name, cert.canonical_value
                                    ),
                                );
                            };
                            if sir_to_vcl_val_in_module(&module, sir_val, &target_fn.ret_ty)
                                != cert.canonical_value
                            {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "dual-eval divergence on '{}': SIR={}, VCL={}",
                                        dec.name, sir_val, cert.canonical_value
                                    ),
                                );
                            }
                            if sir_to_vcl_val_in_module(&module, exp_sir, &target_fn.ret_ty)
                                != cert.canonical_value
                            {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "dual-eval expectation divergence on '{}': SIR expect={}, VCL proved={}",
                                        dec.name, exp_sir, cert.canonical_value
                                    ),
                                );
                            }
                            dec_verifications.push(DecisionDualVerification {
                                decision: dec.name.clone(),
                                goal_id: cert.goal_id.clone(),
                                sir_result: sir_val.to_string(),
                                vcl_result: cert.canonical_value.to_string(),
                                dec_expect: exp_sir.to_string(),
                                evidence_scope:
                                    "ClosedInputEvalEq (single closed DEC input only; not universal Proved)"
                                        .to_string(),
                                raw_return: None,
                                inout_after: None,
                                adapter_ok: None,
                                projected_output: None,
                            });
                            kernel_certs.push(cert);
                        }
                        Err(KernelError::EvalNotEqual {
                            lhs_value,
                            rhs_value,
                            ..
                        }) => {
                            if let Some(exp_sir) = &dec_expect_sir
                                && sir_to_vcl_val_in_module(&module, exp_sir, &target_fn.ret_ty)
                                    != *rhs_value
                            {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "dual-eval expectation divergence on '{}': SIR expect={}, VCL rhs={}",
                                        dec.name, exp_sir, rhs_value
                                    ),
                                );
                            }
                            if let Some(sir_val) = &sir_eval_opt
                                && sir_to_vcl_val_in_module(&module, sir_val, &target_fn.ret_ty)
                                    != *lhs_value
                            {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "dual-eval divergence on '{}': SIR={}, VCL={} (expect={})",
                                        dec.name, sir_val, lhs_value, rhs_value
                                    ),
                                );
                            }
                        }
                        Err(KernelError::GoalBindingMismatch { reason }) => {
                            return render_divergence(format, &reason);
                        }
                        Err(KernelError::BudgetExhausted { .. }) => {
                            return budget_exhausted(&kernel_certs, &dec_verifications);
                        }
                        Err(other) => {
                            let diag = Diagnostic::new(
                                DiagCode::E0301KernelAdmission,
                                other.to_string(),
                                Some(dec.span),
                            );
                            return render_diagnostics(format, Some(&sm), &[diag]);
                        }
                    }
                }
                (
                    DecisionExpect::Where {
                        binder_id,
                        binder_name,
                        predicate,
                        ..
                    },
                    LoweredDecisionGoal::EvalPred(pred_goal),
                ) => {
                    if let (Some(_via), Some(c_ret_ty)) = (&target_fn.via, bound_contract_ret_ty) {
                        let via_eval_opt = if x_sir.len() == dec.inputs.len() {
                            evaluate_candidate_via(&module, target_fn, &x_sir, budget.fuel_per_eval)
                                .ok()
                        } else {
                            None
                        };
                        match check_eval_pred(&admitted, &pred_goal, budget.fuel_per_eval) {
                            Ok(cert) => {
                                if let Err(bind_err) = verify_certificate_binding(
                                    &cert,
                                    &pred_goal.goal_id,
                                    &admitted,
                                    cert_target_def,
                                ) {
                                    return render_divergence(format, &bind_err);
                                }
                                let Some(ve) = &via_eval_opt else {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "dual-eval divergence on '{}': SIR evaluation unavailable while VCL proved {}",
                                            dec.name, cert.canonical_value
                                        ),
                                    );
                                };
                                let expected_sir_tuple = match (&ve.projected, ve.adapter_ok) {
                                    (Some(proj), true) => Some(VclValue::Tuple(vec![
                                        VclValue::Bool(true),
                                        sir_to_vcl_val_in_module(&module, proj, c_ret_ty),
                                    ])),
                                    _ => None,
                                };
                                if expected_sir_tuple.as_ref() != Some(&cert.canonical_value) {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "dual-eval divergence on '{}': SIR adapter_ok={} raw={} inout_after={:?}, VCL={}",
                                            dec.name,
                                            ve.adapter_ok,
                                            ve.raw_return,
                                            ve.inout_after,
                                            cert.canonical_value
                                        ),
                                    );
                                }
                                let Some(proj) = &ve.projected else {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "dual-eval divergence on '{}': SIR projection missing while VCL proved {}",
                                            dec.name, cert.canonical_value
                                        ),
                                    );
                                };
                                let mut pred_locals = BTreeMap::new();
                                pred_locals.insert(*binder_id, proj.clone());
                                let sir_pred = vouch_explore::evaluate_expr_with_locals(
                                    &module,
                                    predicate,
                                    &pred_locals,
                                    budget.fuel_per_eval,
                                    None,
                                );
                                if sir_pred != Ok(SirValue::Bool(true)) {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "dual-eval expect_where divergence on '{}': SIR predicate={sir_pred:?}, VCL proved true",
                                            dec.name
                                        ),
                                    );
                                }
                                dec_verifications.push(DecisionDualVerification {
                                    decision: dec.name.clone(),
                                    goal_id: cert.goal_id.clone(),
                                    sir_result: proj.to_string(),
                                    vcl_result: cert.canonical_value.to_string(),
                                    dec_expect: format!("expect_where |{binder_name}| ... == true"),
                                    evidence_scope:
                                        "ClosedInputEvalPred (single closed expect_where DEC input + AdapterOk only; not universal Proved)"
                                            .to_string(),
                                    raw_return: Some(ve.raw_return.to_string()),
                                    inout_after: Some(ve.inout_after.clone()),
                                    adapter_ok: Some(ve.adapter_ok),
                                    projected_output: Some(proj.to_string()),
                                });
                                kernel_certs.push(cert);
                            }
                            Err(KernelError::EvalNotEqual { .. }) => {
                                if let Some(ve) = &via_eval_opt
                                    && ve.adapter_ok
                                    && let Some(proj) = &ve.projected
                                {
                                    let mut pred_locals = BTreeMap::new();
                                    pred_locals.insert(*binder_id, proj.clone());
                                    if vouch_explore::evaluate_expr_with_locals(
                                        &module,
                                        predicate,
                                        &pred_locals,
                                        budget.fuel_per_eval,
                                        None,
                                    ) == Ok(SirValue::Bool(true))
                                    {
                                        return render_divergence(
                                            format,
                                            &format!(
                                                "dual-eval expect_where divergence on '{}': SIR passed while VCL predicate returned false",
                                                dec.name
                                            ),
                                        );
                                    }
                                }
                            }
                            Err(KernelError::GoalBindingMismatch { reason }) => {
                                return render_divergence(format, &reason);
                            }
                            Err(KernelError::BudgetExhausted { .. }) => {
                                return budget_exhausted(&kernel_certs, &dec_verifications);
                            }
                            Err(other) => {
                                let diag = Diagnostic::new(
                                    DiagCode::E0301KernelAdmission,
                                    other.to_string(),
                                    Some(dec.span),
                                );
                                return render_diagnostics(format, Some(&sm), &[diag]);
                            }
                        }
                        continue;
                    }

                    let sir_eval_opt = if x_sir.len() == dec.inputs.len() {
                        evaluate_function(&module, target_fn.id, &x_sir, budget.fuel_per_eval)
                            .ok()
                            .map(|(v, _)| v)
                    } else {
                        None
                    };
                    match check_eval_pred(&admitted, &pred_goal, budget.fuel_per_eval) {
                        Ok(cert) => {
                            if let Err(bind_err) = verify_certificate_binding(
                                &cert,
                                &pred_goal.goal_id,
                                &admitted,
                                lowered.target_def,
                            ) {
                                return render_divergence(format, &bind_err);
                            }
                            let Some(sir_val) = &sir_eval_opt else {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "dual-eval divergence on '{}': SIR evaluation unavailable while VCL proved {}",
                                        dec.name, cert.canonical_value
                                    ),
                                );
                            };
                            if sir_to_vcl_val_in_module(&module, sir_val, &target_fn.ret_ty)
                                != cert.canonical_value
                            {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "dual-eval divergence on '{}': SIR={}, VCL={}",
                                        dec.name, sir_val, cert.canonical_value
                                    ),
                                );
                            }
                            let mut pred_locals = BTreeMap::new();
                            pred_locals.insert(*binder_id, sir_val.clone());
                            let sir_pred = vouch_explore::evaluate_expr_with_locals(
                                &module,
                                predicate,
                                &pred_locals,
                                budget.fuel_per_eval,
                                None,
                            );
                            if sir_pred != Ok(SirValue::Bool(true)) {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "dual-eval expect_where divergence on '{}': SIR predicate={sir_pred:?}, VCL proved true",
                                        dec.name
                                    ),
                                );
                            }
                            dec_verifications.push(DecisionDualVerification {
                                decision: dec.name.clone(),
                                goal_id: cert.goal_id.clone(),
                                sir_result: sir_val.to_string(),
                                vcl_result: cert.canonical_value.to_string(),
                                dec_expect: format!("expect_where |{binder_name}| ... == true"),
                                evidence_scope:
                                    "ClosedInputEvalPred (single closed expect_where DEC input only; not universal Proved)"
                                        .to_string(),
                                raw_return: None,
                                inout_after: None,
                                adapter_ok: None,
                                projected_output: None,
                            });
                            kernel_certs.push(cert);
                        }
                        Err(KernelError::EvalNotEqual { .. }) => {
                            if let Some(sir_val) = &sir_eval_opt {
                                let mut pred_locals = BTreeMap::new();
                                pred_locals.insert(*binder_id, sir_val.clone());
                                if vouch_explore::evaluate_expr_with_locals(
                                    &module,
                                    predicate,
                                    &pred_locals,
                                    budget.fuel_per_eval,
                                    None,
                                ) == Ok(SirValue::Bool(true))
                                {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "dual-eval expect_where divergence on '{}': SIR passed while VCL predicate returned false",
                                            dec.name
                                        ),
                                    );
                                }
                            }
                        }
                        Err(KernelError::GoalBindingMismatch { reason }) => {
                            return render_divergence(format, &reason);
                        }
                        Err(KernelError::BudgetExhausted { .. }) => {
                            return budget_exhausted(&kernel_certs, &dec_verifications);
                        }
                        Err(other) => {
                            let diag = Diagnostic::new(
                                DiagCode::E0301KernelAdmission,
                                other.to_string(),
                                Some(dec.span),
                            );
                            return render_diagnostics(format, Some(&sm), &[diag]);
                        }
                    }
                }
                _ => {
                    return render_divergence(
                        format,
                        &format!(
                            "internal decision goal mismatch on '{}': expectation variant did not match lowered VCL goal",
                            dec.name
                        ),
                    );
                }
            }
        }

        if let Some(dom) = &input_domain {
            let (points, _) = dom.enumerate_bounded(budget.max_inputs);
            if let (Some(via), Some(contract)) = (
                &target_fn.via,
                target_fn
                    .via
                    .as_ref()
                    .and_then(|v| module.contract(v.contract_id)),
            ) {
                for (idx, x) in points.iter().enumerate() {
                    let contract_x: Vec<SirValue> = via
                        .contract_param_map
                        .iter()
                        .map(|&cand_idx| x[cand_idx].clone())
                        .collect();
                    if let Ok(ve) = evaluate_candidate_via(
                        &module,
                        target_fn,
                        &contract_x,
                        budget.fuel_per_eval,
                    ) {
                        let vcl_args: Vec<VclValue> = contract_x
                            .iter()
                            .zip(&contract.params)
                            .map(|(v, p)| sir_to_vcl_val_in_module(&module, v, &p.ty))
                            .collect();
                        if let Some(proj) = &ve.projected {
                            let goal = make_closed_via_goal(
                                format!("{}::point_{idx}", target_fn.name),
                                cert_target_def,
                                target_fn.version.clone(),
                                &vcl_args,
                                ve.adapter_ok,
                                sir_to_vcl_val_in_module(&module, proj, &contract.ret_ty),
                            );
                            match check_eval_eq(&admitted, &goal, budget.fuel_per_eval) {
                                Ok(cert) => {
                                    if let Err(bind_err) = verify_certificate_binding(
                                        &cert,
                                        &goal.goal_id,
                                        &admitted,
                                        cert_target_def,
                                    ) {
                                        return render_divergence(format, &bind_err);
                                    }
                                    if kernel_certs.is_empty() && idx == 0 {
                                        kernel_certs.push(cert);
                                    }
                                }
                                Err(KernelError::BudgetExhausted { .. }) => {
                                    return budget_exhausted(&kernel_certs, &dec_verifications);
                                }
                                Err(e) => {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "dual-eval divergence at point #{idx} ({x:?}): {e}"
                                        ),
                                    );
                                }
                            }
                        } else {
                            let call_term = vouch_kernel::VclTerm::Call {
                                callee: cert_target_def,
                                args: vcl_args
                                    .into_iter()
                                    .map(|value| vouch_kernel::VclTerm::Lit {
                                        value,
                                        origin: None,
                                    })
                                    .collect(),
                                origin: None,
                            };
                            match vouch_kernel::eval_closed(
                                &admitted,
                                &call_term,
                                budget.fuel_per_eval,
                            ) {
                                Ok((VclValue::Tuple(items), _))
                                    if items.first() == Some(&VclValue::Bool(false)) => {}
                                Ok((other, _)) => {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "dual-eval AdapterOk divergence at point #{idx}: SIR adapter_ok=false, VCL={other}"
                                        ),
                                    );
                                }
                                Err(KernelError::BudgetExhausted { .. }) => {
                                    return budget_exhausted(&kernel_certs, &dec_verifications);
                                }
                                Err(e) => {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "dual-eval divergence at point #{idx} ({x:?}): {e}"
                                        ),
                                    );
                                }
                            }
                        }
                    }
                }
            } else {
                for (idx, x) in points.iter().enumerate() {
                    if let Ok((sir_val, _)) =
                        evaluate_function(&module, target_fn.id, x, budget.fuel_per_eval)
                    {
                        let vcl_args: Vec<VclValue> = x
                            .iter()
                            .zip(&target_fn.params)
                            .map(|(v, p)| sir_to_vcl_val_in_module(&module, v, &p.ty))
                            .collect();
                        let goal = make_closed_value_goal(
                            format!("{}::point_{idx}", target_fn.name),
                            target_fn,
                            &vcl_args,
                            sir_to_vcl_val_in_module(&module, &sir_val, &target_fn.ret_ty),
                        );
                        match check_eval_eq(&admitted, &goal, budget.fuel_per_eval) {
                            Ok(cert) => {
                                if let Err(bind_err) = verify_certificate_binding(
                                    &cert,
                                    &goal.goal_id,
                                    &admitted,
                                    lowered.target_def,
                                ) {
                                    return render_divergence(format, &bind_err);
                                }
                                if kernel_certs.is_empty() && idx == 0 {
                                    kernel_certs.push(cert);
                                }
                            }
                            Err(KernelError::BudgetExhausted { .. }) => {
                                return budget_exhausted(&kernel_certs, &dec_verifications);
                            }
                            Err(e) => {
                                return render_divergence(
                                    format,
                                    &format!("dual-eval divergence at point #{idx} ({x:?}): {e}"),
                                );
                            }
                        }
                    }
                }
            }
        }

        let code = report.finding.exit_code();
        return render_check_output(
            format,
            &sm,
            &report,
            code,
            &kernel_certs,
            &dec_verifications,
            &rendered_vcl,
        );
    }

    let report = check_candidate_with_corpus(
        &module,
        target_fn,
        input_domain.as_ref(),
        loaded.sampling.as_ref(),
        &[],
        &corpus_cases,
        budget,
    );
    let code = report.finding.exit_code();
    render_check_output(
        format,
        &sm,
        &report,
        code,
        &kernel_certs,
        &dec_verifications,
        &rendered_vcl,
    )
}

#[allow(clippy::too_many_arguments)]
fn exec_falsify(
    format: OutputFormat,
    files: &[PathBuf],
    decisions_path: Option<&Path>,
    corpus_path: Option<&Path>,
    target: &str,
    inline_input: Option<&str>,
    domain_file: Option<&Path>,
    budget: SearchBudget,
    shrink_budget: ShrinkBudget,
    local_obligations: bool,
    obligation_selector: Option<&str>,
) -> CliOutcome {
    let mut all_paths: Vec<PathBuf> = files.to_vec();
    if let Some(dp) = decisions_path {
        all_paths.push(dp.to_path_buf());
    }
    let sources = match load_source_files(&all_paths) {
        Ok(s) => s,
        Err(d) => return render_diagnostics(format, None, &[d]),
    };
    let (sm, sir_res) = compile(&sources);
    let module = match sir_res {
        Ok(m) => m,
        Err(diags) => return render_diagnostics(format, Some(&sm), &diags),
    };

    let Some(target_fn) = resolve_target_function(&module, target) else {
        let diag = Diagnostic::new(
            DiagCode::E0202UnknownSymbol,
            format!("unknown candidate function '{target}'"),
            None,
        );
        return render_diagnostics(format, Some(&sm), &[diag]);
    };

    let loaded = if let Some(df) = domain_file {
        let raw = match fs::read_to_string(df) {
            Ok(s) => s,
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read domain file '{}': {e}", df.display()),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        match load_toml_domains(&module, &raw, &target_fn.params, None) {
            Ok(l) => l,
            Err(d) => return render_diagnostics(format, Some(&sm), &[d]),
        }
    } else {
        domain::LoadedDomains {
            input: None,
            output: None,
            sampling: None,
        }
    };

    let input_domain = if let Some(raw_in) = inline_input {
        match parse_inline_input_domain(raw_in, &target_fn.params) {
            Ok(d) => Some(d),
            Err(diag) => return render_diagnostics(format, Some(&sm), &[diag]),
        }
    } else {
        loaded.input
    };

    let existing_corpus: Vec<CorpusCase> = if let Some(cp) = corpus_path
        && cp.exists()
    {
        match load_corpus(cp, &module) {
            Ok(cs) => cs,
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to load corpus '{}': {e}", cp.display()),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        }
    } else {
        Vec::new()
    };

    if local_obligations || obligation_selector.is_some() {
        let diag_report = match diagnose_obligations(
            &module,
            &sm,
            target_fn,
            obligation_selector,
            input_domain.as_ref(),
            loaded.sampling.as_ref(),
            budget,
        ) {
            Ok(r) => r,
            Err(msg) => {
                let d = Diagnostic::new(DiagCode::E0301KernelAdmission, msg, Some(target_fn.span));
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        let exit_code = if diag_report.results.iter().any(|r| {
            matches!(
                r.status,
                LocalDiagStatus::Falsified | LocalDiagStatus::ReachabilityUnknown
            )
        }) {
            1
        } else if !diag_report.results.is_empty()
            && diag_report
                .results
                .iter()
                .all(|r| r.status == LocalDiagStatus::BoundedVerified)
        {
            0
        } else {
            3
        };
        return render_local_diag_output(format, &diag_report, exit_code);
    }

    let report = falsify_candidate(
        &module,
        target_fn,
        input_domain.as_ref(),
        loaded.sampling.as_ref(),
        &existing_corpus,
        budget,
        shrink_budget,
    );

    let mut corpus_saved: Option<String> = None;
    if let (Some(cp), Some(shrink)) = (corpus_path, &report.shrink) {
        let mut updated = existing_corpus;
        let new_case = CorpusCase::from_shrink_report(
            target_fn.name.clone(),
            report.contract.clone(),
            report.contract_digest.clone(),
            shrink,
        );
        if !updated.iter().any(|c| {
            c.target == new_case.target
                && c.failure_kind == new_case.failure_kind
                && c.condition == new_case.condition
                && c.input == new_case.input
        }) {
            updated.push(new_case);
        }
        if let Err(e) = save_corpus(cp, &updated) {
            let d = Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!("failed to save corpus '{}': {e}", cp.display()),
                None,
            );
            return render_diagnostics(format, Some(&sm), &[d]);
        }
        corpus_saved = Some(cp.display().to_string());
    }

    let exit_code = report.exit_code();
    render_falsify_output(format, &report, corpus_saved.as_deref(), exit_code)
}

fn render_local_diag_output(
    format: OutputFormat,
    report: &LocalDiagnosticsReport,
    exit_code: i32,
) -> CliOutcome {
    match format {
        OutputFormat::Json => {
            let mut val = serde_json::to_value(report).unwrap();
            if let Some(obj) = val.as_object_mut() {
                obj.insert("command".to_string(), serde_json::json!("falsify"));
                obj.insert("mode".to_string(), serde_json::json!("local_obligations"));
                obj.insert("exit_code".to_string(), serde_json::json!(exit_code));
            }
            CliOutcome {
                exit_code,
                stdout: serde_json::to_string_pretty(&val).unwrap() + "\n",
                stderr: String::new(),
            }
        }
        OutputFormat::Text => {
            let mut out = String::new();
            use std::fmt::Write;
            let _ = writeln!(
                &mut out,
                "falsify local obligations {} ({} obligation(s), env_digest={})",
                report.target,
                report.checked_obligations,
                &report.env_digest[..report.env_digest.len().min(12)]
            );
            for r in &report.results {
                let _ = writeln!(
                    &mut out,
                    "  [{}] {:?} (tested={}, known_sat={})",
                    r.obligation_id, r.status, r.assignments_tested, r.known_satisfied_count
                );
                let _ = writeln!(&mut out, "    goal: {}", r.goal_expr);
                if !r.known_facts.is_empty() {
                    let _ = writeln!(&mut out, "    known: {}", r.known_facts.join(" && "));
                }
                if let Some(lw) = &r.local_witness {
                    let pairs: Vec<String> = lw
                        .assignment
                        .iter()
                        .map(|(k, v)| format!("{k}={v}"))
                        .collect();
                    let _ = writeln!(&mut out, "    local witness: ({})", pairs.join(", "));
                }
                if let Some(rep) = &r.entry_replay {
                    let _ = writeln!(
                        &mut out,
                        "    entry replay: reproduced={}, finding={}",
                        rep.reproduced, rep.finding
                    );
                }
                let _ = writeln!(&mut out, "    hint: {}", r.diagnostic_hint);
            }
            CliOutcome {
                exit_code,
                stdout: out,
                stderr: String::new(),
            }
        }
    }
}

fn render_falsify_output(
    format: OutputFormat,
    report: &FalsifyReport,
    corpus_saved: Option<&str>,
    exit_code: i32,
) -> CliOutcome {
    match format {
        OutputFormat::Json => {
            let mut val = serde_json::to_value(report).unwrap();
            if let Some(obj) = val.as_object_mut() {
                if let Some(cp) = corpus_saved {
                    obj.insert("corpus_saved".to_string(), serde_json::json!(cp));
                }
                obj.insert("exit_code".to_string(), serde_json::json!(exit_code));
            }
            CliOutcome {
                exit_code,
                stdout: serde_json::to_string_pretty(&val).unwrap() + "\n",
                stderr: String::new(),
            }
        }
        OutputFormat::Text => {
            let mut out = String::new();
            use std::fmt::Write;
            let _ = writeln!(
                &mut out,
                "falsify {} => {:?}",
                report.target, report.finding
            );
            if let Some(sh) = &report.shrink {
                let orig = sh
                    .original_input
                    .iter()
                    .map(|(k, v)| format!("{k}={v}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let shrunk = sh
                    .shrunk_input
                    .iter()
                    .map(|(k, v)| format!("{k}={v}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(&mut out, "  failure kind: {}", sh.final_failure.kind);
                let _ = writeln!(
                    &mut out,
                    "  failed condition: {}",
                    sh.final_failure.condition
                );
                let _ = writeln!(&mut out, "  original input: ({orig})");
                let _ = writeln!(&mut out, "  shrunk input: ({shrunk})");
                let _ = writeln!(
                    &mut out,
                    "  shrink: steps={}, candidates_tested={}, order={}, minimality={:?}",
                    sh.shrink_steps, sh.candidates_tested, sh.shrink_order, sh.minimality
                );
            }
            if let Some(cp) = corpus_saved {
                let _ = writeln!(&mut out, "  corpus saved: {cp}");
            }
            CliOutcome {
                exit_code,
                stdout: out,
                stderr: String::new(),
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn exec_diff_contracts(
    format: OutputFormat,
    old_file: &Path,
    new_file: &Path,
    shared_files: &[PathBuf],
    old_target: &str,
    new_target: &str,
    inline_input: Option<&str>,
    inline_output: Option<&str>,
    domain_file: Option<&Path>,
    decisions_path: Option<&Path>,
    budget: SearchBudget,
) -> CliOutcome {
    let mut old_paths: Vec<PathBuf> = shared_files.to_vec();
    if !old_paths.iter().any(|p| p == old_file) {
        old_paths.push(old_file.to_path_buf());
    }
    let mut new_paths: Vec<PathBuf> = shared_files.to_vec();
    if !new_paths.iter().any(|p| p == new_file) {
        new_paths.push(new_file.to_path_buf());
    }
    if let Some(dp) = decisions_path {
        old_paths.push(dp.to_path_buf());
    }

    let old_sources = match load_source_files(&old_paths) {
        Ok(s) => s,
        Err(d) => return render_diagnostics(format, None, &[d]),
    };
    let new_sources = match load_source_files(&new_paths) {
        Ok(s) => s,
        Err(d) => return render_diagnostics(format, None, &[d]),
    };

    let (old_sm, old_res) = compile(&old_sources);
    let old_mod = match old_res {
        Ok(m) => m,
        Err(diags) => return render_diagnostics(format, Some(&old_sm), &diags),
    };
    let (new_sm, new_res) = compile(&new_sources);
    let new_mod = match new_res {
        Ok(m) => m,
        Err(diags) => return render_diagnostics(format, Some(&new_sm), &diags),
    };

    let Some(old_c) = old_mod.find_contract(old_target) else {
        let d = Diagnostic::new(
            DiagCode::E0202UnknownSymbol,
            format!(
                "unknown contract '{old_target}' in '{}'",
                old_file.display()
            ),
            None,
        );
        return render_diagnostics(format, Some(&old_sm), &[d]);
    };
    let Some(new_c) = new_mod.find_contract(new_target) else {
        let d = Diagnostic::new(
            DiagCode::E0202UnknownSymbol,
            format!(
                "unknown contract '{new_target}' in '{}'",
                new_file.display()
            ),
            None,
        );
        return render_diagnostics(format, Some(&new_sm), &[d]);
    };

    let params_ok = old_c.params.len() == new_c.params.len()
        && old_c
            .params
            .iter()
            .zip(&new_c.params)
            .all(|(pa, pb)| types_structurally_compatible(&old_mod, &pa.ty, &new_mod, &pb.ty));
    let ret_ok = types_structurally_compatible(&old_mod, &old_c.ret_ty, &new_mod, &new_c.ret_ty);
    if !params_ok || !ret_ok {
        let d = Diagnostic::new(
            DiagCode::E0206SignatureMismatch,
            format!(
                "cannot diff contracts '{old_target}' and '{new_target}' with incompatible signatures"
            ),
            Some(new_c.span),
        );
        return render_diagnostics(format, Some(&new_sm), &[d]);
    }

    let loaded = if let Some(df) = domain_file {
        let raw = match fs::read_to_string(df) {
            Ok(s) => s,
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read domain file '{}': {e}", df.display()),
                    None,
                );
                return render_diagnostics(format, Some(&old_sm), &[d]);
            }
        };
        match load_toml_domains(&old_mod, &raw, &old_c.params, Some(&old_c.ret_ty)) {
            Ok(l) => l,
            Err(d) => return render_diagnostics(format, Some(&old_sm), &[d]),
        }
    } else {
        domain::LoadedDomains {
            input: None,
            output: None,
            sampling: None,
        }
    };

    let input_domain = if let Some(raw_in) = inline_input {
        match parse_inline_input_domain(raw_in, &old_c.params) {
            Ok(d) => d,
            Err(diag) => return render_diagnostics(format, Some(&old_sm), &[diag]),
        }
    } else if let Some(d) = loaded.input {
        d
    } else {
        let d = Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            format!("missing `--input` or `--domain` to diff contract '{old_target}'"),
            Some(old_c.span),
        );
        return render_diagnostics(format, Some(&old_sm), &[d]);
    };

    let output_domain = if let Some(raw_out) = inline_output {
        match parse_scalar_domain(raw_out, &old_c.ret_ty) {
            Ok(d) => OutputDomainSpec::Scalar(d),
            Err(diag) => return render_diagnostics(format, Some(&old_sm), &[diag]),
        }
    } else if let Some(d) = loaded.output {
        d
    } else if old_c.ret_ty == ValType::Bool {
        OutputDomainSpec::Scalar(ScalarDomain::bool_full())
    } else {
        let d = Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            format!("missing `--output` or `--domain` to bound return type of '{old_target}'"),
            Some(old_c.span),
        );
        return render_diagnostics(format, Some(&old_sm), &[d]);
    };

    let report = diff_contracts(
        &old_mod,
        old_c,
        &new_mod,
        new_c,
        &input_domain,
        &output_domain,
        budget,
    );
    let exit_code = report.finding.exit_code();
    render_contract_diff_output(format, &report, exit_code)
}

fn render_contract_diff_output(
    format: OutputFormat,
    report: &ContractDiffReport,
    exit_code: i32,
) -> CliOutcome {
    match format {
        OutputFormat::Json => {
            let mut val = serde_json::to_value(report).unwrap();
            if let Some(obj) = val.as_object_mut() {
                obj.insert("exit_code".to_string(), serde_json::json!(exit_code));
            }
            CliOutcome {
                exit_code,
                stdout: serde_json::to_string_pretty(&val).unwrap() + "\n",
                stderr: String::new(),
            }
        }
        OutputFormat::Text => {
            let mut out = String::new();
            use std::fmt::Write;
            let _ = writeln!(
                &mut out,
                "diff --contracts {} vs {} => {:?} (inputs={}, common_valid={}, pairs={})",
                report.old_target,
                report.new_target,
                report.finding,
                report.inputs_checked,
                report.common_valid_inputs,
                report.pairs_checked
            );
            if !report.precondition_strengthened.is_empty() {
                let _ = writeln!(
                    &mut out,
                    "  precondition strengthened (breaks old callers): {} witness(es)",
                    report.precondition_strengthened.len()
                );
            }
            if !report.precondition_weakened.is_empty() {
                let _ = writeln!(
                    &mut out,
                    "  precondition weakened: {} witness(es)",
                    report.precondition_weakened.len()
                );
            }
            if !report.removed_behaviors.is_empty() {
                let _ = writeln!(
                    &mut out,
                    "  removed behaviors (S_old \\ S_new): {} witness(es)",
                    report.removed_behaviors.len()
                );
            }
            if !report.added_behaviors.is_empty() {
                let _ = writeln!(
                    &mut out,
                    "  added behaviors (S_new \\ S_old): {} witness(es)",
                    report.added_behaviors.len()
                );
            }
            CliOutcome {
                exit_code,
                stdout: out,
                stderr: String::new(),
            }
        }
    }
}

#[derive(Debug, Clone, Serialize)]
pub struct DecisionDualVerification {
    pub decision: String,
    pub goal_id: String,
    pub sir_result: String,
    pub vcl_result: String,
    pub dec_expect: String,
    pub evidence_scope: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub raw_return: Option<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub inout_after: Option<BTreeMap<String, SirValue>>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub adapter_ok: Option<bool>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub projected_output: Option<String>,
}

/// Outer certificate-to-request binding verifier (`s0-k0-implementation-plan.md` §§2, 5).
/// Any stale, reused, or target-mismatched certificate fails consistency (exit code 4).
pub fn verify_certificate_binding(
    cert: &VclCertificate,
    expected_goal_id: &str,
    admitted: &AdmittedEnv,
    expected_target_def: DefId,
) -> Result<(), String> {
    if cert.vcl_version != vouch_kernel::VCL_VERSION {
        return Err(format!(
            "certificate VCL version '{}' does not match active kernel '{}'",
            cert.vcl_version,
            vouch_kernel::VCL_VERSION
        ));
    }
    if cert.goal_id != expected_goal_id {
        return Err(format!(
            "certificate goal_id '{}' does not match requested goal '{}'",
            cert.goal_id, expected_goal_id
        ));
    }
    if cert.target_def != expected_target_def {
        return Err(format!(
            "certificate target_def {:?} does not match requested target {:?}",
            cert.target_def, expected_target_def
        ));
    }
    let Some(adef) = admitted.get(expected_target_def) else {
        return Err(format!(
            "target {:?} missing from admitted VCL environment",
            expected_target_def
        ));
    };
    if cert.target_digest != adef.digest {
        return Err(format!(
            "certificate target_digest '{}' does not match admitted target '{}' digest '{}'",
            cert.target_digest, adef.def.name, adef.digest
        ));
    }
    let env_digest = admitted.env_digest();
    if cert.env_digest != env_digest {
        return Err(format!(
            "certificate env_digest '{}' does not match admitted environment digest '{}'",
            cert.env_digest, env_digest
        ));
    }
    Ok(())
}

pub fn sir_to_vcl_val(v: &SirValue, ty: &ValType) -> VclValue {
    sir_to_vcl_val_opt(None, v, ty)
}

pub fn sir_to_vcl_val_in_module(module: &SirModule, v: &SirValue, ty: &ValType) -> VclValue {
    sir_to_vcl_val_opt(Some(module), v, ty)
}

fn sir_to_vcl_val_opt(module: Option<&SirModule>, v: &SirValue, ty: &ValType) -> VclValue {
    match (v, ty) {
        (SirValue::Bool(b), ValType::Bool) => VclValue::Bool(*b),
        (SirValue::Int(n), ValType::Int) => VclValue::Int(n.clone()),
        (SirValue::I64(n), ValType::I64) => VclValue::I64(*n),
        (SirValue::U64(u), ValType::U64) => VclValue::U64(*u),
        (SirValue::U32(u), ValType::U32) => VclValue::U32(*u),
        (SirValue::U8(u), ValType::U8) => VclValue::U8(*u),
        (SirValue::Bytes(bs), ValType::Bytes) => VclValue::Bytes(bs.clone()),
        (SirValue::Tuple(vs), ValType::Tuple(ts)) => {
            if ts.is_empty() {
                VclValue::Unit
            } else {
                VclValue::Tuple(
                    vs.iter()
                        .zip(ts)
                        .map(|(iv, it)| sir_to_vcl_val_opt(module, iv, it))
                        .collect(),
                )
            }
        }
        (SirValue::Option(opt), ValType::Option(inner_ty)) => VclValue::Option {
            elem_ty: lower_val_type(inner_ty),
            value: opt
                .as_ref()
                .map(|iv| Box::new(sir_to_vcl_val_opt(module, iv, inner_ty))),
        },
        (SirValue::List(items), ValType::List(elem_ty)) => VclValue::List {
            elem_ty: lower_val_type(elem_ty),
            items: items
                .iter()
                .map(|iv| sir_to_vcl_val_opt(module, iv, elem_ty))
                .collect(),
        },
        (SirValue::Map(entries), ValType::Map(kty, vty)) => {
            let mut ventries = BTreeMap::new();
            for (k, val) in entries {
                ventries.insert(
                    sir_to_vcl_val_opt(module, k, kty),
                    sir_to_vcl_val_opt(module, val, vty),
                );
            }
            VclValue::Map {
                key_ty: lower_val_type(kty),
                val_ty: lower_val_type(vty),
                entries: ventries,
            }
        }
        (SirValue::Struct { id, fields, .. }, ValType::Struct(sid, _)) => {
            let sdecl_opt = module.and_then(|m| m.struct_decl(*sid).or_else(|| m.struct_decl(*id)));
            VclValue::Struct {
                id: StructId(id.0),
                fields: fields
                    .iter()
                    .enumerate()
                    .map(|(idx, (fname, fv))| {
                        let fty_opt = sdecl_opt.and_then(|sdecl| {
                            sdecl
                                .fields
                                .get(idx)
                                .filter(|(n, _)| n == fname)
                                .map(|(_, t)| t)
                                .or_else(|| {
                                    sdecl
                                        .fields
                                        .iter()
                                        .find(|(n, _)| n == fname)
                                        .map(|(_, t)| t)
                                })
                        });
                        match fty_opt {
                            Some(fty) => sir_to_vcl_val_opt(module, fv, fty),
                            None => sir_val_untyped_to_vcl(fv),
                        }
                    })
                    .collect(),
            }
        }
        (
            SirValue::Enum {
                id,
                variant_idx,
                payload,
                ..
            },
            ValType::Enum(eid, _),
        ) => {
            let edecl_opt = module.and_then(|m| m.enum_decl(*eid).or_else(|| m.enum_decl(*id)));
            let pty_opt = edecl_opt
                .and_then(|e| e.variants.get(*variant_idx))
                .and_then(|(_, pty)| pty.as_ref());
            VclValue::Enum {
                id: EnumId(id.0),
                variant_idx: *variant_idx,
                payload: payload.as_ref().map(|pv| {
                    Box::new(match pty_opt {
                        Some(pty) => sir_to_vcl_val_opt(module, pv, pty),
                        None => sir_val_untyped_to_vcl(pv),
                    })
                }),
            }
        }
        (SirValue::Checked { pred_id, value, .. }, ValType::Checked { inner, .. }) => {
            VclValue::Checked {
                inner_ty: lower_val_type(inner),
                pred: DefId(pred_id.0),
                value: Box::new(sir_to_vcl_val_opt(module, value, inner)),
            }
        }
        _ => sir_val_untyped_to_vcl(v),
    }
}

fn sir_val_untyped_to_vcl(v: &SirValue) -> VclValue {
    match v {
        SirValue::Bool(b) => VclValue::Bool(*b),
        SirValue::Int(n) => VclValue::Int(n.clone()),
        SirValue::I64(n) => VclValue::I64(*n),
        SirValue::U64(u) => VclValue::U64(*u),
        SirValue::U32(u) => VclValue::U32(*u),
        SirValue::U8(u) => VclValue::U8(*u),
        SirValue::Bytes(bs) => VclValue::Bytes(bs.clone()),
        SirValue::Tuple(vs) => {
            if vs.is_empty() {
                VclValue::Unit
            } else {
                VclValue::Tuple(vs.iter().map(sir_val_untyped_to_vcl).collect())
            }
        }
        SirValue::Option(Some(iv)) => {
            let viv = sir_val_untyped_to_vcl(iv);
            VclValue::Option {
                elem_ty: viv.ty(),
                value: Some(Box::new(viv)),
            }
        }
        SirValue::Option(None) => VclValue::Option {
            elem_ty: vouch_kernel::VclType::Int,
            value: None,
        },
        SirValue::List(items) => {
            let vitems: Vec<VclValue> = items.iter().map(sir_val_untyped_to_vcl).collect();
            let elem_ty = vitems
                .first()
                .map(VclValue::ty)
                .unwrap_or(vouch_kernel::VclType::Int);
            VclValue::List {
                elem_ty,
                items: vitems,
            }
        }
        SirValue::Map(entries) => {
            let mut ventries = BTreeMap::new();
            let mut kty = vouch_kernel::VclType::U64;
            let mut vty = vouch_kernel::VclType::Int;
            for (k, val) in entries {
                let vk = sir_val_untyped_to_vcl(k);
                let vv = sir_val_untyped_to_vcl(val);
                kty = vk.ty();
                vty = vv.ty();
                ventries.insert(vk, vv);
            }
            VclValue::Map {
                key_ty: kty,
                val_ty: vty,
                entries: ventries,
            }
        }
        SirValue::Struct { id, fields, .. } => VclValue::Struct {
            id: StructId(id.0),
            fields: fields
                .iter()
                .map(|(_, fv)| sir_val_untyped_to_vcl(fv))
                .collect(),
        },
        SirValue::Enum {
            id,
            variant_idx,
            payload,
            ..
        } => VclValue::Enum {
            id: EnumId(id.0),
            variant_idx: *variant_idx,
            payload: payload
                .as_ref()
                .map(|p| Box::new(sir_val_untyped_to_vcl(p))),
        },
        SirValue::Checked { pred_id, value, .. } => {
            let inner_v = sir_val_untyped_to_vcl(value);
            VclValue::Checked {
                inner_ty: inner_v.ty(),
                pred: DefId(pred_id.0),
                value: Box::new(inner_v),
            }
        }
    }
}

fn render_divergence(format: OutputFormat, reason: &str) -> CliOutcome {
    match format {
        OutputFormat::Text => CliOutcome {
            exit_code: 4,
            stdout: String::new(),
            stderr: format!("error[CONSISTENCY]: {reason}\n"),
        },
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "finding": "DualEvalDivergence",
                "reason": reason,
                "exit_code": 4,
            });
            CliOutcome {
                exit_code: 4,
                stdout: serde_json::to_string_pretty(&payload).unwrap() + "\n",
                stderr: String::new(),
            }
        }
    }
}

fn render_unknown(format: OutputFormat, command: &str, target: &str, reason: &str) -> CliOutcome {
    match format {
        OutputFormat::Text => CliOutcome {
            exit_code: 3,
            stdout: format!("{command} {target} => Unknown: {reason}\n"),
            stderr: String::new(),
        },
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "command": command,
                "target": target,
                "status": "Unknown",
                "finding": "Unknown",
                "reason": reason,
                "certificates": [],
                "exit_code": 3,
            });
            CliOutcome {
                exit_code: 3,
                stdout: serde_json::to_string_pretty(&payload).unwrap() + "\n",
                stderr: String::new(),
            }
        }
    }
}

fn render_check_output(
    format: OutputFormat,
    sm: &SourceMap,
    report: &CheckReport,
    exit_code: i32,
    certs: &[VclCertificate],
    dec_verifications: &[DecisionDualVerification],
    rendered_vcl: &[String],
) -> CliOutcome {
    let fail_loc = report.failure.as_ref().and_then(|f| sm.locate(f.span));

    match format {
        OutputFormat::Json => {
            let mut val = serde_json::to_value(report).unwrap();
            if let Some(obj) = val.as_object_mut() {
                obj.insert(
                    "failure_location".to_string(),
                    serde_json::to_value(&fail_loc).unwrap(),
                );
                obj.insert(
                    "kernel_certificates".to_string(),
                    serde_json::to_value(certs).unwrap(),
                );
                if !dec_verifications.is_empty() {
                    obj.insert(
                        "decision_verifications".to_string(),
                        serde_json::to_value(dec_verifications).unwrap(),
                    );
                }
                if !rendered_vcl.is_empty() {
                    obj.insert(
                        "vcl_definitions".to_string(),
                        serde_json::to_value(rendered_vcl).unwrap(),
                    );
                }
                obj.insert("exit_code".to_string(), serde_json::json!(exit_code));
            }
            CliOutcome {
                exit_code,
                stdout: serde_json::to_string_pretty(&val).unwrap() + "\n",
                stderr: String::new(),
            }
        }
        OutputFormat::Text => {
            let mut out = String::new();
            use std::fmt::Write;
            let _ = writeln!(&mut out, "check {} => {:?}", report.target, report.finding);
            if let (Some(c), Some(d)) = (&report.contract, &report.contract_digest) {
                let _ = writeln!(&mut out, "  contract: {} (digest: {})", c, &d[..12]);
            }
            if let Some(dom) = &report.input_domain {
                let _ = writeln!(&mut out, "  input domain: {dom}");
            }
            let _ = writeln!(
                &mut out,
                "  counts: inputs_tried={}, valid_calls={}, candidate_invocations={}, decisions_checked={}",
                report.inputs_tried,
                report.valid_calls,
                report.candidate_invocations,
                report.decisions_checked
            );
            if !report.cross_laws_checked.is_empty() {
                let _ = writeln!(
                    &mut out,
                    "  cross-input laws sampled: {}",
                    report.cross_laws_checked.join(", ")
                );
            }
            if let Some(fail) = &report.failure {
                let inp_str = fail
                    .input
                    .iter()
                    .map(|(k, v)| format!("{k}={v}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(&mut out, "  failure kind: {}", fail.kind);
                let _ = writeln!(&mut out, "  input: ({inp_str})");
                if let Some(raw_r) = &fail.raw_return {
                    let _ = writeln!(&mut out, "  raw return: {raw_r}");
                }
                if let Some(inouts) = &fail.inout_after
                    && !inouts.is_empty()
                {
                    let io_str = inouts
                        .iter()
                        .map(|(k, v)| format!("{k}={v}"))
                        .collect::<Vec<_>>()
                        .join(", ");
                    let _ = writeln!(&mut out, "  inout after: ({io_str})");
                }
                if let Some(ok) = fail.adapter_ok {
                    let _ = writeln!(&mut out, "  adapter_ok: {ok}");
                }
                if let Some(proj) = &fail.projected_output {
                    let _ = writeln!(&mut out, "  projected output: {proj}");
                }
                if let Some(act) = &fail.actual_output {
                    let _ = writeln!(&mut out, "  actual output: {act}");
                }
                if let Some(exp) = &fail.expected_output {
                    let _ = writeln!(&mut out, "  expected output: {exp}");
                }
                let _ = writeln!(&mut out, "  failed condition: {}", fail.condition);
                if let Some(l) = &fail_loc {
                    let _ = writeln!(&mut out, "  location: {}:{}:{}", l.file, l.line, l.column);
                }
            } else if report.finding == CheckFinding::BoundedPassed {
                let _ = writeln!(
                    &mut out,
                    "  scope: tested on explicit finite inputs only (not universal Proved)"
                );
            }
            if !dec_verifications.is_empty() {
                for dv in dec_verifications {
                    let _ = writeln!(
                        &mut out,
                        "  decision {} [goal={}]:",
                        dv.decision, dv.goal_id
                    );
                    if let Some(raw_r) = &dv.raw_return {
                        let _ = writeln!(&mut out, "    raw return: {raw_r}");
                    }
                    if let Some(inouts) = &dv.inout_after
                        && !inouts.is_empty()
                    {
                        let io_str = inouts
                            .iter()
                            .map(|(k, v)| format!("{k}={v}"))
                            .collect::<Vec<_>>()
                            .join(", ");
                        let _ = writeln!(&mut out, "    inout after: ({io_str})");
                    }
                    if let Some(ok) = dv.adapter_ok {
                        let _ = writeln!(&mut out, "    adapter_ok: {ok}");
                    }
                    let _ = writeln!(&mut out, "    SIR result: {}", dv.sir_result);
                    let _ = writeln!(&mut out, "    VCL result: {}", dv.vcl_result);
                    let _ = writeln!(&mut out, "    DEC expect: {}", dv.dec_expect);
                    let _ = writeln!(&mut out, "    evidence scope: {}", dv.evidence_scope);
                }
            } else {
                for cert in certs {
                    let _ = writeln!(
                        &mut out,
                        "  vcl certificate: {} = {} [Proved for this closed call only, vcl={}]",
                        cert.goal_id, cert.canonical_value, cert.vcl_version
                    );
                }
            }
            for vdef in rendered_vcl {
                let _ = writeln!(&mut out, "  vcl: {vdef}");
            }
            CliOutcome {
                exit_code,
                stdout: out,
                stderr: String::new(),
            }
        }
    }
}

fn types_structurally_compatible(
    old_mod: &SirModule,
    old_ty: &ValType,
    new_mod: &SirModule,
    new_ty: &ValType,
) -> bool {
    match (old_ty, new_ty) {
        (ValType::Bool, ValType::Bool)
        | (ValType::Int, ValType::Int)
        | (ValType::I64, ValType::I64)
        | (ValType::U64, ValType::U64)
        | (ValType::U32, ValType::U32)
        | (ValType::U8, ValType::U8)
        | (ValType::Bytes, ValType::Bytes) => true,
        (ValType::Tuple(a), ValType::Tuple(b)) => {
            a.len() == b.len()
                && a.iter()
                    .zip(b)
                    .all(|(x, y)| types_structurally_compatible(old_mod, x, new_mod, y))
        }
        (ValType::Option(a), ValType::Option(b)) | (ValType::List(a), ValType::List(b)) => {
            types_structurally_compatible(old_mod, a, new_mod, b)
        }
        (ValType::Map(ka, va), ValType::Map(kb, vb)) => {
            types_structurally_compatible(old_mod, ka, new_mod, kb)
                && types_structurally_compatible(old_mod, va, new_mod, vb)
        }
        (ValType::Struct(sa, na), ValType::Struct(sb, nb)) => {
            na == nb
                && match (old_mod.struct_decl(*sa), new_mod.struct_decl(*sb)) {
                    (Some(da), Some(db)) => {
                        da.fields.len() == db.fields.len()
                            && da
                                .fields
                                .iter()
                                .zip(&db.fields)
                                .all(|((fa, ta), (fb, tb))| {
                                    fa == fb
                                        && types_structurally_compatible(old_mod, ta, new_mod, tb)
                                })
                    }
                    _ => false,
                }
        }
        (ValType::Enum(ea, na), ValType::Enum(eb, nb)) => {
            na == nb
                && match (old_mod.enum_decl(*ea), new_mod.enum_decl(*eb)) {
                    (Some(da), Some(db)) => {
                        da.variants.len() == db.variants.len()
                            && da
                                .variants
                                .iter()
                                .zip(&db.variants)
                                .all(|((va, pa), (vb, pb))| {
                                    va == vb
                                        && match (pa, pb) {
                                            (Some(ta), Some(tb)) => types_structurally_compatible(
                                                old_mod, ta, new_mod, tb,
                                            ),
                                            (None, None) => true,
                                            _ => false,
                                        }
                                })
                    }
                    _ => false,
                }
        }
        (
            ValType::Checked {
                inner: ia,
                pred_id: pa,
                pred_name: na,
            },
            ValType::Checked {
                inner: ib,
                pred_id: pb,
                pred_name: nb,
            },
        ) => {
            na == nb
                && types_structurally_compatible(old_mod, ia, new_mod, ib)
                && match (old_mod.function(*pa), new_mod.function(*pb)) {
                    (Some(fa), Some(fb)) => fa.semantic_digest == fb.semantic_digest,
                    _ => false,
                }
        }
        _ => false,
    }
}

fn obligation_property_label(id: &ObligationId) -> String {
    match id.property_kind {
        PropertyKind::ContractLaw => format!("law {}", id.law_name),
        PropertyKind::ContractEnsures => format!("ensures {}", id.law_name),
        PropertyKind::AdapterOk => {
            if id.law_name.is_empty() {
                "adapter_ok".to_string()
            } else {
                format!("adapter_ok {}", id.law_name)
            }
        }
        PropertyKind::CheckerSoundness => format!("checker_soundness {}", id.law_name),
        PropertyKind::CheckedConstruct => format!("checked {}", id.law_name),
        PropertyKind::UserTheorem => format!("theorem {}", id.law_name),
    }
}

fn prevalidate_cert_before_replay(
    cert: &UniversalCertificate,
    env: &VclEnv,
    def_digests: &BTreeMap<DefId, String>,
    env_digest: &str,
    obligations: &[ProofObligation],
    expected_target_def: DefId,
    expected_proof_source: &str,
) -> Result<(), String> {
    if cert.vcl_version != vouch_kernel::VCL_VERSION {
        return Err(format!(
            "certificate VCL version mismatch: cert has '{}', expected '{}'; re-run `vouch prove` to issue a '{}' certificate",
            cert.vcl_version,
            vouch_kernel::VCL_VERSION,
            vouch_kernel::VCL_VERSION
        ));
    }
    if cert.scope != "UniversalProved" {
        return Err(format!(
            "certificate scope mismatch: cert has '{}', expected 'UniversalProved'",
            cert.scope
        ));
    }
    let allow_helper_checked_def = cert.property_kind == PropertyKind::CheckedConstruct
        && obligations.iter().any(|o| {
            o.target_def == cert.target_def && o.id.property_kind == PropertyKind::CheckedConstruct
        });
    if cert.target_def != expected_target_def && !allow_helper_checked_def {
        return Err(format!(
            "certificate target_def mismatch: cert has DefId({}), expected DefId({})",
            cert.target_def.0, expected_target_def.0
        ));
    }
    let bound_def_id = cert.target_def;
    let def = env
        .defs
        .iter()
        .find(|d| d.id == bound_def_id)
        .ok_or_else(|| {
            format!(
                "expected target DefId({}) not found in lowered VCL environment",
                bound_def_id.0
            )
        })?;
    let expected_def_digest = def_digests.get(&bound_def_id).ok_or_else(|| {
        format!(
            "expected target DefId({}) missing from computed VCL definition digests",
            bound_def_id.0
        )
    })?;
    if cert.target_name != def.name {
        return Err(format!(
            "certificate target_name mismatch: cert has '{}', current definition has '{}'",
            cert.target_name, def.name
        ));
    }
    if cert.target_version != def.version {
        return Err(format!(
            "certificate target_version mismatch for '{}': cert has {:?}, current definition has {:?}",
            def.name, cert.target_version, def.version
        ));
    }
    if cert.target_digest != *expected_def_digest {
        return Err(format!(
            "certificate target_digest mismatch for '{}': cert has '{}', current definition has '{expected_def_digest}'",
            def.name, cert.target_digest
        ));
    }
    if cert.env_digest != env_digest {
        return Err(format!(
            "certificate env_digest mismatch: cert has '{}', current environment has '{env_digest}'",
            cert.env_digest
        ));
    }
    match cert.property_kind {
        PropertyKind::ContractLaw
        | PropertyKind::ContractEnsures
        | PropertyKind::AdapterOk
        | PropertyKind::CheckerSoundness
        | PropertyKind::CheckedConstruct => {
            let ob_id = cert.obligation_id.as_ref().ok_or_else(|| {
                format!(
                    "{} certificate '{}' is missing required obligation_id",
                    cert.property_kind, cert.theorem_id
                )
            })?;
            if cert.obligation_digest.is_none() {
                return Err(format!(
                    "{} certificate '{}' is missing required obligation_digest",
                    cert.property_kind, cert.theorem_id
                ));
            }
            if ob_id.property_kind != cert.property_kind {
                return Err(format!(
                    "certificate '{}' has mismatched obligation_id kind {} (expected {})",
                    cert.theorem_id, ob_id.property_kind, cert.property_kind
                ));
            }
            if !obligations
                .iter()
                .any(|o| o.id == *ob_id && o.target_def == bound_def_id)
            {
                return Err(format!(
                    "stale certificate: {} obligation '{}' does not match any current obligation for '{}'",
                    cert.property_kind,
                    ob_id.display_id(),
                    def.name
                ));
            }
        }
        PropertyKind::UserTheorem => {
            if cert.obligation_id.is_some() || cert.obligation_digest.is_some() {
                return Err(format!(
                    "UserTheorem certificate '{}' unexpectedly carries obligation fields",
                    cert.theorem_id
                ));
            }
            if obligations.iter().any(|o| {
                o.target_def == expected_target_def
                    && (o.id.theorem_key() == cert.theorem_id
                        || o.id.display_id() == cert.theorem_id)
            }) {
                return Err(format!(
                    "stale certificate: '{}' is recorded as UserTheorem, but source now defines a source obligation with that identifier",
                    cert.theorem_id
                ));
            }
        }
    }
    let actual_src = cert.proof_source.as_deref().unwrap_or("vpf");
    if actual_src != expected_proof_source {
        return Err(format!(
            "certificate proof_source mismatch: cert has '{actual_src}', replay expects '{expected_proof_source}'"
        ));
    }
    Ok(())
}

fn fn_contains_checked_from_proved(func: &SirFunction) -> bool {
    if expr_contains_checked_from_proved(&func.body) {
        return true;
    }
    if let Some(via) = &func.via {
        for arm in &via.arms {
            if let Some(guard) = &arm.guard
                && expr_contains_checked_from_proved(guard)
            {
                return true;
            }
            if expr_contains_checked_from_proved(&arm.body) {
                return true;
            }
        }
    }
    false
}

fn stmt_contains_checked_from_proved(stmt: &TypedStmt) -> bool {
    match stmt {
        TypedStmt::Let { value, .. } | TypedStmt::Assign { value, .. } => {
            expr_contains_checked_from_proved(value)
        }
        TypedStmt::For { iter, body, .. } => {
            expr_contains_checked_from_proved(iter)
                || body.iter().any(stmt_contains_checked_from_proved)
        }
        TypedStmt::Expr { expr, .. } => expr_contains_checked_from_proved(expr),
    }
}

fn container_op_contains_checked_from_proved(op: &TypedContainerOp) -> bool {
    match op {
        TypedContainerOp::ListLen(e)
        | TypedContainerOp::ListIsEmpty(e)
        | TypedContainerOp::ListSumInt(e)
        | TypedContainerOp::BytesLen(e)
        | TypedContainerOp::BytesIsEmpty(e)
        | TypedContainerOp::BytesToList(e)
        | TypedContainerOp::BytesFromList(e)
        | TypedContainerOp::MapLen(e)
        | TypedContainerOp::MapKeys(e)
        | TypedContainerOp::MapValues(e) => expr_contains_checked_from_proved(e),
        TypedContainerOp::ListGet { list, index }
        | TypedContainerOp::BytesGet { bytes: list, index } => {
            expr_contains_checked_from_proved(list) || expr_contains_checked_from_proved(index)
        }
        TypedContainerOp::BytesSlice { bytes, start, end } => {
            expr_contains_checked_from_proved(bytes)
                || expr_contains_checked_from_proved(start)
                || expr_contains_checked_from_proved(end)
        }
        TypedContainerOp::ListContains { list, elem }
        | TypedContainerOp::ListPush { list, elem } => {
            expr_contains_checked_from_proved(list) || expr_contains_checked_from_proved(elem)
        }
        TypedContainerOp::ListMap { list, body, .. }
        | TypedContainerOp::ListFilter { list, body, .. } => {
            expr_contains_checked_from_proved(list) || expr_contains_checked_from_proved(body)
        }
        TypedContainerOp::ListFold {
            list, init, body, ..
        } => {
            expr_contains_checked_from_proved(list)
                || expr_contains_checked_from_proved(init)
                || expr_contains_checked_from_proved(body)
        }
        TypedContainerOp::MapContains { map, key }
        | TypedContainerOp::MapGet { map, key }
        | TypedContainerOp::MapRemove { map, key } => {
            expr_contains_checked_from_proved(map) || expr_contains_checked_from_proved(key)
        }
        TypedContainerOp::MapInsert { map, key, val } => {
            expr_contains_checked_from_proved(map)
                || expr_contains_checked_from_proved(key)
                || expr_contains_checked_from_proved(val)
        }
        TypedContainerOp::MapMapValues { map, body, .. } => {
            expr_contains_checked_from_proved(map) || expr_contains_checked_from_proved(body)
        }
    }
}

fn expr_contains_checked_from_proved(expr: &TypedExpr) -> bool {
    match &expr.kind {
        TypedExprKind::CheckedFromProved { .. } => true,
        TypedExprKind::IntLit(_)
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. }
        | TypedExprKind::OptionNone { .. } => false,
        TypedExprKind::TupleLit(items)
        | TypedExprKind::ListLit { items, .. }
        | TypedExprKind::StructLit { fields: items, .. } => {
            items.iter().any(expr_contains_checked_from_proved)
        }
        TypedExprKind::IntCast { expr: e, .. }
        | TypedExprKind::TupleProj { tuple: e, .. }
        | TypedExprKind::OptionSome { value: e, .. }
        | TypedExprKind::FieldProj { base: e, .. }
        | TypedExprKind::Unary { expr: e, .. }
        | TypedExprKind::Return { value: e }
        | TypedExprKind::CheckedCheck { expr: e, .. }
        | TypedExprKind::CheckedValue { expr: e, .. } => expr_contains_checked_from_proved(e),
        TypedExprKind::EnumLit { payload, .. } => payload
            .as_deref()
            .is_some_and(expr_contains_checked_from_proved),
        TypedExprKind::MapLit { entries, .. } => entries.iter().any(|(k, v)| {
            expr_contains_checked_from_proved(k) || expr_contains_checked_from_proved(v)
        }),
        TypedExprKind::Binary { lhs, rhs, .. } => {
            expr_contains_checked_from_proved(lhs) || expr_contains_checked_from_proved(rhs)
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_contains_checked_from_proved(cond)
                || expr_contains_checked_from_proved(then_branch)
                || else_branch
                    .as_deref()
                    .is_some_and(expr_contains_checked_from_proved)
        }
        TypedExprKind::Match { scrutinee, arms } => {
            expr_contains_checked_from_proved(scrutinee)
                || arms.iter().any(|arm| {
                    arm.guard
                        .as_ref()
                        .is_some_and(expr_contains_checked_from_proved)
                        || expr_contains_checked_from_proved(&arm.body)
                })
        }
        TypedExprKind::Call { args, .. } => args
            .iter()
            .any(|a| expr_contains_checked_from_proved(&a.expr)),
        TypedExprKind::ContainerOp(op) => container_op_contains_checked_from_proved(op),
        TypedExprKind::Quantifier { coll, body, .. } => {
            expr_contains_checked_from_proved(coll) || expr_contains_checked_from_proved(body)
        }
        TypedExprKind::Block { stmts, tail } => {
            stmts.iter().any(stmt_contains_checked_from_proved)
                || tail
                    .as_deref()
                    .is_some_and(expr_contains_checked_from_proved)
        }
    }
}

fn effective_observable_sig<'a>(
    module: &'a SirModule,
    func: &'a SirFunction,
) -> (&'a [vouch_sir::SirParam], &'a ValType) {
    if let Some(via) = &func.via
        && let Some(c) = module.contract(via.contract_id)
    {
        return (&c.params, &c.ret_ty);
    }
    (&func.params, &func.ret_ty)
}

#[allow(clippy::too_many_arguments)]
fn exec_diff(
    format: OutputFormat,
    old_file: &Path,
    new_file: &Path,
    shared_files: &[PathBuf],
    old_target: &str,
    new_target: &str,
    inline_input: Option<&str>,
    domain_file: Option<&Path>,
    decisions_path: Option<&Path>,
    budget: SearchBudget,
) -> CliOutcome {
    let mut old_paths: Vec<PathBuf> = shared_files.to_vec();
    if !old_paths.iter().any(|p| p == old_file) {
        old_paths.push(old_file.to_path_buf());
    }
    let mut new_paths: Vec<PathBuf> = shared_files.to_vec();
    if !new_paths.iter().any(|p| p == new_file) {
        new_paths.push(new_file.to_path_buf());
    }
    if let Some(dp) = decisions_path {
        old_paths.push(dp.to_path_buf());
    }

    let old_sources = match load_source_files(&old_paths) {
        Ok(s) => s,
        Err(d) => return render_diagnostics(format, None, &[d]),
    };
    let new_sources = match load_source_files(&new_paths) {
        Ok(s) => s,
        Err(d) => return render_diagnostics(format, None, &[d]),
    };

    let (old_sm, old_res) = compile(&old_sources);
    let old_mod = match old_res {
        Ok(m) => m,
        Err(diags) => return render_diagnostics(format, Some(&old_sm), &diags),
    };
    let (new_sm, new_res) = compile(&new_sources);
    let new_mod = match new_res {
        Ok(m) => m,
        Err(diags) => return render_diagnostics(format, Some(&new_sm), &diags),
    };

    let Some(old_fn) = resolve_target_function(&old_mod, old_target) else {
        let d = Diagnostic::new(
            DiagCode::E0202UnknownSymbol,
            format!("unknown target '{old_target}' in '{}'", old_file.display()),
            None,
        );
        return render_diagnostics(format, Some(&old_sm), &[d]);
    };
    let Some(new_fn) = resolve_target_function(&new_mod, new_target) else {
        let d = Diagnostic::new(
            DiagCode::E0202UnknownSymbol,
            format!("unknown target '{new_target}' in '{}'", new_file.display()),
            None,
        );
        return render_diagnostics(format, Some(&new_sm), &[d]);
    };

    let (old_eff_params, old_eff_ret) = effective_observable_sig(&old_mod, old_fn);
    let (new_eff_params, new_eff_ret) = effective_observable_sig(&new_mod, new_fn);
    let params_ok = old_eff_params.len() == new_eff_params.len()
        && old_eff_params
            .iter()
            .zip(new_eff_params)
            .all(|(pa, pb)| types_structurally_compatible(&old_mod, &pa.ty, &new_mod, &pb.ty));
    let ret_ok = types_structurally_compatible(&old_mod, old_eff_ret, &new_mod, new_eff_ret);
    if !params_ok || !ret_ok {
        let d = Diagnostic::new(
            DiagCode::E0206SignatureMismatch,
            format!("cannot diff '{old_target}' and '{new_target}' with incompatible signatures"),
            Some(new_fn.span),
        );
        return render_diagnostics(format, Some(&new_sm), &[d]);
    }

    let toml_in = if let Some(df) = domain_file {
        let raw = match fs::read_to_string(df) {
            Ok(s) => s,
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read domain file '{}': {e}", df.display()),
                    None,
                );
                return render_diagnostics(format, Some(&old_sm), &[d]);
            }
        };
        match load_toml_domains(&old_mod, &raw, old_eff_params, None) {
            Ok(l) => l.input,
            Err(d) => return render_diagnostics(format, Some(&old_sm), &[d]),
        }
    } else {
        None
    };

    let input_domain = if let Some(raw_in) = inline_input {
        match parse_inline_input_domain(raw_in, old_eff_params) {
            Ok(d) => Some(d),
            Err(diag) => return render_diagnostics(format, Some(&old_sm), &[diag]),
        }
    } else {
        toml_in
    };

    let report = diff_candidates(
        &old_mod,
        old_fn,
        &new_mod,
        new_fn,
        input_domain.as_ref(),
        &old_mod.decisions,
        budget,
    );
    let exit_code = report.finding.exit_code();

    match format {
        OutputFormat::Json => {
            let mut val = serde_json::to_value(&report).unwrap();
            if let Some(obj) = val.as_object_mut() {
                obj.insert("exit_code".to_string(), serde_json::json!(exit_code));
            }
            CliOutcome {
                exit_code,
                stdout: serde_json::to_string_pretty(&val).unwrap() + "\n",
                stderr: String::new(),
            }
        }
        OutputFormat::Text => {
            let mut out = String::new();
            use std::fmt::Write;
            let _ = writeln!(
                &mut out,
                "diff {} vs {} => {:?} (inputs compared: {})",
                report.old_target, report.new_target, report.finding, report.inputs_compared
            );
            if let Some(same) = report.same_contract_digest {
                let _ = writeln!(
                    &mut out,
                    "  contract changed: {}",
                    if same {
                        "no (candidate-only change)"
                    } else {
                        "yes (contract semantics or attached decisions differ)"
                    }
                );
            }
            if let Some(w) = &report.first_diff {
                let inp_str = w
                    .input
                    .iter()
                    .map(|(k, v)| format!("{k}={v}"))
                    .collect::<Vec<_>>()
                    .join(", ");
                let _ = writeln!(
                    &mut out,
                    "  first difference at ({inp_str}): old={}, new={}",
                    w.old_output, w.new_output
                );
            }
            if !report.flipped_decisions.is_empty() {
                let _ = writeln!(
                    &mut out,
                    "  flipped decisions: {}",
                    report.flipped_decisions.join(", ")
                );
                for df in &report.decision_details {
                    let _ = writeln!(
                        &mut out,
                        "    {}: old={} -> new={} (decision expect={})",
                        df.decision, df.old_output, df.new_output, df.expected
                    );
                }
            }
            CliOutcome {
                exit_code,
                stdout: out,
                stderr: String::new(),
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn exec_audit(
    format: OutputFormat,
    files: &[PathBuf],
    decisions_path: Option<&Path>,
    show_target: Option<&str>,
    proof_path: Option<&Path>,
    alethe_path: Option<&Path>,
    obligation_selector: Option<&str>,
    cert_path: Option<&Path>,
    no_cache: bool,
    diagnose_unproved: bool,
    inline_input: Option<&str>,
    domain_file: Option<&Path>,
    fuel: u64,
) -> CliOutcome {
    if proof_path.is_some() && alethe_path.is_some() {
        let d = Diagnostic::new(
            DiagCode::E0001IoOrCli,
            "`audit` accepts at most one of `--proof <file.vpf>` or `--alethe <file.alethe>`",
            None,
        );
        return render_diagnostics(format, None, &[d]);
    }
    // Validate the certificate file even in show-only mode (T68). A valid certificate still
    // needs its proof script (`.vpf` or `.alethe`) for independent no-cache replay.
    let loaded_certs_opt = if let Some(cp) = cert_path {
        let certs = match vouch_proof::read_universal_certs(cp) {
            Ok(certs) => certs,
            Err(e) => return render_divergence(format, &e),
        };
        if proof_path.is_none() && alethe_path.is_none() {
            let d = Diagnostic::new(
                DiagCode::E0001IoOrCli,
                "`audit --cert` requires `--proof <file.vpf>` or `--alethe <file.alethe>` to replay the certificate",
                None,
            );
            return render_diagnostics(format, None, &[d]);
        }
        Some((cp, certs))
    } else {
        None
    };
    if show_target.is_none() && proof_path.is_none() {
        let d = Diagnostic::new(
            DiagCode::E0001IoOrCli,
            "`audit` requires `--show <target>` and/or `--proof <file.vpf>` (use `--show <target>` with `--alethe`)",
            None,
        );
        return render_diagnostics(format, None, &[d]);
    }

    let mut all_paths = files.to_vec();
    if let Some(dp) = decisions_path {
        all_paths.push(dp.to_path_buf());
    }
    let sources = match load_source_files(&all_paths) {
        Ok(s) => s,
        Err(d) => return render_diagnostics(format, None, &[d]),
    };
    let (sm, sir_res) = compile(&sources);
    let module = match sir_res {
        Ok(m) => m,
        Err(diags) => return render_diagnostics(format, Some(&sm), &diags),
    };

    // If `--proof` is provided, independently generate source obligations FIRST,
    // pre-validate `--cert` (if present) against current obligations & vcl-k2-v1,
    // then recompile and re-verify every proof step from scratch in `vouch-kernel`.
    let mut universal_certs: Vec<vouch_kernel::UniversalCertificate> = Vec::new();
    let mut proof_target_name: Option<String> = None;
    let mut verified_cert_file: Option<String> = None;
    let mut proof_lowered_cache: Option<(
        vouch_sir::SirFnId,
        vouch_lower::LoweredTargetWithObligations,
        AdmittedEnv,
    )> = None;

    if let Some(pp) = proof_path {
        let vpf_src = match fs::read_to_string(pp) {
            Ok(s) => s,
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read proof file '{}': {e}", pp.display()),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        let p_target_name = match vouch_proof::parse_vpf_target(&vpf_src) {
            Ok(t) => t,
            Err(e) => {
                let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        let Some(p_target_fn_id) = vouch_proof::resolve_target_fn(&module, &p_target_name) else {
            let d = Diagnostic::new(
                DiagCode::E0301KernelAdmission,
                format!("proof target function '{p_target_name}' not found in module"),
                None,
            );
            return render_diagnostics(format, Some(&sm), &[d]);
        };
        let lowered_with_ob =
            match lower_function_env_with_obligations(&module, &sm, p_target_fn_id) {
                Ok(l) => l,
                Err(e) => {
                    let d = Diagnostic::new(
                        DiagCode::E0301KernelAdmission,
                        format!("lowering failed: {e}"),
                        Some(e.span()),
                    );
                    return render_diagnostics(format, Some(&sm), &[d]);
                }
            };
        let (def_digests, env_digest) = match compute_vcl_env_digests(&lowered_with_ob.lowered.env)
        {
            Ok(d) => d,
            Err(ke) => {
                let d = Diagnostic::new(
                    DiagCode::E0301KernelAdmission,
                    format!("kernel admission failed: {ke}"),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        let pre_admitted_opt = match admit_env(&lowered_with_ob.lowered.env) {
            Ok(a) => Some(a),
            Err(KernelError::UnresolvedCheckedConstruct { .. }) => None,
            Err(ke) => {
                let d = Diagnostic::new(
                    DiagCode::E0301KernelAdmission,
                    format!("kernel admission failed: {ke}"),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };

        // Pre-validate `--cert` against `vcl-k3-v0`, `proof_source == "vpf"`, and freshly generated
        // source obligations BEFORE re-verifying the proof, so stale/legacy/cross-source certs exit 4.
        if let Some((_, loaded_certs)) = &loaded_certs_opt {
            for loaded_c in loaded_certs {
                let pre_check = if let Some(adm) = &pre_admitted_opt {
                    vouch_proof::verify_universal_cert_binding_with_source(
                        loaded_c,
                        adm,
                        &lowered_with_ob.obligations,
                        lowered_with_ob.lowered.target_def,
                        None,
                        Some("vpf"),
                    )
                } else {
                    prevalidate_cert_before_replay(
                        loaded_c,
                        &lowered_with_ob.lowered.env,
                        &def_digests,
                        &env_digest,
                        &lowered_with_ob.obligations,
                        lowered_with_ob.lowered.target_def,
                        "vpf",
                    )
                };
                if let Err(bind_err) = pre_check {
                    return render_divergence(format, &bind_err);
                }
            }
        }

        // Recompile and independently replay the proof in `vouch-kernel` via two-stage topological
        // admission (`prove_vpf_lowered`), never trusting cached certificates.
        let (admitted_p, fresh_certs, compiled) = match vouch_proof::prove_vpf_lowered(
            &vpf_src,
            &module,
            &lowered_with_ob.lowered,
            &lowered_with_ob.obligations,
            fuel,
        ) {
            Ok(res) => res,
            Err(vouch_proof::ProveError::Kernel(KernelError::GoalBindingMismatch { reason })) => {
                return render_divergence(format, &reason);
            }
            Err(vouch_proof::ProveError::Kernel(KernelError::BudgetExhausted { limit })) => {
                let d = Diagnostic::new(
                    DiagCode::E0301KernelAdmission,
                    format!(
                        "incomplete proof verification: kernel evaluation budget exhausted ({limit} steps)"
                    ),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
            Err(e) => {
                let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        if fresh_certs.is_empty() {
            let d = Diagnostic::new(
                DiagCode::E0301KernelAdmission,
                "proof module produced 0 universal certificates",
                None,
            );
            return render_diagnostics(format, Some(&sm), &[d]);
        }

        if let Some((cp, loaded_certs)) = loaded_certs_opt {
            if loaded_certs.len() != fresh_certs.len() {
                return render_divergence(
                    format,
                    &format!(
                        "certificate count mismatch in '{}': file has {}, fresh proof produced {}",
                        cp.display(),
                        loaded_certs.len(),
                        fresh_certs.len()
                    ),
                );
            }
            for (loaded_c, fresh_c) in loaded_certs.iter().zip(&fresh_certs) {
                if loaded_c.theorem_id != fresh_c.theorem_id {
                    return render_divergence(
                        format,
                        &format!(
                            "certificate theorem_id '{}' does not match freshly proved '{}'",
                            loaded_c.theorem_id, fresh_c.theorem_id
                        ),
                    );
                }
                if loaded_c.property_kind != fresh_c.property_kind {
                    return render_divergence(
                        format,
                        &format!(
                            "certificate property_kind '{}' does not match freshly proved '{}'",
                            loaded_c.property_kind, fresh_c.property_kind
                        ),
                    );
                }
                if loaded_c.obligation_id != fresh_c.obligation_id
                    || loaded_c.obligation_digest != fresh_c.obligation_digest
                {
                    return render_divergence(
                        format,
                        &format!(
                            "certificate obligation binding for '{}' does not match freshly verified obligation",
                            loaded_c.theorem_id
                        ),
                    );
                }
                if loaded_c.proved_proposition != fresh_c.proved_proposition {
                    return render_divergence(
                        format,
                        &format!(
                            "certificate proved_proposition for '{}' does not match freshly verified proposition",
                            loaded_c.theorem_id
                        ),
                    );
                }
                if let Err(bind_err) = vouch_proof::verify_universal_cert_binding_with_source(
                    loaded_c,
                    &admitted_p,
                    &lowered_with_ob.obligations,
                    lowered_with_ob.lowered.target_def,
                    Some(&fresh_c.proof_digest),
                    Some("vpf"),
                ) {
                    return render_divergence(format, &bind_err);
                }
            }
            verified_cert_file = Some(cp.display().to_string());
        }

        proof_target_name = Some(compiled.target_name.clone());
        proof_lowered_cache = Some((p_target_fn_id, lowered_with_ob, admitted_p));
        universal_certs = fresh_certs;
    } else if let Some(ap) = alethe_path {
        let target_name = show_target.expect("validated above: --alethe requires --show <target>");
        let Some(p_target_fn_id) = vouch_proof::resolve_target_fn(&module, target_name) else {
            let d = Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!("unknown function or spec '{target_name}' for `audit --alethe`"),
                None,
            );
            return render_diagnostics(format, Some(&sm), &[d]);
        };
        let alethe_src = match fs::read_to_string(ap) {
            Ok(s) => s,
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read Alethe proof file '{}': {e}", ap.display()),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        let lowered_with_ob =
            match lower_function_env_with_obligations(&module, &sm, p_target_fn_id) {
                Ok(l) => l,
                Err(e) => {
                    let d = Diagnostic::new(
                        DiagCode::E0301KernelAdmission,
                        format!("lowering failed: {e}"),
                        Some(e.span()),
                    );
                    return render_diagnostics(format, Some(&sm), &[d]);
                }
            };
        let (def_digests, env_digest) = match compute_vcl_env_digests(&lowered_with_ob.lowered.env)
        {
            Ok(d) => d,
            Err(ke) => {
                let d = Diagnostic::new(
                    DiagCode::E0301KernelAdmission,
                    format!("kernel admission failed: {ke}"),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        let pre_admitted_opt = match admit_env(&lowered_with_ob.lowered.env) {
            Ok(a) => Some(a),
            Err(KernelError::UnresolvedCheckedConstruct { .. }) => None,
            Err(ke) => {
                let d = Diagnostic::new(
                    DiagCode::E0301KernelAdmission,
                    format!("kernel admission failed: {ke}"),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };

        // Pre-validate `--cert` against `vcl-k3-v0`, `proof_source == "alethe-reconstructed"`,
        // and freshly generated source obligations BEFORE replaying Alethe reconstruction.
        if let Some((_, loaded_certs)) = &loaded_certs_opt {
            for loaded_c in loaded_certs {
                let pre_check = if let Some(adm) = &pre_admitted_opt {
                    vouch_proof::verify_universal_cert_binding_with_source(
                        loaded_c,
                        adm,
                        &lowered_with_ob.obligations,
                        lowered_with_ob.lowered.target_def,
                        None,
                        Some("alethe-reconstructed"),
                    )
                } else {
                    prevalidate_cert_before_replay(
                        loaded_c,
                        &lowered_with_ob.lowered.env,
                        &def_digests,
                        &env_digest,
                        &lowered_with_ob.obligations,
                        lowered_with_ob.lowered.target_def,
                        "alethe-reconstructed",
                    )
                };
                if let Err(bind_err) = pre_check {
                    return render_divergence(format, &bind_err);
                }
            }
        }

        let ob = match vouch_alethe::resolve_obligation(
            &lowered_with_ob.obligations,
            obligation_selector,
        ) {
            Ok(ob) => ob,
            Err(e) => {
                let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };

        let (admitted_p, alethe_out) = match vouch_alethe::prove_alethe_for_unadmitted_env(
            &alethe_src,
            &module,
            &lowered_with_ob.lowered,
            &lowered_with_ob.obligations,
            ob,
            fuel,
        ) {
            Ok(out) => out,
            Err(e) if e.is_unknown() => {
                return render_unknown(format, "audit", target_name, &e.to_string());
            }
            Err(e) if e.is_binding_divergence() => {
                return render_divergence(format, &e.to_string());
            }
            Err(e) => {
                let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        let fresh_certs = alethe_out.certs;
        if let Some((cp, loaded_certs)) = loaded_certs_opt {
            if loaded_certs.len() != fresh_certs.len() {
                return render_divergence(
                    format,
                    &format!(
                        "certificate count mismatch in '{}': file has {}, fresh Alethe replay produced {}",
                        cp.display(),
                        loaded_certs.len(),
                        fresh_certs.len()
                    ),
                );
            }
            for (loaded_c, fresh_c) in loaded_certs.iter().zip(&fresh_certs) {
                if loaded_c.theorem_id != fresh_c.theorem_id
                    || loaded_c.property_kind != fresh_c.property_kind
                    || loaded_c.obligation_id != fresh_c.obligation_id
                    || loaded_c.obligation_digest != fresh_c.obligation_digest
                    || loaded_c.proved_proposition != fresh_c.proved_proposition
                {
                    return render_divergence(
                        format,
                        &format!(
                            "certificate '{}' does not match freshly reconstructed Alethe proof",
                            loaded_c.theorem_id
                        ),
                    );
                }
                if let Err(bind_err) = vouch_proof::verify_universal_cert_binding_with_source(
                    loaded_c,
                    &admitted_p,
                    &lowered_with_ob.obligations,
                    lowered_with_ob.lowered.target_def,
                    Some(&fresh_c.proof_digest),
                    Some("alethe-reconstructed"),
                ) {
                    return render_divergence(format, &bind_err);
                }
            }
            verified_cert_file = Some(cp.display().to_string());
        }

        proof_target_name = Some(target_name.to_string());
        proof_lowered_cache = Some((p_target_fn_id, lowered_with_ob, admitted_p));
        universal_certs = fresh_certs;
    }

    let resolved_name = show_target
        .map(ToString::to_string)
        .or(proof_target_name)
        .unwrap();

    let Some(target_fn) = resolve_target_function(&module, &resolved_name) else {
        let d = Diagnostic::new(
            DiagCode::E0202UnknownSymbol,
            format!("unknown function or spec '{resolved_name}' for `audit`"),
            None,
        );
        return render_diagnostics(format, Some(&sm), &[d]);
    };

    let (target_lowered_with_ob, admitted_base, target_digest, env_digest, target_admitted) =
        if let Some((cached_id, cached_low, cached_adm)) = proof_lowered_cache
            && cached_id == target_fn.id
        {
            let td = cached_adm
                .get(cached_low.lowered.target_def)
                .map(|a| a.digest.clone())
                .unwrap_or_default();
            let ed = cached_adm.env_digest().to_string();
            (cached_low, cached_adm, td, ed, true)
        } else {
            let l = match lower_function_env_with_obligations(&module, &sm, target_fn.id) {
                Ok(l) => l,
                Err(e) => {
                    let d = Diagnostic::new(
                        DiagCode::E0301KernelAdmission,
                        e.to_string(),
                        Some(e.span()),
                    );
                    return render_diagnostics(format, Some(&sm), &[d]);
                }
            };
            match admit_env(&l.lowered.env) {
                Ok(a) => {
                    let td = a
                        .get(l.lowered.target_def)
                        .map(|adef| adef.digest.clone())
                        .unwrap_or_default();
                    let ed = a.env_digest().to_string();
                    (l, a, td, ed, true)
                }
                Err(KernelError::UnresolvedCheckedConstruct { .. }) => {
                    let prefix_adm = match admit_prefix_for_obligations(&l.lowered.env) {
                        Ok(p) => p,
                        Err(ke) => {
                            let d = Diagnostic::new(
                                DiagCode::E0301KernelAdmission,
                                ke.to_string(),
                                Some(target_fn.span),
                            );
                            return render_diagnostics(format, Some(&sm), &[d]);
                        }
                    };
                    let (def_digests, full_env_digest) =
                        match compute_vcl_env_digests(&l.lowered.env) {
                            Ok(d) => d,
                            Err(ke) => {
                                let d = Diagnostic::new(
                                    DiagCode::E0301KernelAdmission,
                                    ke.to_string(),
                                    Some(target_fn.span),
                                );
                                return render_diagnostics(format, Some(&sm), &[d]);
                            }
                        };
                    let is_adm = prefix_adm.get(l.lowered.target_def).is_some();
                    let td = def_digests
                        .get(&l.lowered.target_def)
                        .cloned()
                        .unwrap_or_default();
                    (l, prefix_adm, td, full_env_digest, is_adm)
                }
                Err(ke) => {
                    let d = Diagnostic::new(
                        DiagCode::E0301KernelAdmission,
                        ke.to_string(),
                        Some(target_fn.span),
                    );
                    return render_diagnostics(format, Some(&sm), &[d]);
                }
            }
        };

    // Only verified non-`UserTheorem` certificates matching the exact `(ObligationId, obligation_digest)`
    // may discharge obligations in the contract ledger (never raw `theorem_id` strings!).
    let verified_obligations: BTreeMap<ObligationId, &vouch_kernel::UniversalCertificate> =
        universal_certs
            .iter()
            .filter(|c| {
                c.property_kind != PropertyKind::UserTheorem
                    && (c.target_def == target_lowered_with_ob.lowered.target_def
                        || (c.property_kind == PropertyKind::CheckedConstruct
                            && target_lowered_with_ob.obligations.iter().any(|o| {
                                o.target_def == c.target_def
                                    && o.id.property_kind == PropertyKind::CheckedConstruct
                            })))
            })
            .filter_map(|c| Some((c.obligation_id.clone()?, c)))
            .collect();

    let empty_var_names = BTreeMap::new();
    let mut source_obligations_json: Vec<serde_json::Value> = Vec::new();
    let mut covered_obligations_json: Vec<serde_json::Value> = Vec::new();
    let mut unproved_obligations: Vec<serde_json::Value> = Vec::new();
    for ob in &target_lowered_with_ob.obligations {
        let ob_digest = compute_obligation_digest(&admitted_base, ob);
        let verified_cert = verified_obligations
            .get(&ob.id)
            .copied()
            .filter(|c| c.obligation_digest.as_deref() == Some(ob_digest.as_str()));
        let is_covered = verified_cert.is_some();
        let prop_label = obligation_property_label(&ob.id);
        let goal_str = format_prop(
            &ob.goal,
            &target_lowered_with_ob.lowered.env,
            &empty_var_names,
        );
        let entry = serde_json::json!({
            "obligation_id": ob.id.display_id(),
            "property": prop_label,
            "property_kind": ob.id.property_kind,
            "contract": ob.id.contract_name,
            "contract_version": ob.id.contract_version,
            "law": ob.id.law_name,
            "target": ob.id.target_name,
            "obligation_digest": ob_digest,
            "goal": goal_str,
            "status": if is_covered { "UniversalProved" } else { "Pending" },
        });
        if is_covered {
            covered_obligations_json.push(entry.clone());
        } else {
            unproved_obligations.push(serde_json::json!({
                "property": prop_label,
                "property_kind": ob.id.property_kind,
                "obligation_id": ob.id.display_id(),
                "obligation_digest": ob_digest,
                "goal": goal_str,
                "status": "UnprovedUniversalObligation",
                "scope": "Not universally Proved",
            }));
        }
        source_obligations_json.push(entry);
    }

    // Build RuntimeChecked evidence ledger for `@verify(witness = ..., fallback = ...)` candidates.
    let mut verify_policy_json: Option<serde_json::Value> = None;
    let mut runtime_checked_obligations: Vec<serde_json::Value> = Vec::new();
    let mut execution_dependencies: Vec<String> = vec![
        format!("vouch-vir ({})", vouch_vir::VIR_VERSION),
        "vouch-codegen-rust".to_string(),
        "vouch-rt".to_string(),
        "rustc".to_string(),
    ];
    let mut integer_representation_notes: Vec<String> = Vec::new();
    if let Ok(vir_mod) = vouch_vir::lower_sir_to_vir(&module) {
        let boundary = check_backend_boundary(&vir_mod, VirBackendTarget::Rust);
        for dep in boundary.execution_dependencies {
            if !execution_dependencies.contains(&dep) {
                execution_dependencies.push(dep);
            }
        }
        integer_representation_notes = boundary.integer_representation_notes;
    }
    if let Some(policy) = &target_fn.verify_policy {
        let witness_name = module
            .function(policy.witness_fn)
            .map(|f| f.name.as_str())
            .unwrap_or("<unknown>");
        let fallback_name = module
            .function(policy.fallback_fn)
            .map(|f| f.name.as_str())
            .unwrap_or("<unknown>");
        let has_inout_map = target_fn
            .params
            .iter()
            .any(|p| p.mode == SirParamMode::InOut && matches!(p.ty, ValType::Map(_, _)));
        let has_other_inout = target_fn
            .params
            .iter()
            .any(|p| p.mode == SirParamMode::InOut && !matches!(p.ty, ValType::Map(_, _)));
        let isolation = match (has_inout_map, has_other_inout) {
            (true, true) => "delta_overlay+cow",
            (true, false) => "delta_overlay",
            (false, true) => "cow",
            (false, false) => "pure_value",
        };
        verify_policy_json = Some(serde_json::json!({
            "witness": witness_name,
            "fallback": fallback_name,
            "isolation": isolation,
            "has_via_adapter_ok": target_fn.via.is_some(),
        }));

        if has_inout_map {
            execution_dependencies.push("vouch-rt::DeltaMap (delta overlay isolation)".to_string());
        }
        if has_other_inout {
            execution_dependencies.push("vouch-rt::CowStage (copy-on-write isolation)".to_string());
        }
        execution_dependencies.push(format!("witness wrapper ({witness_name})"));
        execution_dependencies.push(format!("fallback ({fallback_name})"));

        for ob in &target_lowered_with_ob.obligations {
            if ob.id.property_kind != PropertyKind::CheckerSoundness {
                continue;
            }
            let ob_digest = compute_obligation_digest(&admitted_base, ob);
            let proved_cert = verified_obligations
                .get(&ob.id)
                .copied()
                .filter(|c| c.obligation_digest.as_deref() == Some(ob_digest.as_str()));
            runtime_checked_obligations.push(serde_json::json!({
                "property": ob.id.law_name,
                "checker_soundness_obligation": ob.id.display_id(),
                "witness": witness_name,
                "fallback": fallback_name,
                "isolation": isolation,
                "status": if proved_cert.is_some() {
                    "RuntimeChecked (ProvedChecker)"
                } else {
                    "RuntimeChecked (UnprovedChecker)"
                },
                "checker_soundness_proof_digest": proved_cert.map(|c| c.proof_digest.clone()),
                "note": if proved_cert.is_some() {
                    "runtime wrapper checks witness and falls back on failure; CheckerSoundness is universally proved by vouch-kernel"
                } else {
                    "records runtime check execution only; CheckerSoundness is not yet universally proved"
                },
            }));
        }
        if target_fn.via.is_some() {
            let adapter_ob = target_lowered_with_ob
                .obligations
                .iter()
                .find(|o| o.id.property_kind == PropertyKind::AdapterOk);
            let adapter_proved = adapter_ob.and_then(|o| {
                let d = compute_obligation_digest(&admitted_base, o);
                verified_obligations
                    .get(&o.id)
                    .copied()
                    .filter(|c| c.obligation_digest.as_deref() == Some(d.as_str()))
            });
            runtime_checked_obligations.push(serde_json::json!({
                "property": "adapter_ok",
                "adapter_ok_obligation": adapter_ob.map(|o| o.id.display_id()),
                "witness": witness_name,
                "fallback": fallback_name,
                "isolation": isolation,
                "status": if adapter_proved.is_some() {
                    "UniversalProved + RuntimeChecked"
                } else {
                    "RuntimeChecked (AdapterOkWrapper)"
                },
                "note": "runtime wrapper verifies via guards and frame preservation (DeltaMap::equals_base / CowStage::equals_base) before commit",
            }));
        }
    }

    let mut dec_env = target_lowered_with_ob.lowered.env.clone();
    let mut dec_goals = Vec::new();
    if let vouch_front::sema::FnRole::Candidate(cid) | vouch_front::sema::FnRole::SpecBody(cid) =
        target_fn.role
        && let Some(contract) = module.contract(cid)
    {
        for (idx, ens) in contract.ensures.iter().enumerate() {
            let ens_name = format!("ensures_{idx}");
            let already_tracked = target_lowered_with_ob.obligations.iter().any(|o| {
                o.id.property_kind == PropertyKind::ContractEnsures && o.id.law_name == ens_name
            });
            if !already_tracked {
                let reason = target_lowered_with_ob
                    .unsupported_obligations
                    .iter()
                    .find(|u| u.law_name == ens_name)
                    .map(|u| u.reason.as_str())
                    .unwrap_or("ensures obligation could not be lowered to universal VCL");
                unproved_obligations.push(serde_json::json!({
                    "property": format!("ensures |{}| {}", ens.binder_name, ens.source_text),
                    "property_kind": PropertyKind::ContractEnsures,
                    "status": "UnsupportedUniversalObligation",
                    "reason": reason,
                    "scope": "Not universally Proved (bounded/runtime check only)",
                }));
            }
        }
        for law in module.laws.iter().filter(|l| l.target_contract == cid) {
            let already_tracked = target_lowered_with_ob.obligations.iter().any(|o| {
                o.id.property_kind == PropertyKind::ContractLaw && o.id.law_name == law.name
            });
            if !already_tracked {
                let reason = target_lowered_with_ob
                    .unsupported_obligations
                    .iter()
                    .find(|u| u.law_name == law.name)
                    .map(|u| u.reason.as_str())
                    .unwrap_or("law is not covered by universal VCL obligations");
                unproved_obligations.push(serde_json::json!({
                    "property": format!("law {}", law.name),
                    "property_kind": PropertyKind::ContractLaw,
                    "status": "UnsupportedUniversalObligation",
                    "reason": reason,
                    "scope": "Not universally Proved (K0/bounded check only)",
                }));
            }
        }
        for &did in &contract.decisions {
            if let Some(dec) = module.decision(did) {
                match lower_decision_goal_any(&module, &sm, target_fn, dec, &mut dec_env) {
                    Ok(g) => dec_goals.push((dec, g)),
                    Err(e) => {
                        let d = Diagnostic::new(
                            DiagCode::E0301KernelAdmission,
                            e.to_string(),
                            Some(e.span()),
                        );
                        return render_diagnostics(format, Some(&sm), &[d]);
                    }
                }
            }
        }
    }

    let admitted_for_decs = if !target_admitted {
        None
    } else if dec_goals.is_empty() {
        Some(admitted_base.clone())
    } else {
        match admit_env(&dec_env) {
            Ok(a) => Some(a),
            Err(KernelError::UnresolvedCheckedConstruct { .. }) => None,
            Err(ke) => {
                let d = Diagnostic::new(
                    DiagCode::E0301KernelAdmission,
                    ke.to_string(),
                    Some(target_fn.span),
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        }
    };

    let cert_target_def = target_lowered_with_ob
        .lowered
        .via_dec_eval_def
        .unwrap_or(target_lowered_with_ob.lowered.target_def);
    let audit_contract_ret_ty: Option<&ValType> = target_fn
        .via
        .as_ref()
        .and_then(|v| module.contract(v.contract_id))
        .map(|c| &c.ret_ty);
    let mut closed_goal_results = Vec::new();
    for (dec, lowered_goal) in &dec_goals {
        let Some(admitted_for_decs) = &admitted_for_decs else {
            let goal_id = match lowered_goal {
                LoweredDecisionGoal::EvalEq(g) => g.goal_id.as_str(),
                LoweredDecisionGoal::EvalPred(g) => g.goal_id.as_str(),
            };
            closed_goal_results.push(serde_json::json!({
                "decision": dec.name,
                "goal_id": goal_id,
                "status": "PendingKernelAdmission",
                "reason": "target has unproved CheckedConstruct obligations; kernel admission pending",
            }));
            continue;
        };
        let (goal_id, check_res) = match lowered_goal {
            LoweredDecisionGoal::EvalEq(g) => (
                g.goal_id.as_str(),
                check_eval_eq(admitted_for_decs, g, fuel),
            ),
            LoweredDecisionGoal::EvalPred(g) => (
                g.goal_id.as_str(),
                check_eval_pred(admitted_for_decs, g, fuel),
            ),
        };
        match check_res {
            Ok(cert) => {
                if let Err(bind_err) =
                    verify_certificate_binding(&cert, goal_id, admitted_for_decs, cert_target_def)
                {
                    return render_divergence(format, &bind_err);
                }
                // Independently verify SIR input/output/expect agreement per decision before
                // certifying `ProvedClosedEvalEq` / `ProvedClosedEvalPred` in audit output.
                let empty = BTreeMap::new();
                let x_sir: Vec<SirValue> = dec
                    .inputs
                    .iter()
                    .filter_map(|ie| {
                        vouch_explore::evaluate_expr_with_locals(&module, ie, &empty, fuel, None)
                            .ok()
                    })
                    .collect();
                if x_sir.len() != dec.inputs.len() {
                    return render_divergence(
                        format,
                        &format!(
                            "audit dual-eval divergence on '{}': SIR input evaluation unavailable while VCL proved {}",
                            dec.name, cert.canonical_value
                        ),
                    );
                }
                match &dec.expect {
                    DecisionExpect::Exact(exp_expr) => {
                        let exp_sir = vouch_explore::evaluate_expr_with_locals(
                            &module, exp_expr, &empty, fuel, None,
                        )
                        .ok();
                        let Some(exp_sir) = exp_sir else {
                            return render_divergence(
                                format,
                                &format!(
                                    "audit dual-eval divergence on '{}': SIR expectation unavailable while VCL proved {}",
                                    dec.name, cert.canonical_value
                                ),
                            );
                        };
                        if let (Some(_via), Some(c_ret_ty)) =
                            (&target_fn.via, audit_contract_ret_ty)
                        {
                            let ve = match evaluate_candidate_via(&module, target_fn, &x_sir, fuel)
                            {
                                Ok(v) => v,
                                Err(e) => {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "audit dual-eval divergence on '{}': SIR via evaluation failed ({e:?}) while VCL proved {}",
                                            dec.name, cert.canonical_value
                                        ),
                                    );
                                }
                            };
                            let sir_tuple = match (&ve.projected, ve.adapter_ok) {
                                (Some(proj), true) => Some(VclValue::Tuple(vec![
                                    VclValue::Bool(true),
                                    sir_to_vcl_val_in_module(&module, proj, c_ret_ty),
                                ])),
                                _ => None,
                            };
                            let exp_tuple = VclValue::Tuple(vec![
                                VclValue::Bool(true),
                                sir_to_vcl_val_in_module(&module, &exp_sir, c_ret_ty),
                            ]);
                            if sir_tuple.as_ref() != Some(&cert.canonical_value)
                                || exp_tuple != cert.canonical_value
                            {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "audit dual-eval divergence on '{}': SIR adapter_ok={} expect={}, VCL proved={}",
                                        dec.name, ve.adapter_ok, exp_sir, cert.canonical_value
                                    ),
                                );
                            }
                        } else {
                            let sir_val = match evaluate_function(
                                &module,
                                target_fn.id,
                                &x_sir,
                                fuel,
                            ) {
                                Ok((v, _)) => v,
                                Err(e) => {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "audit dual-eval divergence on '{}': SIR evaluation failed ({e:?}) while VCL proved {}",
                                            dec.name, cert.canonical_value
                                        ),
                                    );
                                }
                            };
                            if sir_to_vcl_val_in_module(&module, &sir_val, &target_fn.ret_ty)
                                != cert.canonical_value
                                || sir_to_vcl_val_in_module(&module, &exp_sir, &target_fn.ret_ty)
                                    != cert.canonical_value
                            {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "audit dual-eval divergence on '{}': SIR output={} expect={}, VCL proved={}",
                                        dec.name, sir_val, exp_sir, cert.canonical_value
                                    ),
                                );
                            }
                        }
                        closed_goal_results.push(serde_json::json!({
                            "decision": dec.name,
                            "goal_id": cert.goal_id,
                            "status": "ProvedClosedEvalEq",
                            "canonical_value": cert.canonical_value.to_string(),
                            "lhs_steps": cert.lhs_steps,
                            "rhs_steps": cert.rhs_steps,
                            "evidence_scope": "ClosedInputEvalEq (single closed input only; not universal Proved)",
                        }));
                    }
                    DecisionExpect::Where {
                        binder_id,
                        predicate,
                        ..
                    } => {
                        let obs_sir = if let (Some(_via), Some(c_ret_ty)) =
                            (&target_fn.via, audit_contract_ret_ty)
                        {
                            let ve = match evaluate_candidate_via(&module, target_fn, &x_sir, fuel)
                            {
                                Ok(v) => v,
                                Err(e) => {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "audit dual-eval divergence on '{}': SIR via evaluation failed ({e:?}) while VCL proved {}",
                                            dec.name, cert.canonical_value
                                        ),
                                    );
                                }
                            };
                            let sir_tuple = match (&ve.projected, ve.adapter_ok) {
                                (Some(proj), true) => Some(VclValue::Tuple(vec![
                                    VclValue::Bool(true),
                                    sir_to_vcl_val_in_module(&module, proj, c_ret_ty),
                                ])),
                                _ => None,
                            };
                            if sir_tuple.as_ref() != Some(&cert.canonical_value) {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "audit dual-eval divergence on '{}': SIR adapter_ok={}, VCL proved={}",
                                        dec.name, ve.adapter_ok, cert.canonical_value
                                    ),
                                );
                            }
                            ve.projected.unwrap()
                        } else {
                            let sir_val = match evaluate_function(
                                &module,
                                target_fn.id,
                                &x_sir,
                                fuel,
                            ) {
                                Ok((v, _)) => v,
                                Err(e) => {
                                    return render_divergence(
                                        format,
                                        &format!(
                                            "audit dual-eval divergence on '{}': SIR evaluation failed ({e:?}) while VCL proved {}",
                                            dec.name, cert.canonical_value
                                        ),
                                    );
                                }
                            };
                            if sir_to_vcl_val_in_module(&module, &sir_val, &target_fn.ret_ty)
                                != cert.canonical_value
                            {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "audit dual-eval divergence on '{}': SIR output={}, VCL proved={}",
                                        dec.name, sir_val, cert.canonical_value
                                    ),
                                );
                            }
                            sir_val
                        };
                        let mut pred_locals = BTreeMap::new();
                        pred_locals.insert(*binder_id, obs_sir);
                        let sir_pred = vouch_explore::evaluate_expr_with_locals(
                            &module,
                            predicate,
                            &pred_locals,
                            fuel,
                            None,
                        );
                        if sir_pred != Ok(SirValue::Bool(true)) {
                            return render_divergence(
                                format,
                                &format!(
                                    "audit dual-eval expect_where divergence on '{}': SIR predicate={sir_pred:?}, VCL proved true",
                                    dec.name
                                ),
                            );
                        }
                        closed_goal_results.push(serde_json::json!({
                            "decision": dec.name,
                            "goal_id": cert.goal_id,
                            "status": "ProvedClosedEvalPred",
                            "canonical_value": cert.canonical_value.to_string(),
                            "lhs_steps": cert.lhs_steps,
                            "rhs_steps": cert.rhs_steps,
                            "evidence_scope": "ClosedInputEvalPred (single closed expect_where input only; not universal Proved)",
                        }));
                    }
                }
            }
            Err(e) => {
                closed_goal_results.push(serde_json::json!({
                    "decision": dec.name,
                    "goal_id": goal_id,
                    "status": "Failed",
                    "reason": e.to_string(),
                }));
            }
        }
    }

    let closed_eval_steps_observed: u64 = closed_goal_results
        .iter()
        .map(|g| g["lhs_steps"].as_u64().unwrap_or(0) + g["rhs_steps"].as_u64().unwrap_or(0))
        .sum();
    let resource_obligations = vec![serde_json::json!({
        "property": "resource_bound",
        "status": "Unknown",
        "scope": "Heap, stack, and execution-time upper bounds are not proved by VCL",
        "closed_eval_steps_observed": (!closed_goal_results.is_empty()).then_some(closed_eval_steps_observed),
    })];

    let local_diagnostics_report: Option<LocalDiagnosticsReport> = if diagnose_unproved
        && !unproved_obligations.is_empty()
    {
        let loaded = if let Some(df) = domain_file {
            let raw = match fs::read_to_string(df) {
                Ok(s) => s,
                Err(e) => {
                    let d = Diagnostic::new(
                        DiagCode::E0001IoOrCli,
                        format!("failed to read domain file '{}': {e}", df.display()),
                        None,
                    );
                    return render_diagnostics(format, Some(&sm), &[d]);
                }
            };
            match load_toml_domains(&module, &raw, &target_fn.params, None) {
                Ok(l) => l,
                Err(d) => return render_diagnostics(format, Some(&sm), &[d]),
            }
        } else {
            domain::LoadedDomains {
                input: None,
                output: None,
                sampling: None,
            }
        };
        let input_domain = if let Some(raw_in) = inline_input {
            match parse_inline_input_domain(raw_in, &target_fn.params) {
                Ok(d) => Some(d),
                Err(diag) => return render_diagnostics(format, Some(&sm), &[diag]),
            }
        } else {
            loaded.input
        };
        match diagnose_obligations(
            &module,
            &sm,
            target_fn,
            obligation_selector,
            input_domain.as_ref(),
            loaded.sampling.as_ref(),
            SearchBudget {
                max_inputs: 100_000,
                max_outputs_per_input: 1,
                max_total_pairs: 100_000,
                fuel_per_eval: fuel,
            },
        ) {
            Ok(rep) => Some(rep),
            Err(msg) => {
                let d = Diagnostic::new(DiagCode::E0301KernelAdmission, msg, Some(target_fn.span));
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        }
    } else {
        None
    };

    let defs_rendered: Vec<String> = target_lowered_with_ob
        .lowered
        .env
        .defs
        .iter()
        .map(|d| format_def(d, &target_lowered_with_ob.lowered.env))
        .collect();
    let digest_preview = &target_digest[..target_digest.len().min(12)];

    match format {
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "command": "audit",
                "target": target_fn.name,
                "admitted": target_admitted,
                "no_cache": no_cache,
                "vcl_version": vouch_kernel::VCL_VERSION,
                "trusted_dependencies": [
                    format!("vouch-kernel ({})", vouch_kernel::VCL_VERSION),
                    "vouch-front + vouch-sir (source-to-SIR frontend)",
                    "vouch-lower (first-order SIR->VCL + source obligation lowering)",
                ],
                "execution_dependencies": execution_dependencies,
                "integer_representation_notes": integer_representation_notes,
                "verify_policy": verify_policy_json,
                "runtime_checked_obligations": runtime_checked_obligations,
                "target_digest": target_digest,
                "env_digest": env_digest,
                "source_obligations": source_obligations_json,
                "covered_obligations": covered_obligations_json,
                "universal_certificates": universal_certs,
                "verified_cert_file": verified_cert_file,
                "closed_goals": closed_goal_results,
                "unproved_universal_obligations": unproved_obligations,
                "resource_obligations": resource_obligations,
                "local_diagnostics": local_diagnostics_report,
                "vcl_definitions": defs_rendered,
                "exit_code": 0,
            });
            CliOutcome {
                exit_code: 0,
                stdout: serde_json::to_string_pretty(&payload).unwrap() + "\n",
                stderr: String::new(),
            }
        }
        OutputFormat::Text => {
            let mut out = String::new();
            use std::fmt::Write;
            if target_admitted {
                let _ = writeln!(
                    &mut out,
                    "audit {} [admitted in {}, digest={}, no_cache={}]",
                    target_fn.name,
                    vouch_kernel::VCL_VERSION,
                    digest_preview,
                    no_cache
                );
            } else {
                let _ = writeln!(
                    &mut out,
                    "audit {} [unadmitted pending CheckedConstruct in {}, digest={}, no_cache={}]",
                    target_fn.name,
                    vouch_kernel::VCL_VERSION,
                    digest_preview,
                    no_cache
                );
            }
            let _ = writeln!(
                &mut out,
                "  trusted dependencies: vouch-kernel ({}), vouch-front, vouch-sir, vouch-lower",
                vouch_kernel::VCL_VERSION
            );
            let _ = writeln!(
                &mut out,
                "  execution dependencies (codegen): {}",
                execution_dependencies.join(", ")
            );
            if let Some(vp) = &verify_policy_json {
                let _ = writeln!(
                    &mut out,
                    "  runtime witness policy: witness={}, fallback={}, isolation={}, via_adapter_ok={}",
                    vp["witness"].as_str().unwrap_or(""),
                    vp["fallback"].as_str().unwrap_or(""),
                    vp["isolation"].as_str().unwrap_or(""),
                    vp["has_via_adapter_ok"].as_bool().unwrap_or(false),
                );
            }
            for rc in &runtime_checked_obligations {
                let _ = writeln!(
                    &mut out,
                    "  runtime checked {}: {} [witness={}, fallback={}, isolation={}]",
                    rc["property"].as_str().unwrap_or(""),
                    rc["status"].as_str().unwrap_or(""),
                    rc["witness"].as_str().unwrap_or(""),
                    rc["fallback"].as_str().unwrap_or(""),
                    rc["isolation"].as_str().unwrap_or(""),
                );
            }
            for uc in &universal_certs {
                let ob_tag = uc
                    .obligation_id
                    .as_ref()
                    .map(|id| format!(" obligation={}", id.display_id()))
                    .unwrap_or_default();
                let src_tag = uc.proof_source.as_deref().unwrap_or("vpf");
                let _ = writeln!(
                    &mut out,
                    "  universal theorem {} [{}]{}: {} [source={}, rules: {}, proof_digest={}]",
                    uc.theorem_id,
                    uc.property_kind,
                    ob_tag,
                    uc.scope,
                    src_tag,
                    uc.rules_used.join(", "),
                    &uc.proof_digest[..12]
                );
                let _ = writeln!(&mut out, "    proved: {}", uc.proved_proposition);
            }
            if let Some(cf) = &verified_cert_file {
                let _ = writeln!(&mut out, "  verified certificate binding: {cf} (OK)");
            }
            for co in &covered_obligations_json {
                let _ = writeln!(
                    &mut out,
                    "  covered obligation {} ({}): UniversalProved",
                    co["obligation_id"].as_str().unwrap_or(""),
                    co["property"].as_str().unwrap_or("")
                );
            }
            for cg in &closed_goal_results {
                let scope_note = cg["evidence_scope"]
                    .as_str()
                    .unwrap_or("ClosedInputEvalEq (not universal Proved)");
                let _ = writeln!(
                    &mut out,
                    "  closed goal {}: {} [scope: {}]",
                    cg["goal_id"].as_str().unwrap_or(""),
                    cg["status"].as_str().unwrap_or(""),
                    scope_note
                );
            }
            for uo in &unproved_obligations {
                let reason_suffix = uo["reason"]
                    .as_str()
                    .map(|r| format!(" ({r})"))
                    .unwrap_or_default();
                let _ = writeln!(
                    &mut out,
                    "  universal obligation {}: {}{}",
                    uo["property"].as_str().unwrap_or(""),
                    uo["status"].as_str().unwrap_or(""),
                    reason_suffix
                );
            }
            let _ = writeln!(
                &mut out,
                "  resource obligation resource_bound: Unknown (Heap, stack, and execution-time upper bounds are not proved by VCL)"
            );
            if let Some(ld) = &local_diagnostics_report {
                for lr in &ld.results {
                    let _ = writeln!(
                        &mut out,
                        "  local diag [{}]: {:?} ({})",
                        lr.obligation_id, lr.status, lr.diagnostic_hint
                    );
                }
            }
            for d in &defs_rendered {
                let _ = writeln!(&mut out, "  {d}");
            }
            CliOutcome {
                exit_code: 0,
                stdout: out,
                stderr: String::new(),
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn exec_prove(
    format: OutputFormat,
    files: &[PathBuf],
    proof_path: Option<&Path>,
    alethe_path: Option<&Path>,
    target: Option<&str>,
    obligation_selector: Option<&str>,
    solver: Option<ProveSolverChoice>,
    solver_cmd: Option<&str>,
    solver_timeout_ms: u64,
    emit_smt2: Option<&Path>,
    emit_alethe: Option<&Path>,
    cert_out: Option<&Path>,
    fuel: u64,
) -> CliOutcome {
    let mode_count = usize::from(proof_path.is_some())
        + usize::from(alethe_path.is_some())
        + usize::from(solver.is_some());
    if mode_count == 0 {
        let d = Diagnostic::new(
            DiagCode::E0001IoOrCli,
            "`prove` requires one of `--proof <file.vpf>`, `--alethe <file.alethe>`, or `--solver cvc5`",
            None,
        );
        return render_diagnostics(format, None, &[d]);
    }
    if mode_count > 1 {
        let d = Diagnostic::new(
            DiagCode::E0001IoOrCli,
            "`prove` accepts only one of `--proof`, `--alethe`, or `--solver` at a time",
            None,
        );
        return render_diagnostics(format, None, &[d]);
    }

    let sources = match load_source_files(files) {
        Ok(s) => s,
        Err(d) => return render_diagnostics(format, None, &[d]),
    };
    let (sm, sir_res) = compile(&sources);
    let module = match sir_res {
        Ok(m) => m,
        Err(diags) => return render_diagnostics(format, Some(&sm), &diags),
    };

    if let Some(pp) = proof_path {
        let vpf_src = match fs::read_to_string(pp) {
            Ok(s) => s,
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read proof file '{}': {e}", pp.display()),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };

        let p_target_name = match vouch_proof::parse_vpf_target(&vpf_src) {
            Ok(t) => t,
            Err(e) => {
                let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        let Some(p_target_fn_id) = vouch_proof::resolve_target_fn(&module, &p_target_name) else {
            let d = Diagnostic::new(
                DiagCode::E0301KernelAdmission,
                format!("proof target function '{p_target_name}' not found in module"),
                None,
            );
            return render_diagnostics(format, Some(&sm), &[d]);
        };
        let lowered_with_ob =
            match lower_function_env_with_obligations(&module, &sm, p_target_fn_id) {
                Ok(l) => l,
                Err(e) => {
                    let d = Diagnostic::new(
                        DiagCode::E0301KernelAdmission,
                        format!("lowering failed: {e}"),
                        Some(e.span()),
                    );
                    return render_diagnostics(format, Some(&sm), &[d]);
                }
            };
        let (admitted, certs, compiled) = match vouch_proof::prove_vpf_lowered(
            &vpf_src,
            &module,
            &lowered_with_ob.lowered,
            &lowered_with_ob.obligations,
            fuel,
        ) {
            Ok(res) => res,
            Err(vouch_proof::ProveError::Kernel(KernelError::GoalBindingMismatch { reason })) => {
                return render_divergence(format, &reason);
            }
            Err(vouch_proof::ProveError::Kernel(KernelError::BudgetExhausted { limit })) => {
                let d = Diagnostic::new(
                    DiagCode::E0301KernelAdmission,
                    format!(
                        "incomplete proof verification: kernel evaluation budget exhausted ({limit} steps)"
                    ),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
            Err(e) => {
                let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };

        if certs.is_empty() {
            let d = Diagnostic::new(
                DiagCode::E0301KernelAdmission,
                "proof module produced 0 universal certificates; at least one theorem is required",
                None,
            );
            return render_diagnostics(format, Some(&sm), &[d]);
        }

        for cert in &certs {
            if let Err(bind_err) = vouch_proof::verify_universal_cert_binding_with_source(
                cert,
                &admitted,
                &lowered_with_ob.obligations,
                lowered_with_ob.lowered.target_def,
                None,
                Some("vpf"),
            ) {
                return render_divergence(format, &bind_err);
            }
        }

        let mut cert_written: Option<String> = None;
        if let Some(co) = cert_out {
            if let Err(e) = vouch_proof::write_universal_certs(co, &certs) {
                let d = Diagnostic::new(DiagCode::E0001IoOrCli, e, None);
                return render_diagnostics(format, Some(&sm), &[d]);
            }
            cert_written = Some(co.display().to_string());
        }

        let empty_var_names = BTreeMap::new();
        let source_obligations_json: Vec<serde_json::Value> = lowered_with_ob
            .obligations
            .iter()
            .map(|ob| {
                let ob_digest = compute_obligation_digest(&admitted, ob);
                let covered = certs.iter().any(|c| {
                    c.property_kind != PropertyKind::UserTheorem
                        && c.obligation_id.as_ref() == Some(&ob.id)
                        && c.obligation_digest.as_deref() == Some(ob_digest.as_str())
                });
                serde_json::json!({
                    "obligation_id": ob.id.display_id(),
                    "property": obligation_property_label(&ob.id),
                    "property_kind": ob.id.property_kind,
                    "obligation_digest": ob_digest,
                    "goal": format_prop(&ob.goal, &lowered_with_ob.lowered.env, &empty_var_names),
                    "status": if covered { "UniversalProved" } else { "Pending" },
                })
            })
            .collect();
        let unsupported_obligations_json: Vec<serde_json::Value> = lowered_with_ob
            .unsupported_obligations
            .iter()
            .map(|u| {
                serde_json::json!({
                    "property": format!("law {}", u.law_name),
                    "contract": u.contract_name,
                    "contract_version": u.contract_version,
                    "reason": u.reason,
                })
            })
            .collect();

        return match format {
            OutputFormat::Json => {
                let payload = serde_json::json!({
                    "command": "prove",
                    "target": compiled.target_name,
                    "proof_source": "vpf",
                    "proof_file": pp.display().to_string(),
                    "vcl_version": vouch_kernel::VCL_VERSION,
                    "trusted_dependencies": [
                        format!("vouch-kernel ({})", vouch_kernel::VCL_VERSION),
                        "vouch-front + vouch-sir (source-to-SIR frontend)",
                        "vouch-lower (first-order SIR->VCL + source obligation lowering)",
                    ],
                    "certificates": certs,
                    "source_obligations": source_obligations_json,
                    "unsupported_obligations": unsupported_obligations_json,
                    "cert_out": cert_written,
                    "exit_code": 0,
                });
                CliOutcome {
                    exit_code: 0,
                    stdout: serde_json::to_string_pretty(&payload).unwrap() + "\n",
                    stderr: String::new(),
                }
            }
            OutputFormat::Text => {
                let mut out = String::new();
                use std::fmt::Write;
                let _ = writeln!(
                    &mut out,
                    "prove {} [{}] => UniversalProved ({} theorem(s))",
                    compiled.target_name,
                    vouch_kernel::VCL_VERSION,
                    certs.len()
                );
                for cert in &certs {
                    let ob_tag = cert
                        .obligation_id
                        .as_ref()
                        .map(|id| format!(" obligation={}", id.display_id()))
                        .unwrap_or_default();
                    let _ = writeln!(
                        &mut out,
                        "  theorem {} [{}]{}: {} [target_digest={}, proof_digest={}, rules: {}]",
                        cert.theorem_id,
                        cert.property_kind,
                        ob_tag,
                        cert.scope,
                        &cert.target_digest[..12],
                        &cert.proof_digest[..12],
                        cert.rules_used.join(", ")
                    );
                    let _ = writeln!(&mut out, "    proved: {}", cert.proved_proposition);
                    let _ = writeln!(&mut out, "    assumptions: {}", cert.assumptions.join("; "));
                }
                if let Some(co) = &cert_written {
                    let _ = writeln!(&mut out, "  certificate written: {co}");
                }
                CliOutcome {
                    exit_code: 0,
                    stdout: out,
                    stderr: String::new(),
                }
            }
        };
    }

    // Alethe 2.0 proof reconstruction path (`--alethe <file.alethe>` or `--solver cvc5`)
    let Some(target_name) = target else {
        let d = Diagnostic::new(
            DiagCode::E0001IoOrCli,
            "`prove --alethe` and `prove --solver` require `--target <fn>`",
            None,
        );
        return render_diagnostics(format, Some(&sm), &[d]);
    };
    let Some(target_fn_id) = vouch_proof::resolve_target_fn(&module, target_name) else {
        let d = Diagnostic::new(
            DiagCode::E0202UnknownSymbol,
            format!("unknown function or spec '{target_name}' for `prove`"),
            None,
        );
        return render_diagnostics(format, Some(&sm), &[d]);
    };
    let lowered_with_ob = match lower_function_env_with_obligations(&module, &sm, target_fn_id) {
        Ok(l) => l,
        Err(e) => {
            let d = Diagnostic::new(
                DiagCode::E0301KernelAdmission,
                format!("lowering failed: {e}"),
                Some(e.span()),
            );
            return render_diagnostics(format, Some(&sm), &[d]);
        }
    };
    let prefix_admitted = match admit_prefix_for_obligations(&lowered_with_ob.lowered.env) {
        Ok(a) => a,
        Err(ke) => {
            let d = Diagnostic::new(
                DiagCode::E0301KernelAdmission,
                format!("kernel admission failed: {ke}"),
                None,
            );
            return render_diagnostics(format, Some(&sm), &[d]);
        }
    };
    let ob =
        match vouch_alethe::resolve_obligation(&lowered_with_ob.obligations, obligation_selector) {
            Ok(ob) => ob,
            Err(e) => {
                let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };

    let mut smt2_written: Option<String> = None;
    let exported_smt2 = if emit_smt2.is_some() || solver.is_some() {
        match vouch_alethe::emit_obligation_smt2(&module, &prefix_admitted, ob) {
            Ok(s) => {
                if let Some(sp) = emit_smt2 {
                    if let Some(parent) = sp.parent()
                        && !parent.as_os_str().is_empty()
                        && let Err(e) = fs::create_dir_all(parent)
                    {
                        let d = Diagnostic::new(
                            DiagCode::E0001IoOrCli,
                            format!("failed to create directory '{}': {e}", parent.display()),
                            None,
                        );
                        return render_diagnostics(format, None, &[d]);
                    }
                    if let Err(e) = fs::write(sp, &s) {
                        let d = Diagnostic::new(
                            DiagCode::E0001IoOrCli,
                            format!("failed to write '{}': {e}", sp.display()),
                            None,
                        );
                        return render_diagnostics(format, None, &[d]);
                    }
                    smt2_written = Some(sp.display().to_string());
                }
                Some(s)
            }
            Err(e) if e.is_unknown() => {
                return render_unknown(format, "prove", target_name, &e.to_string());
            }
            Err(e) => {
                let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        }
    } else {
        None
    };

    let (alethe_src, proof_file_label) = if let Some(ap) = alethe_path {
        let s = match fs::read_to_string(ap) {
            Ok(s) => s,
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read Alethe proof file '{}': {e}", ap.display()),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        (s, ap.display().to_string())
    } else {
        let smt2 = exported_smt2.as_deref().unwrap_or("");
        let cmd = match solver.expect("validated solver mode") {
            ProveSolverChoice::Cvc5 => solver_cmd.unwrap_or("cvc5"),
        };
        let raw_alethe = match vouch_alethe::run_cvc5_alethe(smt2, cmd, solver_timeout_ms) {
            Ok(s) => s,
            Err(e) if e.is_unknown() => {
                return render_unknown(format, "prove", target_name, &e.to_string());
            }
            Err(e) => {
                let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        };
        if let Some(ep) = emit_alethe {
            if let Some(parent) = ep.parent()
                && !parent.as_os_str().is_empty()
                && let Err(e) = fs::create_dir_all(parent)
            {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to create directory '{}': {e}", parent.display()),
                    None,
                );
                return render_diagnostics(format, None, &[d]);
            }
            if let Err(e) = fs::write(ep, &raw_alethe) {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to write '{}': {e}", ep.display()),
                    None,
                );
                return render_diagnostics(format, None, &[d]);
            }
        }
        (raw_alethe, format!("solver:{cmd}"))
    };

    let (admitted, alethe_out) = match vouch_alethe::prove_alethe_for_unadmitted_env(
        &alethe_src,
        &module,
        &lowered_with_ob.lowered,
        &lowered_with_ob.obligations,
        ob,
        fuel,
    ) {
        Ok(res) => res,
        Err(e) if e.is_unknown() => {
            return render_unknown(format, "prove", target_name, &e.to_string());
        }
        Err(e) if e.is_binding_divergence() => {
            return render_divergence(format, &e.to_string());
        }
        Err(e) => {
            let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
            return render_diagnostics(format, Some(&sm), &[d]);
        }
    };

    for cert in &alethe_out.certs {
        if let Err(bind_err) = vouch_proof::verify_universal_cert_binding_with_source(
            cert,
            &admitted,
            &lowered_with_ob.obligations,
            lowered_with_ob.lowered.target_def,
            None,
            Some("alethe-reconstructed"),
        ) {
            return render_divergence(format, &bind_err);
        }
    }

    let mut cert_written: Option<String> = None;
    if let Some(co) = cert_out {
        if let Err(e) = vouch_proof::write_universal_certs(co, &alethe_out.certs) {
            let d = Diagnostic::new(DiagCode::E0001IoOrCli, e, None);
            return render_diagnostics(format, Some(&sm), &[d]);
        }
        cert_written = Some(co.display().to_string());
    }

    let empty_var_names = BTreeMap::new();
    let source_obligations_json: Vec<serde_json::Value> = lowered_with_ob
        .obligations
        .iter()
        .map(|o| {
            let ob_digest = compute_obligation_digest(&admitted, o);
            let covered = alethe_out.certs.iter().any(|c| {
                c.property_kind != PropertyKind::UserTheorem
                    && c.obligation_id.as_ref() == Some(&o.id)
                    && c.obligation_digest.as_deref() == Some(ob_digest.as_str())
            });
            serde_json::json!({
                "obligation_id": o.id.display_id(),
                "property": obligation_property_label(&o.id),
                "property_kind": o.id.property_kind,
                "obligation_digest": ob_digest,
                "goal": format_prop(&o.goal, &lowered_with_ob.lowered.env, &empty_var_names),
                "status": if covered { "UniversalProved" } else { "Pending" },
            })
        })
        .collect();

    match format {
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "command": "prove",
                "target": target_name,
                "proof_source": "alethe-reconstructed",
                "proof_file": proof_file_label,
                "obligation_id": ob.id.display_id(),
                "vcl_version": vouch_kernel::VCL_VERSION,
                "trusted_dependencies": [
                    format!("vouch-kernel ({})", vouch_kernel::VCL_VERSION),
                    "vouch-front + vouch-sir (source-to-SIR frontend)",
                    "vouch-lower (first-order SIR->VCL + source obligation lowering)",
                ],
                "alethe_steps_reconstructed": alethe_out.reconstructed.steps_reconstructed,
                "alethe_rules_used": alethe_out.reconstructed.alethe_rules_used,
                "smt2_out": smt2_written,
                "certificates": alethe_out.certs,
                "source_obligations": source_obligations_json,
                "cert_out": cert_written,
                "exit_code": 0,
            });
            CliOutcome {
                exit_code: 0,
                stdout: serde_json::to_string_pretty(&payload).unwrap() + "\n",
                stderr: String::new(),
            }
        }
        OutputFormat::Text => {
            let mut out = String::new();
            use std::fmt::Write;
            let _ = writeln!(
                &mut out,
                "prove {} [{} / alethe-reconstructed] => UniversalProved ({} theorem(s), {} Alethe steps)",
                target_name,
                vouch_kernel::VCL_VERSION,
                alethe_out.certs.len(),
                alethe_out.reconstructed.steps_reconstructed
            );
            for cert in &alethe_out.certs {
                let ob_tag = cert
                    .obligation_id
                    .as_ref()
                    .map(|id| format!(" obligation={}", id.display_id()))
                    .unwrap_or_default();
                let _ = writeln!(
                    &mut out,
                    "  theorem {} [{}]{}: {} [source=alethe-reconstructed, target_digest={}, proof_digest={}, rules: {}]",
                    cert.theorem_id,
                    cert.property_kind,
                    ob_tag,
                    cert.scope,
                    &cert.target_digest[..12],
                    &cert.proof_digest[..12],
                    cert.rules_used.join(", ")
                );
                let _ = writeln!(&mut out, "    proved: {}", cert.proved_proposition);
                let _ = writeln!(&mut out, "    assumptions: {}", cert.assumptions.join("; "));
            }
            if let Some(co) = &cert_written {
                let _ = writeln!(&mut out, "  certificate written: {co}");
            }
            CliOutcome {
                exit_code: 0,
                stdout: out,
                stderr: String::new(),
            }
        }
    }
}

#[inline(never)]
fn verify_codegen_vpf_file(
    format: OutputFormat,
    module: &SirModule,
    sm: &SourceMap,
    pp: &Path,
    fuel: u64,
    verified_defs: &mut BTreeSet<DefId>,
) -> Result<(), CliOutcome> {
    let vpf_src = match fs::read_to_string(pp) {
        Ok(s) => s,
        Err(e) => {
            let d = Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!("failed to read proof file '{}': {e}", pp.display()),
                None,
            );
            return Err(render_diagnostics(format, Some(sm), &[d]));
        }
    };
    let p_target_name = match vouch_proof::parse_vpf_target(&vpf_src) {
        Ok(t) => t,
        Err(e) => {
            let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
            return Err(render_diagnostics(format, Some(sm), &[d]));
        }
    };
    let Some(p_target_fn_id) = vouch_proof::resolve_target_fn(module, &p_target_name) else {
        let d = Diagnostic::new(
            DiagCode::E0301KernelAdmission,
            format!("proof target function '{p_target_name}' not found in module"),
            None,
        );
        return Err(render_diagnostics(format, Some(sm), &[d]));
    };
    let lowered_with_ob = match lower_function_env_with_obligations(module, sm, p_target_fn_id) {
        Ok(l) => l,
        Err(e) => {
            let d = Diagnostic::new(
                DiagCode::E0301KernelAdmission,
                format!("lowering failed: {e}"),
                Some(e.span()),
            );
            return Err(render_diagnostics(format, Some(sm), &[d]));
        }
    };
    let (admitted, certs, _) = match vouch_proof::prove_vpf_lowered(
        &vpf_src,
        module,
        &lowered_with_ob.lowered,
        &lowered_with_ob.obligations,
        fuel,
    ) {
        Ok(res) => res,
        Err(vouch_proof::ProveError::Kernel(KernelError::GoalBindingMismatch { reason })) => {
            return Err(render_divergence(format, &reason));
        }
        Err(e) => {
            let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
            return Err(render_diagnostics(format, Some(sm), &[d]));
        }
    };
    if certs.is_empty() {
        let d = Diagnostic::new(
            DiagCode::E0301KernelAdmission,
            format!(
                "proof file '{}' produced 0 universal certificates",
                pp.display()
            ),
            None,
        );
        return Err(render_diagnostics(format, Some(sm), &[d]));
    }
    for def in &lowered_with_ob.lowered.env.defs {
        if admitted.get(def.id).is_some() {
            verified_defs.insert(def.id);
        }
    }
    Ok(())
}

struct AletheCodegenGroup {
    target_name: String,
    entries: Vec<(PathBuf, Option<String>)>,
}

#[inline(never)]
fn verify_codegen_alethe_group(
    format: OutputFormat,
    module: &SirModule,
    sm: &SourceMap,
    fn_id: vouch_sir::SirFnId,
    group: &AletheCodegenGroup,
    fuel: u64,
    verified_defs: &mut BTreeSet<DefId>,
) -> Result<(), CliOutcome> {
    let tname = group.target_name.as_str();
    let entries = group.entries.as_slice();
    let lowered_with_ob = match lower_function_env_with_obligations(module, sm, fn_id) {
        Ok(l) => l,
        Err(e) => {
            let d = Diagnostic::new(
                DiagCode::E0301KernelAdmission,
                format!("lowering failed: {e}"),
                Some(e.span()),
            );
            return Err(render_diagnostics(format, Some(sm), &[d]));
        }
    };
    if entries.len() == 1 {
        let (ap, ob_sel) = &entries[0];
        let alethe_src = match fs::read_to_string(ap) {
            Ok(s) => s,
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("failed to read Alethe proof file '{}': {e}", ap.display()),
                    None,
                );
                return Err(render_diagnostics(format, Some(sm), &[d]));
            }
        };
        let ob =
            match vouch_alethe::resolve_obligation(&lowered_with_ob.obligations, ob_sel.as_deref())
            {
                Ok(ob) => ob,
                Err(e) => {
                    let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                    return Err(render_diagnostics(format, Some(sm), &[d]));
                }
            };
        let (admitted, _) = match vouch_alethe::prove_alethe_for_unadmitted_env(
            &alethe_src,
            module,
            &lowered_with_ob.lowered,
            &lowered_with_ob.obligations,
            ob,
            fuel,
        ) {
            Ok(res) => res,
            Err(e) if e.is_unknown() => {
                return Err(render_unknown(format, "codegen", tname, &e.to_string()));
            }
            Err(e) if e.is_binding_divergence() => {
                return Err(render_divergence(format, &e.to_string()));
            }
            Err(e) => {
                let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                return Err(render_diagnostics(format, Some(sm), &[d]));
            }
        };
        for def in &lowered_with_ob.lowered.env.defs {
            if admitted.get(def.id).is_some() {
                verified_defs.insert(def.id);
            }
        }
    } else {
        let prefix_admitted = match admit_prefix_for_obligations(&lowered_with_ob.lowered.env) {
            Ok(a) => a,
            Err(ke) => {
                let d = Diagnostic::new(
                    DiagCode::E0301KernelAdmission,
                    format!("kernel admission failed: {ke}"),
                    None,
                );
                return Err(render_diagnostics(format, Some(sm), &[d]));
            }
        };
        let mut merged_theorems = Vec::with_capacity(entries.len());
        for (ap, ob_sel) in entries {
            let alethe_src = match fs::read_to_string(ap) {
                Ok(s) => s,
                Err(e) => {
                    let d = Diagnostic::new(
                        DiagCode::E0001IoOrCli,
                        format!("failed to read Alethe proof file '{}': {e}", ap.display()),
                        None,
                    );
                    return Err(render_diagnostics(format, Some(sm), &[d]));
                }
            };
            let ob = match vouch_alethe::resolve_obligation(
                &lowered_with_ob.obligations,
                ob_sel.as_deref(),
            ) {
                Ok(ob) => ob,
                Err(e) => {
                    let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                    return Err(render_diagnostics(format, Some(sm), &[d]));
                }
            };
            let rec = match vouch_alethe::reconstruct_for_obligation(
                &alethe_src,
                module,
                &lowered_with_ob.lowered,
                &prefix_admitted,
                ob,
            ) {
                Ok(r) => r,
                Err(e) if e.is_unknown() => {
                    return Err(render_unknown(format, "codegen", tname, &e.to_string()));
                }
                Err(e) => {
                    let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
                    return Err(render_diagnostics(format, Some(sm), &[d]));
                }
            };
            merged_theorems.extend(rec.proof_module.theorems);
        }
        let merged_pm = ProofModule {
            module_name: format!("alethe::codegen::{tname}"),
            helper_defs: Vec::new(),
            lemmas: Vec::new(),
            theorems: merged_theorems,
        };
        let (admitted, _) = match admit_env_with_proof_module(
            &lowered_with_ob.lowered.env,
            &lowered_with_ob.obligations,
            &merged_pm,
            fuel,
            "alethe-reconstructed",
        ) {
            Ok(res) => res,
            Err(KernelError::GoalBindingMismatch { reason }) => {
                return Err(render_divergence(format, &reason));
            }
            Err(ke) => {
                let d = Diagnostic::new(
                    DiagCode::E0301KernelAdmission,
                    format!("kernel verification failed: {ke}"),
                    None,
                );
                return Err(render_diagnostics(format, Some(sm), &[d]));
            }
        };
        for def in &lowered_with_ob.lowered.env.defs {
            if admitted.get(def.id).is_some() {
                verified_defs.insert(def.id);
            }
        }
    }
    Ok(())
}

#[inline(never)]
fn verify_codegen_auto_checked_fn(
    format: OutputFormat,
    module: &SirModule,
    sm: &SourceMap,
    func: &SirFunction,
    verified_defs: &mut BTreeSet<DefId>,
) -> Result<(), CliOutcome> {
    let lowered_with_ob = match lower_function_env_with_obligations(module, sm, func.id) {
        Ok(l) => l,
        Err(e) => {
            let d = Diagnostic::new(
                DiagCode::E0301KernelAdmission,
                format!(
                    "cannot codegen '{}' with unproved `Checked::from_proved`: {e}",
                    func.name
                ),
                Some(e.span()),
            );
            return Err(render_diagnostics(format, Some(sm), &[d]));
        }
    };
    match admit_env(&lowered_with_ob.lowered.env) {
        Ok(adm) => {
            for def in &lowered_with_ob.lowered.env.defs {
                if adm.get(def.id).is_some() {
                    verified_defs.insert(def.id);
                }
            }
            Ok(())
        }
        Err(ke) => {
            let d = Diagnostic::new(
                DiagCode::E0301KernelAdmission,
                format!(
                    "refusing to codegen '{}' with unproved `Checked::from_proved` ({ke}); supply `--proof <file.vpf>` or `--alethe <file.alethe>`",
                    func.name
                ),
                Some(func.span),
            );
            Err(render_diagnostics(format, Some(sm), &[d]))
        }
    }
}

fn c11_codegen_error_diag(err: &C11CodegenError) -> Diagnostic {
    let code = match err {
        C11CodegenError::InvalidPrefix { .. } => DiagCode::E0001IoOrCli,
        _ => DiagCode::E0301KernelAdmission,
    };
    Diagnostic::new(code, err.to_string(), None)
}

#[allow(clippy::too_many_arguments)]
fn exec_codegen(
    format: OutputFormat,
    files: &[PathBuf],
    target: CodegenTarget,
    prefix: Option<&str>,
    rust_mode: Option<RustCodegenMode>,
    output_path: Option<&Path>,
    proof_paths: &[PathBuf],
    alethe_paths: &[PathBuf],
    proof_targets: &[String],
    obligations: &[String],
    fuel: u64,
) -> CliOutcome {
    if prefix.is_some() && target != CodegenTarget::C {
        let d = Diagnostic::new(
            DiagCode::E0001IoOrCli,
            "`codegen --prefix` is only supported with `--target c`",
            None,
        );
        return render_diagnostics(format, None, &[d]);
    }
    if rust_mode.is_some() && target != CodegenTarget::Rust {
        let d = Diagnostic::new(
            DiagCode::E0001IoOrCli,
            "`codegen --rust-mode` is only supported with `--target rust`",
            None,
        );
        return render_diagnostics(format, None, &[d]);
    }
    let effective_rust_mode = rust_mode.unwrap_or(RustCodegenMode::Crate);
    let effective_c_prefix = prefix.unwrap_or("vouch");
    if target == CodegenTarget::C
        && let Err(err) = validate_prefix(effective_c_prefix)
    {
        return render_diagnostics(format, None, &[c11_error_diag(&err)]);
    }

    if (!proof_targets.is_empty() || !obligations.is_empty()) && alethe_paths.is_empty() {
        let d = Diagnostic::new(
            DiagCode::E0001IoOrCli,
            "`codegen --proof-target` and `codegen --obligation` require `--alethe <file.alethe>`",
            None,
        );
        return render_diagnostics(format, None, &[d]);
    }
    if !proof_targets.is_empty()
        && proof_targets.len() != 1
        && proof_targets.len() != alethe_paths.len()
    {
        let d = Diagnostic::new(
            DiagCode::E0001IoOrCli,
            format!(
                "`codegen` received {} `--proof-target` value(s) for {} `--alethe` file(s); pass 1 target or match `--alethe` count",
                proof_targets.len(),
                alethe_paths.len()
            ),
            None,
        );
        return render_diagnostics(format, None, &[d]);
    }
    if !obligations.is_empty() && obligations.len() != alethe_paths.len() {
        let d = Diagnostic::new(
            DiagCode::E0001IoOrCli,
            format!(
                "`codegen` received {} `--obligation` value(s) for {} `--alethe` file(s); counts must match",
                obligations.len(),
                alethe_paths.len()
            ),
            None,
        );
        return render_diagnostics(format, None, &[d]);
    }

    let sources = match load_source_files(files) {
        Ok(s) => s,
        Err(d) => return render_diagnostics(format, None, &[d]),
    };
    let (sm, sir_res) = compile(&sources);
    let module = match sir_res {
        Ok(m) => m,
        Err(diags) => return render_diagnostics(format, Some(&sm), &diags),
    };

    // Fail-closed kernel admission gate for static `Checked::from_proved` sites BEFORE lowering
    // to VIR or writing any target output file.
    let mut verified_defs: BTreeSet<DefId> = BTreeSet::new();

    for pp in proof_paths {
        if let Err(outcome) =
            verify_codegen_vpf_file(format, &module, &sm, pp, fuel, &mut verified_defs)
        {
            return outcome;
        }
    }

    if !alethe_paths.is_empty() {
        let mut grouped_alethe: BTreeMap<vouch_sir::SirFnId, AletheCodegenGroup> = BTreeMap::new();
        for (idx, ap) in alethe_paths.iter().enumerate() {
            let ob_sel = obligations.get(idx).cloned();
            let resolved_target_name = if let Some(tname) = proof_targets
                .get(idx)
                .or_else(|| (proof_targets.len() == 1).then(|| &proof_targets[0]))
            {
                tname.clone()
            } else if let Some(sel) = &ob_sel
                && let Some(at_target) = sel.rsplit_once('@').map(|(_, rhs)| rhs)
                && vouch_proof::resolve_target_fn(&module, at_target).is_some()
            {
                at_target.to_string()
            } else {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    "`codegen --alethe` requires `--proof-target <fn>` (or `--alethe-target <fn>`)",
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            };
            let Some(fn_id) = vouch_proof::resolve_target_fn(&module, &resolved_target_name) else {
                let d = Diagnostic::new(
                    DiagCode::E0202UnknownSymbol,
                    format!(
                        "unknown function or spec '{resolved_target_name}' for `codegen --alethe`"
                    ),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            };
            grouped_alethe
                .entry(fn_id)
                .or_insert_with(|| AletheCodegenGroup {
                    target_name: resolved_target_name,
                    entries: Vec::new(),
                })
                .entries
                .push((ap.clone(), ob_sel));
        }

        for (fn_id, group) in &grouped_alethe {
            if let Err(outcome) = verify_codegen_alethe_group(
                format,
                &module,
                &sm,
                *fn_id,
                group,
                fuel,
                &mut verified_defs,
            ) {
                return outcome;
            }
        }
    }

    for func in &module.functions {
        if !fn_contains_checked_from_proved(func) {
            continue;
        }
        if verified_defs.contains(&DefId(func.id.0)) {
            continue;
        }
        if let Err(outcome) =
            verify_codegen_auto_checked_fn(format, &module, &sm, func, &mut verified_defs)
        {
            return outcome;
        }
    }

    let vir = match vouch_vir::lower_sir_to_vir(&module) {
        Ok(v) => v,
        Err(e) => {
            let d = Diagnostic::new(DiagCode::E0301KernelAdmission, e.to_string(), None);
            return render_diagnostics(format, Some(&sm), &[d]);
        }
    };

    let vir_digest = vir.digest();
    let fn_names: Vec<&str> = vir.functions.iter().map(|f| f.name.as_str()).collect();
    let wrapper_names: Vec<&str> = vir.wrappers.iter().map(|w| w.name.as_str()).collect();

    let (target_name, generated, boundary_target, wasm_out_path) = match target {
        CodegenTarget::Rust => {
            let emitted = match effective_rust_mode {
                RustCodegenMode::Crate => vouch_codegen_rust::emit_rust(&vir),
                RustCodegenMode::Module => vouch_codegen_rust::emit_rust_module(&vir),
            };
            ("rust", emitted, VirBackendTarget::Rust, None)
        }
        CodegenTarget::Wasm => {
            let wasm_rs = vouch_codegen_rust::emit_wasm_rust(&vir);
            let wants_wasm_bin = output_path
                .and_then(|p| p.extension())
                .and_then(|s| s.to_str())
                == Some("wasm");
            (
                "wasm",
                wasm_rs,
                VirBackendTarget::Wasm,
                wants_wasm_bin.then(|| output_path.unwrap()),
            )
        }
        CodegenTarget::C => {
            let c_out = match emit_c11_header(
                &vir,
                &C11CodegenOptions {
                    prefix: effective_c_prefix,
                },
            ) {
                Ok(out) => out,
                Err(err) => {
                    return render_diagnostics(format, Some(&sm), &[c11_codegen_error_diag(&err)]);
                }
            };
            ("c", c_out.header, VirBackendTarget::C11, None)
        }
    };
    let boundary = check_backend_boundary(&vir, boundary_target);

    let mut wasm_binary_info: Option<vouch_codegen_rust::WasmBinaryInspection> = None;
    if let Some(wasm_path) = wasm_out_path {
        if let Some(parent) = wasm_path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            let d = Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!("failed to create directory '{}': {e}", parent.display()),
                None,
            );
            return render_diagnostics(format, None, &[d]);
        }
        match vouch_codegen_rust::compile_wasm_cdylib(&generated, wasm_path, None) {
            Ok(info) => wasm_binary_info = Some(info),
            Err(e) => {
                let d = Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!(
                        "failed to compile WASM binary '{}': {e}",
                        wasm_path.display()
                    ),
                    None,
                );
                return render_diagnostics(format, Some(&sm), &[d]);
            }
        }
    } else if let Some(out_path) = output_path {
        if let Some(parent) = out_path.parent()
            && !parent.as_os_str().is_empty()
            && let Err(e) = fs::create_dir_all(parent)
        {
            let d = Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!("failed to create directory '{}': {e}", parent.display()),
                None,
            );
            return render_diagnostics(format, None, &[d]);
        }
        if let Err(e) = fs::write(out_path, &generated) {
            let d = Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!("failed to write '{}': {e}", out_path.display()),
                None,
            );
            return render_diagnostics(format, None, &[d]);
        }
    }

    match format {
        OutputFormat::Json => {
            let mut payload = serde_json::json!({
                "command": "codegen",
                "target": target_name,
                "output_path": output_path.map(|p| p.display().to_string()),
                "vir_version": vir.vir_version,
                "vir_digest": vir_digest,
                "functions": fn_names,
                "wrappers": wrapper_names,
                "execution_dependencies": boundary.execution_dependencies,
                "integer_representation_notes": boundary.integer_representation_notes,
                "exit_code": 0,
            });
            if let Some(obj) = payload.as_object_mut() {
                if target == CodegenTarget::Rust {
                    obj.insert(
                        "rust_mode".to_string(),
                        serde_json::json!(effective_rust_mode.as_str()),
                    );
                } else if target == CodegenTarget::Wasm {
                    obj.insert(
                        "wasm_exports".to_string(),
                        serde_json::to_value(&boundary.wasm_exports).unwrap(),
                    );
                    obj.insert(
                        "non_abi_items".to_string(),
                        serde_json::to_value(&boundary.non_abi_items).unwrap(),
                    );
                    if let Some(wb) = &wasm_binary_info {
                        obj.insert(
                            "wasm_binary".to_string(),
                            serde_json::json!({
                                "magic_ok": wb.magic_ok,
                                "version": wb.version,
                                "imports": wb.imports,
                                "exports": wb.exports,
                                "byte_len": wb.byte_len,
                            }),
                        );
                    }
                } else if target == CodegenTarget::C {
                    obj.insert(
                        "abi_version".to_string(),
                        serde_json::json!(C11_ABI_VERSION),
                    );
                    obj.insert("prefix".to_string(), serde_json::json!(effective_c_prefix));
                    obj.insert(
                        "non_abi_items".to_string(),
                        serde_json::to_value(&boundary.non_abi_items).unwrap(),
                    );
                }
                if output_path.is_none() {
                    obj.insert("source".to_string(), serde_json::json!(generated));
                }
            }
            CliOutcome {
                exit_code: 0,
                stdout: serde_json::to_string_pretty(&payload).unwrap() + "\n",
                stderr: String::new(),
            }
        }
        OutputFormat::Text => {
            let wrapper_suffix = if wrapper_names.is_empty() {
                String::new()
            } else {
                format!(", wrappers={}", wrapper_names.join(", "))
            };
            if let Some(out_path) = output_path {
                if target == CodegenTarget::C {
                    return CliOutcome {
                        exit_code: 0,
                        stdout: format!(
                            "codegen c => {} (abi={C11_ABI_VERSION}, vir={}, digest={}, prefix={effective_c_prefix}, functions={})\n",
                            out_path.display(),
                            vir.vir_version,
                            &vir_digest[..12],
                            fn_names.join(", ")
                        ),
                        stderr: String::new(),
                    };
                }
                let wasm_suffix = wasm_binary_info
                    .as_ref()
                    .map(|wb| {
                        format!(
                            ", wasm_bytes={}, imports={}, exports={:?}",
                            wb.byte_len,
                            wb.imports.len(),
                            wb.exports
                        )
                    })
                    .unwrap_or_default();
                CliOutcome {
                    exit_code: 0,
                    stdout: format!(
                        "codegen {target_name} => {} (vir={}, digest={}, functions={}{wrapper_suffix}{wasm_suffix})\n",
                        out_path.display(),
                        vir.vir_version,
                        &vir_digest[..12],
                        fn_names.join(", ")
                    ),
                    stderr: String::new(),
                }
            } else {
                CliOutcome {
                    exit_code: 0,
                    stdout: generated,
                    stderr: String::new(),
                }
            }
        }
    }
}

fn c11_error_diag(err: &C11ExportError) -> Diagnostic {
    let code = match err.kind() {
        C11ExportErrorKind::CliOrInput => DiagCode::E0001IoOrCli,
        C11ExportErrorKind::UnknownSymbol => DiagCode::E0202UnknownSymbol,
        C11ExportErrorKind::SignatureMismatch => DiagCode::E0206SignatureMismatch,
        C11ExportErrorKind::ExportRejected => DiagCode::E0301KernelAdmission,
    };
    Diagnostic::new(code, err.to_string(), None)
}

struct ExportInputsBundle {
    sm: SourceMap,
    module: SirModule,
    input_domain: Option<vouch_explore::InputDomainSpec>,
    sampling_profile: Option<vouch_explore::SamplingProfile>,
    corpus: Vec<CorpusCase>,
}

fn load_export_module_and_sources(
    format: OutputFormat,
    files: &[PathBuf],
    decisions_path: Option<&Path>,
) -> Result<(SourceMap, SirModule), CliOutcome> {
    let mut all_paths = files.to_vec();
    if let Some(dp) = decisions_path {
        all_paths.push(dp.to_path_buf());
    }
    let sources =
        load_source_files(&all_paths).map_err(|d| render_diagnostics(format, None, &[d]))?;
    let (sm, sir_res) = compile(&sources);
    match sir_res {
        Ok(m) => Ok((sm, m)),
        Err(diags) => Err(render_diagnostics(format, Some(&sm), &diags)),
    }
}

fn load_export_domains_and_corpus(
    format: OutputFormat,
    sm: SourceMap,
    module: SirModule,
    params: &[vouch_sir::SirParam],
    inline_input: Option<&str>,
    domain_file: Option<&Path>,
    corpus_path: Option<&Path>,
) -> Result<ExportInputsBundle, CliOutcome> {
    let loaded = if let Some(df) = domain_file {
        let raw = fs::read_to_string(df).map_err(|e| {
            let d = Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!("failed to read domain file '{}': {e}", df.display()),
                None,
            );
            render_diagnostics(format, Some(&sm), &[d])
        })?;
        load_toml_domains(&module, &raw, params, None)
            .map_err(|d| render_diagnostics(format, Some(&sm), &[d]))?
    } else {
        domain::LoadedDomains {
            input: None,
            output: None,
            sampling: None,
        }
    };

    let input_domain = if let Some(raw_in) = inline_input {
        Some(
            parse_inline_input_domain(raw_in, params)
                .map_err(|diag| render_diagnostics(format, Some(&sm), &[diag]))?,
        )
    } else {
        loaded.input
    };

    let corpus: Vec<CorpusCase> = if let Some(cp) = corpus_path {
        load_corpus(cp, &module).map_err(|e| {
            let d = Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!("failed to load corpus '{}': {e}", cp.display()),
                None,
            );
            render_diagnostics(format, Some(&sm), &[d])
        })?
    } else {
        Vec::new()
    };

    Ok(ExportInputsBundle {
        sm,
        module,
        input_domain,
        sampling_profile: loaded.sampling,
        corpus,
    })
}

fn write_cli_output_file(
    format: OutputFormat,
    out_path: &Path,
    content: &str,
) -> Result<(), CliOutcome> {
    if let Some(parent) = out_path.parent()
        && !parent.as_os_str().is_empty()
        && let Err(e) = fs::create_dir_all(parent)
    {
        let d = Diagnostic::new(
            DiagCode::E0001IoOrCli,
            format!("failed to create directory '{}': {e}", parent.display()),
            None,
        );
        return Err(render_diagnostics(format, None, &[d]));
    }
    if let Err(e) = fs::write(out_path, content) {
        let d = Diagnostic::new(
            DiagCode::E0001IoOrCli,
            format!("failed to write '{}': {e}", out_path.display()),
            None,
        );
        return Err(render_diagnostics(format, None, &[d]));
    }
    Ok(())
}

#[allow(clippy::too_many_arguments)]
fn exec_export_c(
    format: OutputFormat,
    files: &[PathBuf],
    target: &str,
    oracle: Option<&str>,
    prefix: &str,
    inline_input: Option<&str>,
    domain_file: Option<&Path>,
    decisions_path: Option<&Path>,
    corpus_path: Option<&Path>,
    no_sample: bool,
    max_inputs: u64,
    fuel: u64,
    output_path: Option<&Path>,
) -> CliOutcome {
    if let Err(err) = validate_prefix(prefix) {
        return render_diagnostics(format, None, &[c11_error_diag(&err)]);
    }

    let (sm, module) = match load_export_module_and_sources(format, files, decisions_path) {
        Ok(pair) => pair,
        Err(outcome) => return outcome,
    };

    let params = match resolve_target_signature(&module, target) {
        Ok(r) => r.params.to_vec(),
        Err(err) => return render_diagnostics(format, Some(&sm), &[c11_error_diag(&err)]),
    };

    let bundle = match load_export_domains_and_corpus(
        format,
        sm,
        module,
        &params,
        inline_input,
        domain_file,
        corpus_path,
    ) {
        Ok(b) => b,
        Err(outcome) => return outcome,
    };

    let exported = match export_c11_header(
        &bundle.module,
        &C11ExportOptions {
            target,
            oracle,
            prefix,
            input_domain: bundle.input_domain.as_ref(),
            sampling_profile: bundle.sampling_profile.as_ref(),
            corpus: &bundle.corpus,
            no_sample,
            max_inputs,
            fuel,
        },
    ) {
        Ok(out) => out,
        Err(err) => return render_diagnostics(format, Some(&bundle.sm), &[c11_error_diag(&err)]),
    };

    if let Some(out_path) = output_path
        && let Err(outcome) = write_cli_output_file(format, out_path, &exported.header)
    {
        return outcome;
    }

    match format {
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "command": "export-c",
                "abi_version": exported.abi_version,
                "sir_digest": exported.sir_digest,
                "target": exported.target,
                "oracle": exported.oracle,
                "prefix": exported.prefix,
                "case_counts": {
                    "decision_exact": exported.case_counts.decision_exact,
                    "decision_where": exported.case_counts.decision_where,
                    "sampled_oracle": exported.case_counts.sampled_oracle,
                    "corpus_regression": exported.case_counts.corpus_regression,
                    "total": exported.case_counts.total,
                },
                "output_path": output_path.map(|p| p.display().to_string()),
                "header": exported.header,
                "exit_code": 0,
            });
            CliOutcome {
                exit_code: 0,
                stdout: serde_json::to_string_pretty(&payload).unwrap() + "\n",
                stderr: String::new(),
            }
        }
        OutputFormat::Text => {
            if let Some(out_path) = output_path {
                CliOutcome {
                    exit_code: 0,
                    stdout: format!(
                        "export-c {} => {} (abi={}, digest={}, prefix={}, cases={} [exact={}, where={}, sampled={}, corpus={}])\n",
                        exported.target,
                        out_path.display(),
                        exported.abi_version,
                        &exported.sir_digest[..exported.sir_digest.len().min(12)],
                        exported.prefix,
                        exported.case_counts.total,
                        exported.case_counts.decision_exact,
                        exported.case_counts.decision_where,
                        exported.case_counts.sampled_oracle,
                        exported.case_counts.corpus_regression,
                    ),
                    stderr: String::new(),
                }
            } else {
                CliOutcome {
                    exit_code: 0,
                    stdout: exported.header,
                    stderr: String::new(),
                }
            }
        }
    }
}

#[allow(clippy::too_many_arguments)]
fn exec_export_rust(
    format: OutputFormat,
    files: &[PathBuf],
    target: &str,
    oracle: Option<&str>,
    inline_input: Option<&str>,
    domain_file: Option<&Path>,
    decisions_path: Option<&Path>,
    corpus_path: Option<&Path>,
    no_sample: bool,
    max_inputs: u64,
    fuel: u64,
    output_path: Option<&Path>,
) -> CliOutcome {
    let (sm, module) = match load_export_module_and_sources(format, files, decisions_path) {
        Ok(pair) => pair,
        Err(outcome) => return outcome,
    };

    let params = match resolve_rust_target_signature(&module, target) {
        Ok(r) => r.params.to_vec(),
        Err(err) => return render_diagnostics(format, Some(&sm), &[err.to_diagnostic()]),
    };

    let bundle = match load_export_domains_and_corpus(
        format,
        sm,
        module,
        &params,
        inline_input,
        domain_file,
        corpus_path,
    ) {
        Ok(b) => b,
        Err(outcome) => return outcome,
    };

    let exported = match export_rust_vectors(
        &bundle.module,
        &RustExportOptions {
            target,
            oracle,
            input_domain: bundle.input_domain.as_ref(),
            sampling_profile: bundle.sampling_profile.as_ref(),
            corpus: &bundle.corpus,
            no_sample,
            max_inputs,
            fuel,
        },
    ) {
        Ok(out) => out,
        Err(err) => return render_diagnostics(format, Some(&bundle.sm), &[err.to_diagnostic()]),
    };

    if let Some(out_path) = output_path
        && let Err(outcome) = write_cli_output_file(format, out_path, &exported.source)
    {
        return outcome;
    }

    match format {
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "command": "export-rust",
                "sir_digest": exported.sir_digest,
                "target": exported.target,
                "oracle": exported.oracle,
                "case_counts": {
                    "decision_exact": exported.case_counts.decision_exact,
                    "decision_where": exported.case_counts.decision_where,
                    "sampled_oracle": exported.case_counts.sampled_oracle,
                    "corpus_regression": exported.case_counts.corpus_regression,
                    "total": exported.case_counts.total,
                },
                "output_path": output_path.map(|p| p.display().to_string()),
                "source": exported.source,
                "exit_code": 0,
            });
            CliOutcome {
                exit_code: 0,
                stdout: serde_json::to_string_pretty(&payload).unwrap() + "\n",
                stderr: String::new(),
            }
        }
        OutputFormat::Text => {
            if let Some(out_path) = output_path {
                CliOutcome {
                    exit_code: 0,
                    stdout: format!(
                        "export-rust {} => {} (digest={}, cases={} [exact={}, where={}, sampled={}, corpus={}])\n",
                        exported.target,
                        out_path.display(),
                        &exported.sir_digest[..exported.sir_digest.len().min(12)],
                        exported.case_counts.total,
                        exported.case_counts.decision_exact,
                        exported.case_counts.decision_where,
                        exported.case_counts.sampled_oracle,
                        exported.case_counts.corpus_regression,
                    ),
                    stderr: String::new(),
                }
            } else {
                CliOutcome {
                    exit_code: 0,
                    stdout: exported.source,
                    stderr: String::new(),
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    static CLI_UNIT_SEQ: AtomicU64 = AtomicU64::new(0);

    #[test]
    fn codegen_rust_mode_crate_module_and_fail_closed_non_rust() {
        let id = CLI_UNIT_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vouch_cli_rust_mode_unit_{}_{}",
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();

        let src_path = dir.join("sample.vch");
        fs::write(
            &src_path,
            "pub total fn id_bool(x: bool) -> bool {\n    x\n}\n",
        )
        .unwrap();
        let src_s = src_path.to_string_lossy().into_owned();

        // Default (`crate`) and explicit `--rust-mode crate` emit `#![no_std]` and `extern crate alloc;`.
        let out_default = run_from_iter([
            "vouch", "--format", "json", "codegen", &src_s, "--target", "rust",
        ]);
        assert_eq!(out_default.exit_code, 0, "{}", out_default.stderr);
        let j_default: serde_json::Value = serde_json::from_str(&out_default.stdout).unwrap();
        assert_eq!(j_default["rust_mode"], "crate");
        let default_src = j_default["source"].as_str().unwrap();
        assert!(default_src.contains("#![no_std]"));
        assert!(default_src.contains("extern crate alloc;"));

        let out_crate = run_from_iter([
            "vouch",
            "--format",
            "json",
            "codegen",
            &src_s,
            "--target",
            "rust",
            "--rust-mode",
            "crate",
        ]);
        assert_eq!(out_crate.exit_code, 0, "{}", out_crate.stderr);
        let j_crate: serde_json::Value = serde_json::from_str(&out_crate.stdout).unwrap();
        assert_eq!(j_crate["rust_mode"], "crate");
        assert_eq!(j_crate["source"].as_str().unwrap(), default_src);

        // `--rust-mode module` omits crate-root `#![no_std]` and `extern crate alloc;`.
        let mod_out_path = dir.join("sample_mod.rs");
        let mod_out_s = mod_out_path.to_string_lossy().into_owned();
        let out_mod = run_from_iter([
            "vouch",
            "--format",
            "json",
            "codegen",
            &src_s,
            "--target",
            "rust",
            "--rust-mode",
            "module",
            "-o",
            &mod_out_s,
        ]);
        assert_eq!(out_mod.exit_code, 0, "{}", out_mod.stderr);
        let j_mod: serde_json::Value = serde_json::from_str(&out_mod.stdout).unwrap();
        assert_eq!(j_mod["rust_mode"], "module");
        let mod_src = fs::read_to_string(&mod_out_path).unwrap();
        assert!(mod_src.starts_with("#![forbid(unsafe_code)]\n"));
        assert!(mod_src.contains("clippy::all"));
        assert!(!mod_src.contains("#![no_std]"));
        assert!(!mod_src.contains("extern crate alloc;"));

        // Passing `--rust-mode` with `--target wasm` or `--target c` fails closed (exit 2, E0001, no `-o` written).
        for (bad_target, mode_val) in [
            ("wasm", "module"),
            ("wasm", "crate"),
            ("c", "module"),
            ("c", "crate"),
        ] {
            let forbidden_path = dir.join(format!("forbidden_{bad_target}_{mode_val}.out"));
            let forbidden_s = forbidden_path.to_string_lossy().into_owned();
            let out_bad = run_from_iter([
                "vouch",
                "--format",
                "json",
                "codegen",
                &src_s,
                "--target",
                bad_target,
                "--rust-mode",
                mode_val,
                "-o",
                &forbidden_s,
            ]);
            assert_eq!(
                out_bad.exit_code, 2,
                "expected exit 2 for --target {bad_target} --rust-mode {mode_val}: {}",
                out_bad.stdout
            );
            let j_bad: serde_json::Value = serde_json::from_str(&out_bad.stdout).unwrap();
            assert_eq!(j_bad["diagnostics"][0]["code"], "E0001");
            assert!(
                !forbidden_path.exists(),
                "failed codegen must never create output file"
            );
        }

        let _ = fs::remove_dir_all(&dir);
    }
}
