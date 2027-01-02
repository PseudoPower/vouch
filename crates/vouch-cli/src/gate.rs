//! Property-level release gates (`vouch.toml`) and certificate lockfile (`vouch.certs.lock`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;
use std::fs;
use std::path::{Component, Path, PathBuf};

use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use vouch_explore::{
    CheckFinding, CheckReport, CorpusCase, InputDomainSpec, SamplingProfile, SearchBudget,
    SirValue, check_candidate_with_corpus, evaluate_candidate_via, evaluate_expr_with_locals,
    evaluate_function, load_corpus,
};
use vouch_front::ast::{ItemAst, TypeAst, ValType};
use vouch_front::parse_source;
use vouch_front::sema::{
    CallTarget, ContractId, FnId, FnRole, TypedContainerOp, TypedExpr, TypedExprKind, TypedPattern,
    TypedStmt,
};
use vouch_front::span::{DiagCode, Diagnostic, FileId, SourceLocation, SourceMap, Span};
use vouch_kernel::{
    AdmittedEnv, DefId, KernelError, ObligationId, ProofModule, ProofObligation, PropertyKind,
    UniversalCertificate, VCL_VERSION, VclValue, admit_env, admit_env_with_proof_module,
    admit_prefix_for_obligations, check_eval_eq, check_eval_pred, compute_obligation_digest,
};
use vouch_lower::{
    LowerError, LoweredDecisionGoal, LoweredTargetWithObligations, lower_decision_goal_any,
    lower_function_env_with_obligations,
};
use vouch_sir::{DecisionCase, DecisionExpect, SirFunction, SirModule, compile};

use crate::domain::load_toml_domains;
use crate::{CliOutcome, OutputFormat, sir_to_vcl_val_in_module, verify_certificate_binding};
use vouch_self_core::gate_policy as self_gate_policy;

pub const CERTS_LOCK_SCHEMA: &str = "vouch-certs-lock-v1";

/// Built-in VCL trusted-computing-base lowering assumptions emitted by `vouch-kernel`.
/// Any assumption string outside this set is treated as an external assumption that
/// MUST appear in `[assumptions].allowed`.
const BUILTIN_KERNEL_TCB_ASSUMPTIONS: &[&str] = &[
    "SIR-to-VCL lowering faithfully preserves source program semantics",
    "Frontend and SIR-to-VCL lowering faithfully translate source contract/law obligation into VCL goal",
];

/// Options controlling `vouch gate` execution.
#[derive(Debug, Clone)]
pub struct GateOptions {
    pub config_path: PathBuf,
    pub no_cache: bool,
    pub write_lock: bool,
    pub lockfile_override: Option<PathBuf>,
    pub fuel: u64,
}

impl Default for GateOptions {
    fn default() -> Self {
        Self {
            config_path: PathBuf::from("vouch.toml"),
            no_cache: false,
            write_lock: false,
            lockfile_override: None,
            fuel: 20_000,
        }
    }
}

/// Non-hierarchical observed evidence classification for a gated property.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum EvidenceKind {
    Proved,
    ProvedClosed,
    RuntimeCheckedProvedChecker,
    RuntimeCheckedAdapterOk,
    RuntimeCheckedUnproved,
    BoundedVerified,
    Tested,
    Falsified,
    Unknown,
}

impl EvidenceKind {
    fn to_self_core(self) -> self_gate_policy::EvidenceKind {
        match self {
            EvidenceKind::Proved => self_gate_policy::EvidenceKind::Proved,
            EvidenceKind::ProvedClosed => self_gate_policy::EvidenceKind::ProvedClosed,
            EvidenceKind::RuntimeCheckedProvedChecker => {
                self_gate_policy::EvidenceKind::RuntimeCheckedProvedChecker
            }
            EvidenceKind::RuntimeCheckedAdapterOk => {
                self_gate_policy::EvidenceKind::RuntimeCheckedAdapterOk
            }
            EvidenceKind::RuntimeCheckedUnproved => {
                self_gate_policy::EvidenceKind::RuntimeCheckedUnproved
            }
            EvidenceKind::BoundedVerified => self_gate_policy::EvidenceKind::BoundedVerified,
            EvidenceKind::Tested => self_gate_policy::EvidenceKind::Tested,
            EvidenceKind::Falsified => self_gate_policy::EvidenceKind::Falsified,
            EvidenceKind::Unknown => self_gate_policy::EvidenceKind::Unknown,
        }
    }
}

impl fmt::Display for EvidenceKind {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            EvidenceKind::Proved => "Proved",
            EvidenceKind::ProvedClosed => "ProvedClosed",
            EvidenceKind::RuntimeCheckedProvedChecker => "RuntimeCheckedProvedChecker",
            EvidenceKind::RuntimeCheckedAdapterOk => "RuntimeCheckedAdapterOk",
            EvidenceKind::RuntimeCheckedUnproved => "RuntimeCheckedUnproved",
            EvidenceKind::BoundedVerified => "BoundedVerified",
            EvidenceKind::Tested => "Tested",
            EvidenceKind::Falsified => "Falsified",
            EvidenceKind::Unknown => "Unknown",
        };
        f.write_str(s)
    }
}

/// Explicit non-hierarchical evidence kinds accepted in `[[gates]].allow_evidence`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum AllowEvidence {
    Proved,
    ProvedClosed,
    RuntimeCheckedProvedChecker,
    RuntimeCheckedAdapterOk,
    RuntimeCheckedUnproved,
    BoundedVerified,
    Tested,
    UnknownAllowed,
}

impl AllowEvidence {
    fn to_self_core(self) -> self_gate_policy::AllowEvidence {
        match self {
            AllowEvidence::Proved => self_gate_policy::AllowEvidence::Proved,
            AllowEvidence::ProvedClosed => self_gate_policy::AllowEvidence::ProvedClosed,
            AllowEvidence::RuntimeCheckedProvedChecker => {
                self_gate_policy::AllowEvidence::RuntimeCheckedProvedChecker
            }
            AllowEvidence::RuntimeCheckedAdapterOk => {
                self_gate_policy::AllowEvidence::RuntimeCheckedAdapterOk
            }
            AllowEvidence::RuntimeCheckedUnproved => {
                self_gate_policy::AllowEvidence::RuntimeCheckedUnproved
            }
            AllowEvidence::BoundedVerified => self_gate_policy::AllowEvidence::BoundedVerified,
            AllowEvidence::Tested => self_gate_policy::AllowEvidence::Tested,
            AllowEvidence::UnknownAllowed => self_gate_policy::AllowEvidence::UnknownAllowed,
        }
    }

    #[allow(dead_code)]
    fn matches(self, observed: EvidenceKind) -> bool {
        self_gate_policy::allow_matches(&self.to_self_core(), &observed.to_self_core())
    }
}

impl fmt::Display for AllowEvidence {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            AllowEvidence::Proved => "Proved",
            AllowEvidence::ProvedClosed => "ProvedClosed",
            AllowEvidence::RuntimeCheckedProvedChecker => "RuntimeCheckedProvedChecker",
            AllowEvidence::RuntimeCheckedAdapterOk => "RuntimeCheckedAdapterOk",
            AllowEvidence::RuntimeCheckedUnproved => "RuntimeCheckedUnproved",
            AllowEvidence::BoundedVerified => "BoundedVerified",
            AllowEvidence::Tested => "Tested",
            AllowEvidence::UnknownAllowed => "UnknownAllowed",
        };
        f.write_str(s)
    }
}

/// Parsed `vouch.toml` project gate configuration.
#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct VouchTomlConfig {
    pub project: ProjectConfig,
    #[serde(default)]
    pub layout: Option<LayoutConfig>,
    #[serde(default)]
    pub assumptions: AssumptionsConfig,
    #[serde(default)]
    pub proofs: Vec<ProofDeclConfig>,
    #[serde(default)]
    pub gates: Vec<GateDeclConfig>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(untagged)]
pub enum OneOrManyPaths {
    One(PathBuf),
    Many(Vec<PathBuf>),
}

impl OneOrManyPaths {
    fn as_slice(&self) -> &[PathBuf] {
        match self {
            OneOrManyPaths::One(p) => std::slice::from_ref(p),
            OneOrManyPaths::Many(ps) => ps.as_slice(),
        }
    }
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProjectConfig {
    #[serde(default)]
    pub name: Option<String>,
    pub files: Vec<PathBuf>,
    #[serde(default)]
    pub decisions: Option<OneOrManyPaths>,
    #[serde(default)]
    pub domain: Option<PathBuf>,
    #[serde(default)]
    pub corpus: Option<PathBuf>,
    #[serde(default)]
    pub certs_lock: Option<PathBuf>,
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LayoutConfig {
    #[serde(default)]
    pub specs: Vec<PathBuf>,
    #[serde(default)]
    pub witnesses: Vec<PathBuf>,
    #[serde(default)]
    pub src: Vec<PathBuf>,
    #[serde(default)]
    pub proofs: Vec<PathBuf>,
}

#[derive(Debug, Clone, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AssumptionsConfig {
    #[serde(default)]
    pub allowed: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum ProofKindConfig {
    Vpf,
    Alethe,
}

impl ProofKindConfig {
    fn as_str(self) -> &'static str {
        match self {
            ProofKindConfig::Vpf => "vpf",
            ProofKindConfig::Alethe => "alethe",
        }
    }
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ProofDeclConfig {
    pub kind: ProofKindConfig,
    pub path: PathBuf,
    #[serde(default)]
    pub target: Option<String>,
    #[serde(default)]
    pub obligation: Option<String>,
    #[serde(default)]
    pub cert: Option<PathBuf>,
}

fn default_true() -> bool {
    true
}

#[derive(Debug, Clone, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GateDeclConfig {
    pub target: String,
    pub property: String,
    pub allow_evidence: Vec<AllowEvidence>,
    #[serde(default = "default_true")]
    pub required: bool,
}

/// One certificate lockfile entry bound to source, proof, cert, and kernel digests.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CertLockEntry {
    pub kind: String,
    pub proof_path: String,
    pub proof_sha256: String,
    #[serde(default)]
    pub cert_path: Option<String>,
    #[serde(default)]
    pub cert_sha256: Option<String>,
    pub vcl_version: String,
    pub theorem_id: String,
    pub property_kind: String,
    #[serde(default)]
    pub obligation_id: Option<String>,
    #[serde(default)]
    pub obligation_digest: Option<String>,
    pub target_name: String,
    #[serde(default)]
    pub target_version: Option<String>,
    pub target_digest: String,
    pub env_digest: String,
    pub proof_digest: String,
    pub proved_proposition: String,
    #[serde(default)]
    pub proof_source: Option<String>,
    #[serde(default)]
    pub assumptions: Vec<String>,
}

/// Serialized `vouch.certs.lock` TOML document (`schema = "vouch-certs-lock-v1"`).
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct CertsLockFile {
    pub schema: String,
    pub vcl_version: String,
    #[serde(default)]
    pub entries: Vec<CertLockEntry>,
}

/// §4.2 static one-way layout dependency violation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LayoutViolation {
    pub from_layer: String,
    pub from_item: String,
    pub from_file: String,
    pub to_layer: String,
    pub to_item: String,
    pub to_file: String,
    pub message: String,
}

#[derive(Debug, Clone, Serialize)]
pub struct ProofReplayReport {
    pub kind: String,
    pub path: String,
    pub proof_sha256: String,
    pub cert_path: Option<String>,
    pub cert_sha256: Option<String>,
    pub status: String,
    pub target: Option<String>,
    pub certificates: usize,
    pub external_assumptions: Vec<String>,
    pub tcb_assumptions: Vec<String>,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub reason: Option<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct GateResult {
    pub target: String,
    pub property: String,
    pub required: bool,
    pub allow_evidence: Vec<AllowEvidence>,
    pub primary_evidence: EvidenceKind,
    pub observed_evidence: Vec<EvidenceKind>,
    pub satisfied: bool,
    pub target_admitted: bool,
    pub detail: String,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    pub dependencies: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct TargetSummary {
    pub target: String,
    pub admitted: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    pub admission_note: Option<String>,
    pub corpus_replayed: u64,
    pub corpus_falsified: bool,
    pub decisions_checked: u64,
    pub bounded_domain_checked: bool,
    pub has_verify_policy: bool,
    pub has_via: bool,
    pub unproved_obligations: Vec<String>,
    pub unsupported_obligations: Vec<String>,
}

#[derive(Debug, Clone, Serialize)]
pub struct GateReport {
    pub command: &'static str,
    pub project: String,
    pub config_path: String,
    pub vcl_version: &'static str,
    pub no_cache: bool,
    pub write_lock: bool,
    pub lockfile_path: String,
    pub lockfile_status: String,
    pub status: String,
    pub layout_checked: bool,
    pub layout_violations: Vec<LayoutViolation>,
    pub disallowed_assumptions: Vec<String>,
    pub proofs: Vec<ProofReplayReport>,
    pub targets: Vec<TargetSummary>,
    pub gates: Vec<GateResult>,
    pub exit_code: i32,
}

/// Execute property-level release gates from `opts.config_path` (`vouch.toml`),
/// validating `[layout]`, `[assumptions]`, `[[proofs]]`, `vouch.certs.lock`, and `[[gates]]`.
pub fn exec_gate(format: OutputFormat, opts: &GateOptions) -> CliOutcome {
    let opts_owned = opts.clone();
    match std::thread::Builder::new()
        .name("vouch-gate".to_string())
        .stack_size(16 * 1024 * 1024)
        .spawn(move || exec_gate_inner(format, &opts_owned))
    {
        Ok(handle) => match handle.join() {
            Ok(outcome) => outcome,
            Err(payload) => std::panic::resume_unwind(payload),
        },
        Err(_) => exec_gate_inner(format, opts),
    }
}

fn exec_gate_inner(format: OutputFormat, opts: &GateOptions) -> CliOutcome {
    let raw_toml = match fs::read_to_string(&opts.config_path) {
        Ok(s) => s,
        Err(e) => {
            return render_gate_diag(
                format,
                None,
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!(
                        "failed to read gate config '{}': {e}",
                        opts.config_path.display()
                    ),
                    None,
                )],
            );
        }
    };

    let config: VouchTomlConfig = match toml::from_str(&raw_toml) {
        Ok(c) => c,
        Err(e) => {
            return render_gate_diag(
                format,
                None,
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!("invalid gate config '{}': {e}", opts.config_path.display()),
                    None,
                )],
            );
        }
    };

    if config.project.files.is_empty() {
        return render_gate_diag(
            format,
            None,
            &[Diagnostic::new(
                DiagCode::E0001IoOrCli,
                "`[project].files` in `vouch.toml` must contain at least one `.vch` file",
                None,
            )],
        );
    }

    let config_dir = opts
        .config_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));

    let project_name = config.project.name.clone().unwrap_or_else(|| {
        config_dir
            .file_name()
            .and_then(|s| s.to_str())
            .unwrap_or("vouch-project")
            .to_string()
    });

    let mut source_inputs: Vec<PathBuf> = config
        .project
        .files
        .iter()
        .map(|p| resolve_from_dir(config_dir, p))
        .collect();
    if let Some(decs) = &config.project.decisions {
        for dp in decs.as_slice() {
            source_inputs.push(resolve_from_dir(config_dir, dp));
        }
    }

    let sources = match load_sources_dedup(&source_inputs) {
        Ok(s) => s,
        Err(d) => return render_gate_diag(format, None, &[d]),
    };

    let (sm, sir_res) = compile(&sources);
    let module = match sir_res {
        Ok(m) => m,
        Err(diags) => return render_gate_diag(format, Some(&sm), &diags),
    };

    // §4.2 Static one-way dependency check when `[layout]` is configured.
    let (layout_checked, layout_violations) = if let Some(layout) = &config.layout {
        match audit_layout(config_dir, layout, &sources, &sm, &module) {
            Ok(violations) => (true, violations),
            Err(d) => return render_gate_diag(format, Some(&sm), &[d]),
        }
    } else {
        (false, Vec::new())
    };

    if !layout_violations.is_empty() {
        return render_layout_failure(format, &project_name, &opts.config_path, &layout_violations);
    }

    // Replay ALL configured `[[proofs]]` from source through `vouch-kernel` (never trusting
    // lockfiles or cached `.vcert`s to grant `Proved`).
    let replay_out = match replay_and_verify_proofs(config_dir, &config, &module, &sm, opts.fuel) {
        Ok(out) => out,
        Err(outcome) => return render_early_error(format, Some(&sm), outcome),
    };

    let lock_path = opts.lockfile_override.clone().unwrap_or_else(|| {
        let rel = config
            .project
            .certs_lock
            .as_deref()
            .unwrap_or_else(|| Path::new("vouch.certs.lock"));
        resolve_from_dir(config_dir, rel)
    });

    // Check `[assumptions]` allowlist against every produced certificate.
    let mut disallowed_assumptions: Vec<String> = Vec::new();
    let mut disallowed_seen = BTreeSet::new();
    for pr in &replay_out.proof_reports {
        for ext in &pr.external_assumptions {
            if !config.assumptions.allowed.iter().any(|a| a == ext)
                && disallowed_seen.insert(ext.clone())
            {
                disallowed_assumptions.push(ext.clone());
            }
        }
    }

    let any_proof_unknown = replay_out
        .proof_reports
        .iter()
        .any(|p| p.status == "Unknown");

    // Verify or write `vouch.certs.lock`.
    let lockfile_status = if opts.write_lock {
        if any_proof_unknown || !disallowed_assumptions.is_empty() {
            "RefusedWrite".to_string()
        } else {
            let lock_doc = CertsLockFile {
                schema: CERTS_LOCK_SCHEMA.to_string(),
                vcl_version: VCL_VERSION.to_string(),
                entries: replay_out.lock_entries.clone(),
            };
            let lock_toml = match toml::to_string_pretty(&lock_doc) {
                Ok(s) => format!("{s}\n"),
                Err(e) => {
                    return render_gate_diag(
                        format,
                        Some(&sm),
                        &[Diagnostic::new(
                            DiagCode::E0001IoOrCli,
                            format!("failed to serialize lockfile: {e}"),
                            None,
                        )],
                    );
                }
            };
            if let Err(e) = atomic_write_file(&lock_path, &lock_toml) {
                return render_gate_diag(
                    format,
                    Some(&sm),
                    &[Diagnostic::new(DiagCode::E0001IoOrCli, e, None)],
                );
            }
            "Written".to_string()
        }
    } else if lock_path.exists() {
        if let Err(reason) =
            verify_lockfile_exact(&lock_path, &replay_out.lock_entries, any_proof_unknown)
        {
            return render_gate_divergence(format, &reason);
        }
        if opts.no_cache {
            "VerifiedNoCacheReplay".to_string()
        } else {
            "Verified".to_string()
        }
    } else if opts.no_cache {
        "NotPresentNoCache".to_string()
    } else {
        "NotPresent".to_string()
    };

    // Load optional `[project].corpus` and `[project].domain` raw text.
    let corpus_cases: Vec<CorpusCase> = if let Some(cp_rel) = &config.project.corpus {
        let cp = resolve_from_dir(config_dir, cp_rel);
        match load_corpus(&cp, &module) {
            Ok(cs) => cs,
            Err(e) => {
                return render_gate_diag(
                    format,
                    Some(&sm),
                    &[Diagnostic::new(
                        DiagCode::E0001IoOrCli,
                        format!("failed to load corpus '{}': {e}", cp.display()),
                        None,
                    )],
                );
            }
        }
    } else {
        Vec::new()
    };

    let domain_raw_opt: Option<(PathBuf, String)> = if let Some(dp_rel) = &config.project.domain {
        let dp = resolve_from_dir(config_dir, dp_rel);
        match fs::read_to_string(&dp) {
            Ok(s) => Some((dp, s)),
            Err(e) => {
                return render_gate_diag(
                    format,
                    Some(&sm),
                    &[Diagnostic::new(
                        DiagCode::E0001IoOrCli,
                        format!("failed to read domain file '{}': {e}", dp.display()),
                        None,
                    )],
                );
            }
        }
    } else {
        None
    };

    // Collect distinct target names referenced by `[[gates]]` (preserving order).
    let mut target_names: Vec<String> = Vec::new();
    let mut target_seen = BTreeSet::new();
    for g in &config.gates {
        if target_seen.insert(g.target.clone()) {
            target_names.push(g.target.clone());
        }
    }

    // Build per-target evidence states.
    let mut target_states: BTreeMap<String, TargetEvalState> = BTreeMap::new();
    let mut domain_matched_any_target = false;
    let mut first_domain_err: Option<Diagnostic> = None;

    for tname in &target_names {
        let eval_res = evaluate_target_state(
            tname,
            &module,
            &sm,
            &replay_out,
            &corpus_cases,
            domain_raw_opt.as_ref().map(|(_, s)| s.as_str()),
            &mut domain_matched_any_target,
            &mut first_domain_err,
            opts.fuel,
        );
        match eval_res {
            Ok(st) => {
                target_states.insert(tname.clone(), st);
            }
            Err(early) => return render_early_error(format, Some(&sm), early),
        }
    }

    if let Some((_, _)) = &domain_raw_opt
        && !target_names.is_empty()
        && !domain_matched_any_target
        && let Some(d) = first_domain_err
    {
        return render_gate_diag(format, Some(&sm), &[d]);
    }

    // Evaluate every `[[gates]]` entry strictly non-hierarchically.
    let mut gate_results: Vec<GateResult> = Vec::with_capacity(config.gates.len());
    let mut any_required_failed = false;
    let mut any_falsified_target = false;

    for gate in &config.gates {
        if gate.allow_evidence.is_empty() {
            return render_gate_diag(
                format,
                Some(&sm),
                &[Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!(
                        "gate for target '{}' property '{}' has empty `allow_evidence`",
                        gate.target, gate.property
                    ),
                    None,
                )],
            );
        }
        let state = &target_states[&gate.target];
        if state.globally_blocked_by_falsified {
            any_falsified_target = true;
        }
        let res = match evaluate_gate_rule(gate, state, &module) {
            Ok(r) => r,
            Err(d) => return render_gate_diag(format, Some(&sm), &[d]),
        };
        if !res.satisfied && (gate.required || state.globally_blocked_by_falsified) {
            any_required_failed = true;
        }
        gate_results.push(res);
    }

    let targets_summary: Vec<TargetSummary> = target_names
        .iter()
        .map(|name| target_states[name].to_summary())
        .collect();

    let failed = any_required_failed
        || any_falsified_target
        || !disallowed_assumptions.is_empty()
        || (opts.write_lock && any_proof_unknown);
    let exit_code = if failed { 1 } else { 0 };
    let status = if failed {
        "GateFailed".to_string()
    } else {
        "GatePassed".to_string()
    };

    let report = GateReport {
        command: "gate",
        project: project_name,
        config_path: opts.config_path.display().to_string(),
        vcl_version: VCL_VERSION,
        no_cache: opts.no_cache,
        write_lock: opts.write_lock,
        lockfile_path: lock_path.display().to_string(),
        lockfile_status,
        status,
        layout_checked,
        layout_violations,
        disallowed_assumptions,
        proofs: replay_out.proof_reports,
        targets: targets_summary,
        gates: gate_results,
        exit_code,
    };

    render_gate_report(format, &report)
}

/// Validate `cert.assumptions` against `allowed`, treating only VCL's built-in kernel
/// lowering statements as non-external TCB assumptions. Returns `(tcb, external_all, disallowed)`.
pub fn classify_cert_assumptions(
    cert: &UniversalCertificate,
    allowed: &[String],
) -> (Vec<String>, Vec<String>, Vec<String>) {
    let mut tcb = Vec::new();
    let mut external = Vec::new();
    let mut disallowed = Vec::new();
    for a in &cert.assumptions {
        if BUILTIN_KERNEL_TCB_ASSUMPTIONS.contains(&a.as_str()) {
            tcb.push(a.clone());
        } else {
            external.push(a.clone());
            if !allowed.iter().any(|al| al == a) {
                disallowed.push(a.clone());
            }
        }
    }
    (tcb, external, disallowed)
}

// ============================================================================
// Path, Source, & Lockfile Helpers
// ============================================================================

fn resolve_from_dir(base: &Path, rel: &Path) -> PathBuf {
    if rel.is_absolute() {
        rel.to_path_buf()
    } else {
        base.join(rel)
    }
}

fn normalize_lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push(comp);
                }
            }
            other => out.push(other),
        }
    }
    out
}

fn normalize_rel_path(base_dir: &Path, target: &Path) -> String {
    let norm_base = fs::canonicalize(base_dir).unwrap_or_else(|_| normalize_lexical(base_dir));
    let norm_target = fs::canonicalize(target).unwrap_or_else(|_| normalize_lexical(target));
    let rel = norm_target
        .strip_prefix(&norm_base)
        .unwrap_or_else(|_| target.strip_prefix(base_dir).unwrap_or(target));
    let cleaned = normalize_lexical(rel);
    cleaned
        .components()
        .map(|c| c.as_os_str().to_string_lossy().into_owned())
        .collect::<Vec<_>>()
        .join("/")
}

fn sha256_hex(bytes: &[u8]) -> String {
    let mut hasher = Sha256::new();
    hasher.update(bytes);
    hasher
        .finalize()
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect()
}

fn atomic_write_file(path: &Path, content: &str) -> Result<(), String> {
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    fs::create_dir_all(parent)
        .map_err(|e| format!("failed to create directory '{}': {e}", parent.display()))?;
    let file_name = path
        .file_name()
        .and_then(|s| s.to_str())
        .unwrap_or("vouch.certs.lock");
    let tmp_path = parent.join(format!(".{file_name}.tmp.{}", std::process::id()));
    fs::write(&tmp_path, content).map_err(|e| {
        format!(
            "failed to write temporary file '{}': {e}",
            tmp_path.display()
        )
    })?;
    fs::rename(&tmp_path, path).map_err(|e| {
        let _ = fs::remove_file(&tmp_path);
        format!(
            "failed to rename '{}' -> '{}': {e}",
            tmp_path.display(),
            path.display()
        )
    })?;
    Ok(())
}

fn load_sources_dedup(paths: &[PathBuf]) -> Result<Vec<(String, String)>, Diagnostic> {
    let mut out = Vec::new();
    let mut seen_canon: BTreeSet<PathBuf> = BTreeSet::new();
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
                let canon = fs::canonicalize(&ep).unwrap_or_else(|_| ep.clone());
                if !seen_canon.insert(canon) {
                    continue;
                }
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
            let canon = fs::canonicalize(p).unwrap_or_else(|_| p.clone());
            if !seen_canon.insert(canon) {
                continue;
            }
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
    crate::expand_out_of_line_mod_sources(&mut out)?;
    Ok(out)
}

fn verify_lockfile_exact(
    lock_path: &Path,
    fresh_entries: &[CertLockEntry],
    any_proof_unknown: bool,
) -> Result<(), String> {
    let raw = fs::read_to_string(lock_path)
        .map_err(|e| format!("failed to read lockfile '{}': {e}", lock_path.display()))?;
    let lock_doc: CertsLockFile = toml::from_str(&raw).map_err(|e| {
        format!(
            "tampered or malformed lockfile '{}': {e}",
            lock_path.display()
        )
    })?;
    if lock_doc.schema != CERTS_LOCK_SCHEMA {
        return Err(format!(
            "lockfile '{}' schema mismatch: got '{}', expected '{CERTS_LOCK_SCHEMA}'",
            lock_path.display(),
            lock_doc.schema
        ));
    }
    if lock_doc.vcl_version != VCL_VERSION {
        return Err(format!(
            "lockfile '{}' VCL version mismatch: got '{}', expected '{VCL_VERSION}'",
            lock_path.display(),
            lock_doc.vcl_version
        ));
    }
    if any_proof_unknown {
        return Err(format!(
            "lockfile '{}' exists, but a configured proof failed with Unknown during fresh replay",
            lock_path.display()
        ));
    }
    if lock_doc.entries.len() != fresh_entries.len() {
        return Err(format!(
            "lockfile '{}' entry count mismatch: lockfile has {}, fresh verification produced {}",
            lock_path.display(),
            lock_doc.entries.len(),
            fresh_entries.len()
        ));
    }
    for (idx, (locked, fresh)) in lock_doc.entries.iter().zip(fresh_entries).enumerate() {
        if locked != fresh {
            return Err(format!(
                "lockfile '{}' drift/tampering at entry #{idx} ('{}'): locked record does not match freshly verified source/proof/cert digests",
                lock_path.display(),
                locked.theorem_id
            ));
        }
    }
    Ok(())
}

// ============================================================================
// §4.2 Static One-Way Dependency Audit (`[layout]`)
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Layer {
    Specs,
    Witnesses,
    Src,
    Other,
}

impl fmt::Display for Layer {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            Layer::Specs => "specs",
            Layer::Witnesses => "witnesses",
            Layer::Src => "src",
            Layer::Other => "unclassified",
        };
        f.write_str(s)
    }
}

struct CanonLayoutEntry {
    layer: Layer,
    canon: PathBuf,
    is_dir: bool,
}

fn canonicalize_layout_entries(
    config_dir: &Path,
    paths: &[PathBuf],
    layer: Layer,
) -> Result<Vec<CanonLayoutEntry>, Diagnostic> {
    let mut out = Vec::with_capacity(paths.len());
    for p in paths {
        let resolved = resolve_from_dir(config_dir, p);
        let canon = fs::canonicalize(&resolved).map_err(|e| {
            Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!(
                    "`[layout].{layer}` path '{}' could not be resolved: {e}",
                    resolved.display()
                ),
                None,
            )
        })?;
        let is_dir = canon.is_dir();
        out.push(CanonLayoutEntry {
            layer,
            canon,
            is_dir,
        });
    }
    Ok(out)
}

fn entry_matches_path(entry: &CanonLayoutEntry, candidate_canon: &Path) -> bool {
    if entry.is_dir {
        candidate_canon.starts_with(&entry.canon)
    } else {
        candidate_canon == entry.canon
    }
}

fn entries_overlap(a: &CanonLayoutEntry, b: &CanonLayoutEntry) -> bool {
    a.canon == b.canon
        || (a.is_dir && b.canon.starts_with(&a.canon))
        || (b.is_dir && a.canon.starts_with(&b.canon))
}

struct LayoutEnv<'a> {
    sm: &'a SourceMap,
    file_layers: BTreeMap<FileId, Layer>,
    struct_layers: BTreeMap<vouch_front::ast::StructId, (Layer, String, String)>,
    enum_layers: BTreeMap<vouch_front::ast::EnumId, (Layer, String, String)>,
    result_enum_payloads: BTreeMap<vouch_front::ast::EnumId, Vec<ValType>>,
    contract_layers: BTreeMap<ContractId, (Layer, String, String)>,
    fn_layers: BTreeMap<FnId, (Layer, String, String)>,
    struct_by_name: BTreeMap<String, (Layer, String)>,
    enum_by_name: BTreeMap<String, (Layer, String)>,
    fn_by_name: BTreeMap<String, (Layer, String)>,
    alias_by_name: BTreeMap<String, (Layer, String)>,
}

fn is_synthetic_result_enum(e: &vouch_sir::SirEnumDecl) -> bool {
    e.name.starts_with("Result__")
        && e.variants.len() == 2
        && e.variants[0].0 == "Ok"
        && e.variants[1].0 == "Err"
}

impl<'a> LayoutEnv<'a> {
    fn file_name_for_span(&self, span: Span) -> String {
        self.sm
            .file(span.file_id)
            .map(|f| f.name.clone())
            .unwrap_or_else(|| "<unknown>".to_string())
    }

    fn layer_for_span(&self, span: Span) -> Layer {
        self.file_layers
            .get(&span.file_id)
            .copied()
            .unwrap_or(Layer::Other)
    }
}

fn audit_layout(
    config_dir: &Path,
    layout: &LayoutConfig,
    sources: &[(String, String)],
    sm: &SourceMap,
    module: &SirModule,
) -> Result<Vec<LayoutViolation>, Diagnostic> {
    let mut entries = Vec::new();
    entries.extend(canonicalize_layout_entries(
        config_dir,
        &layout.specs,
        Layer::Specs,
    )?);
    entries.extend(canonicalize_layout_entries(
        config_dir,
        &layout.witnesses,
        Layer::Witnesses,
    )?);
    entries.extend(canonicalize_layout_entries(
        config_dir,
        &layout.src,
        Layer::Src,
    )?);

    for (i, a) in entries.iter().enumerate() {
        for b in &entries[i + 1..] {
            if a.layer != b.layer && entries_overlap(a, b) {
                return Err(Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!(
                        "`[layout]` paths '{}' ({}) and '{}' ({}) overlap across layers",
                        a.canon.display(),
                        a.layer,
                        b.canon.display(),
                        b.layer
                    ),
                    None,
                ));
            }
        }
    }

    for p in &layout.proofs {
        let resolved = resolve_from_dir(config_dir, p);
        let p_canon = fs::canonicalize(&resolved).unwrap_or_else(|_| normalize_lexical(&resolved));
        for e in &entries {
            if entry_matches_path(e, &p_canon)
                || (p_canon.is_dir() && e.canon.starts_with(&p_canon))
            {
                return Err(Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!(
                        "`[layout].proofs` path '{}' cannot live inside `{}` layer '{}'",
                        resolved.display(),
                        e.layer,
                        e.canon.display()
                    ),
                    None,
                ));
            }
        }
    }

    let mut file_layers = BTreeMap::new();
    for (idx, (fname, _)) in sources.iter().enumerate() {
        let fid = FileId(idx as u32);
        let canon = fs::canonicalize(fname).unwrap_or_else(|_| PathBuf::from(fname));
        let mut matched: Option<Layer> = None;
        for e in &entries {
            if entry_matches_path(e, &canon) {
                if let Some(prev) = matched
                    && prev != e.layer
                {
                    return Err(Diagnostic::new(
                        DiagCode::E0001IoOrCli,
                        format!(
                            "source file '{fname}' matches multiple `[layout]` layers ({prev} and {})",
                            e.layer
                        ),
                        None,
                    ));
                }
                matched = Some(e.layer);
            }
        }
        file_layers.insert(fid, matched.unwrap_or(Layer::Other));
    }

    let mut parsed_asts = Vec::with_capacity(sources.len());
    for (idx, (_, src)) in sources.iter().enumerate() {
        let fid = FileId(idx as u32);
        let ast = parse_source(fid, src)?;
        parsed_asts.push((fid, ast));
    }

    fn collect_aliases_in_items(
        items: &[ItemAst],
        mod_path: &[String],
        layer: Layer,
        fname: &str,
        out: &mut BTreeMap<String, (Layer, String)>,
    ) {
        for item in items {
            match item {
                ItemAst::TypeAlias(ta) => {
                    out.insert(ta.name.clone(), (layer, fname.to_string()));
                    if !mod_path.is_empty() {
                        out.insert(
                            format!("{}__{}", mod_path.join("__"), ta.name),
                            (layer, fname.to_string()),
                        );
                    }
                }
                ItemAst::Mod(m) => {
                    if let Some(inner) = &m.items {
                        let mut next_path = mod_path.to_vec();
                        next_path.push(m.name.clone());
                        collect_aliases_in_items(inner, &next_path, layer, fname, out);
                    }
                }
                _ => {}
            }
        }
    }

    let mut alias_by_name = BTreeMap::new();
    for (fid, ast) in &parsed_asts {
        let layer = file_layers.get(fid).copied().unwrap_or(Layer::Other);
        let fname = sm
            .file(*fid)
            .map(|f| f.name.clone())
            .unwrap_or_else(|| "<unknown>".to_string());
        collect_aliases_in_items(&ast.items, &[], layer, &fname, &mut alias_by_name);
    }

    let mut struct_layers = BTreeMap::new();
    let mut struct_by_name = BTreeMap::new();
    for s in &module.structs {
        let layer = file_layers
            .get(&s.span.file_id)
            .copied()
            .unwrap_or(Layer::Other);
        let fname = sm
            .file(s.span.file_id)
            .map(|f| f.name.clone())
            .unwrap_or_else(|| "<unknown>".to_string());
        struct_layers.insert(s.id, (layer, s.name.clone(), fname.clone()));
        struct_by_name.insert(s.name.clone(), (layer, fname));
    }

    let mut enum_layers = BTreeMap::new();
    let mut enum_by_name = BTreeMap::new();
    let mut result_enum_payloads = BTreeMap::new();
    for e in &module.enums {
        if is_synthetic_result_enum(e) {
            let fname = sm
                .file(e.span.file_id)
                .map(|f| f.name.clone())
                .unwrap_or_else(|| "<unknown>".to_string());
            enum_layers.insert(e.id, (Layer::Other, e.name.clone(), fname.clone()));
            enum_by_name.insert(e.name.clone(), (Layer::Other, fname));
            let payloads: Vec<ValType> = e.variants.iter().filter_map(|(_, p)| p.clone()).collect();
            result_enum_payloads.insert(e.id, payloads);
            continue;
        }
        let layer = file_layers
            .get(&e.span.file_id)
            .copied()
            .unwrap_or(Layer::Other);
        let fname = sm
            .file(e.span.file_id)
            .map(|f| f.name.clone())
            .unwrap_or_else(|| "<unknown>".to_string());
        enum_layers.insert(e.id, (layer, e.name.clone(), fname.clone()));
        enum_by_name.insert(e.name.clone(), (layer, fname));
    }

    let mut contract_layers = BTreeMap::new();
    for c in &module.contracts {
        let layer = file_layers
            .get(&c.span.file_id)
            .copied()
            .unwrap_or(Layer::Other);
        let fname = sm
            .file(c.span.file_id)
            .map(|f| f.name.clone())
            .unwrap_or_else(|| "<unknown>".to_string());
        contract_layers.insert(c.id, (layer, c.name.clone(), fname));
    }

    let mut fn_layers = BTreeMap::new();
    let mut fn_by_name = BTreeMap::new();
    for f in &module.functions {
        let layer = file_layers
            .get(&f.span.file_id)
            .copied()
            .unwrap_or(Layer::Other);
        let fname = sm
            .file(f.span.file_id)
            .map(|f| f.name.clone())
            .unwrap_or_else(|| "<unknown>".to_string());
        fn_layers.insert(f.id, (layer, f.name.clone(), fname.clone()));
        fn_by_name.insert(f.name.clone(), (layer, fname));
    }

    let env = LayoutEnv {
        sm,
        file_layers,
        struct_layers,
        enum_layers,
        result_enum_payloads,
        contract_layers,
        fn_layers,
        struct_by_name,
        enum_by_name,
        fn_by_name,
        alias_by_name,
    };

    let mut violations = Vec::new();
    let mut seen_keys: BTreeSet<(String, String, String, String)> = BTreeSet::new();

    for s in &module.structs {
        let from_layer = env.layer_for_span(s.span);
        if !matches!(from_layer, Layer::Specs | Layer::Witnesses) {
            continue;
        }
        let from_file = env.file_name_for_span(s.span);
        let from_item = format!("struct {}", s.name);
        for (_, fty) in &s.fields {
            check_val_type_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                fty,
                &mut seen_keys,
                &mut violations,
            );
        }
    }

    for e in &module.enums {
        if is_synthetic_result_enum(e) {
            continue;
        }
        let from_layer = env.layer_for_span(e.span);
        if !matches!(from_layer, Layer::Specs | Layer::Witnesses) {
            continue;
        }
        let from_file = env.file_name_for_span(e.span);
        let from_item = format!("enum {}", e.name);
        for (_, pty) in &e.variants {
            if let Some(t) = pty {
                check_val_type_layer(
                    &env,
                    from_layer,
                    &from_item,
                    &from_file,
                    t,
                    &mut seen_keys,
                    &mut violations,
                );
            }
        }
    }

    for c in &module.contracts {
        let from_layer = env.layer_for_span(c.span);
        if !matches!(from_layer, Layer::Specs | Layer::Witnesses) {
            continue;
        }
        let from_file = env.file_name_for_span(c.span);
        let from_item = format!("contract {}", c.name);
        for p in &c.params {
            check_val_type_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                &p.ty,
                &mut seen_keys,
                &mut violations,
            );
        }
        check_val_type_layer(
            &env,
            from_layer,
            &from_item,
            &from_file,
            &c.ret_ty,
            &mut seen_keys,
            &mut violations,
        );
        for r in &c.requires {
            check_expr_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                &r.expr,
                &mut seen_keys,
                &mut violations,
            );
        }
        for ens in &c.ensures {
            check_expr_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                &ens.expr,
                &mut seen_keys,
                &mut violations,
            );
        }
    }

    for f in &module.functions {
        let from_layer = env.layer_for_span(f.span);
        if !matches!(from_layer, Layer::Specs | Layer::Witnesses) {
            continue;
        }
        let from_file = env.file_name_for_span(f.span);
        let from_item = format!("fn {}", f.name);
        for p in &f.params {
            check_val_type_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                &p.ty,
                &mut seen_keys,
                &mut violations,
            );
        }
        check_val_type_layer(
            &env,
            from_layer,
            &from_item,
            &from_file,
            &f.ret_ty,
            &mut seen_keys,
            &mut violations,
        );
        if let FnRole::Candidate(cid) | FnRole::SpecBody(cid) = f.role {
            check_contract_ref_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                cid,
                &mut seen_keys,
                &mut violations,
            );
        }
        for r in &f.requires {
            check_expr_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                &r.expr,
                &mut seen_keys,
                &mut violations,
            );
        }
        check_expr_layer(
            &env,
            from_layer,
            &from_item,
            &from_file,
            &f.body,
            &mut seen_keys,
            &mut violations,
        );
        if let Some(via) = &f.via {
            check_contract_ref_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                via.contract_id,
                &mut seen_keys,
                &mut violations,
            );
            for arm in &via.arms {
                check_pattern_layer(
                    &env,
                    from_layer,
                    &from_item,
                    &from_file,
                    &arm.pattern,
                    &mut seen_keys,
                    &mut violations,
                );
                if let Some(g) = &arm.guard {
                    check_expr_layer(
                        &env,
                        from_layer,
                        &from_item,
                        &from_file,
                        g,
                        &mut seen_keys,
                        &mut violations,
                    );
                }
                check_expr_layer(
                    &env,
                    from_layer,
                    &from_item,
                    &from_file,
                    &arm.body,
                    &mut seen_keys,
                    &mut violations,
                );
            }
        }
        if let Some(policy) = &f.verify_policy {
            check_fn_ref_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                policy.witness_fn,
                &mut seen_keys,
                &mut violations,
            );
            check_fn_ref_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                policy.fallback_fn,
                &mut seen_keys,
                &mut violations,
            );
        }
    }

    for l in &module.laws {
        let from_layer = env.layer_for_span(l.span);
        if !matches!(from_layer, Layer::Specs | Layer::Witnesses) {
            continue;
        }
        let from_file = env.file_name_for_span(l.span);
        let from_item = format!("law {}", l.name);
        check_contract_ref_layer(
            &env,
            from_layer,
            &from_item,
            &from_file,
            l.target_contract,
            &mut seen_keys,
            &mut violations,
        );
        for p in &l.params {
            check_val_type_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                &p.ty,
                &mut seen_keys,
                &mut violations,
            );
        }
        for r in &l.requires {
            check_expr_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                &r.expr,
                &mut seen_keys,
                &mut violations,
            );
        }
        check_expr_layer(
            &env,
            from_layer,
            &from_item,
            &from_file,
            &l.raw_body,
            &mut seen_keys,
            &mut violations,
        );
    }

    for d in &module.decisions {
        let from_layer = env.layer_for_span(d.span);
        if !matches!(from_layer, Layer::Specs | Layer::Witnesses) {
            continue;
        }
        let from_file = env.file_name_for_span(d.span);
        let from_item = format!("decision {}", d.name);
        check_contract_ref_layer(
            &env,
            from_layer,
            &from_item,
            &from_file,
            d.target_contract,
            &mut seen_keys,
            &mut violations,
        );
        for ie in &d.inputs {
            check_expr_layer(
                &env,
                from_layer,
                &from_item,
                &from_file,
                ie,
                &mut seen_keys,
                &mut violations,
            );
        }
        match &d.expect {
            DecisionExpect::Exact(e) => {
                check_expr_layer(
                    &env,
                    from_layer,
                    &from_item,
                    &from_file,
                    e,
                    &mut seen_keys,
                    &mut violations,
                );
            }
            DecisionExpect::Where { predicate, .. } => {
                check_expr_layer(
                    &env,
                    from_layer,
                    &from_item,
                    &from_file,
                    predicate,
                    &mut seen_keys,
                    &mut violations,
                );
            }
        }
    }

    fn check_alias_items_layer(
        env: &LayoutEnv<'_>,
        from_layer: Layer,
        from_file: &str,
        mod_path: &[String],
        items: &[ItemAst],
        seen_keys: &mut BTreeSet<(String, String, String, String)>,
        violations: &mut Vec<LayoutViolation>,
    ) {
        for item in items {
            match item {
                ItemAst::TypeAlias(ta) => {
                    let from_item = if mod_path.is_empty() {
                        format!("type {}", ta.name)
                    } else {
                        format!("type {}__{}", mod_path.join("__"), ta.name)
                    };
                    check_type_ast_layer(
                        env,
                        LayoutEndpoint {
                            layer: from_layer,
                            item: &from_item,
                            file: from_file,
                        },
                        mod_path,
                        &ta.target,
                        seen_keys,
                        violations,
                    );
                }
                ItemAst::Mod(m) => {
                    if let Some(inner) = &m.items {
                        let mut next_path = mod_path.to_vec();
                        next_path.push(m.name.clone());
                        check_alias_items_layer(
                            env, from_layer, from_file, &next_path, inner, seen_keys, violations,
                        );
                    }
                }
                _ => {}
            }
        }
    }

    for (fid, ast) in &parsed_asts {
        let from_layer = env.layer_for_span(fid_span(*fid));
        if !matches!(from_layer, Layer::Specs | Layer::Witnesses) {
            continue;
        }
        let from_file = sm
            .file(*fid)
            .map(|f| f.name.clone())
            .unwrap_or_else(|| "<unknown>".to_string());
        check_alias_items_layer(
            &env,
            from_layer,
            &from_file,
            &[],
            &ast.items,
            &mut seen_keys,
            &mut violations,
        );
    }

    for edge in &module.use_edges {
        let from_layer = env.layer_for_span(edge.from_span);
        let to_layer = env.layer_for_span(edge.target_span);
        let from_file = env.file_name_for_span(edge.from_span);
        let to_file = env.file_name_for_span(edge.target_span);
        let from_item = format!("use {}", edge.target_name);
        let to_item = format!("{} {}", edge.target_kind, edge.target_name);
        record_layout_violation(
            LayoutEndpoint {
                layer: from_layer,
                item: &from_item,
                file: &from_file,
            },
            LayoutEndpoint {
                layer: to_layer,
                item: &to_item,
                file: &to_file,
            },
            &mut seen_keys,
            &mut violations,
        );
    }

    Ok(violations)
}

fn fid_span(fid: FileId) -> Span {
    Span::new(fid, 0, 0)
}

impl Layer {
    fn to_self_core(self) -> self_gate_policy::LayerKind {
        match self {
            Layer::Specs => self_gate_policy::LayerKind::Specs,
            Layer::Witnesses => self_gate_policy::LayerKind::Witnesses,
            Layer::Src => self_gate_policy::LayerKind::Src,
            Layer::Other => self_gate_policy::LayerKind::Other,
        }
    }
}

fn is_forbidden_dep(from_layer: Layer, to_layer: Layer) -> bool {
    self_gate_policy::is_forbidden_dep(&from_layer.to_self_core(), &to_layer.to_self_core())
}

#[derive(Clone, Copy)]
struct LayoutEndpoint<'a> {
    layer: Layer,
    item: &'a str,
    file: &'a str,
}

fn record_layout_violation(
    from: LayoutEndpoint<'_>,
    to: LayoutEndpoint<'_>,
    seen_keys: &mut BTreeSet<(String, String, String, String)>,
    out: &mut Vec<LayoutViolation>,
) {
    if !is_forbidden_dep(from.layer, to.layer) {
        return;
    }
    let key = (
        from.layer.to_string(),
        from.item.to_string(),
        to.layer.to_string(),
        to.item.to_string(),
    );
    if !seen_keys.insert(key) {
        return;
    }
    out.push(LayoutViolation {
        from_layer: from.layer.to_string(),
        from_item: from.item.to_string(),
        from_file: from.file.to_string(),
        to_layer: to.layer.to_string(),
        to_item: to.item.to_string(),
        to_file: to.file.to_string(),
        message: format!(
            "one-way dependency violation (§4.2): `{}` item `{}` ({}) must not depend on `{}` item `{}` ({})",
            from.layer, from.item, from.file, to.layer, to.item, to.file
        ),
    });
}

fn check_struct_ref_layer(
    env: &LayoutEnv<'_>,
    from_layer: Layer,
    from_item: &str,
    from_file: &str,
    sid: vouch_front::ast::StructId,
    seen_keys: &mut BTreeSet<(String, String, String, String)>,
    out: &mut Vec<LayoutViolation>,
) {
    if let Some((to_layer, name, to_file)) = env.struct_layers.get(&sid) {
        record_layout_violation(
            LayoutEndpoint {
                layer: from_layer,
                item: from_item,
                file: from_file,
            },
            LayoutEndpoint {
                layer: *to_layer,
                item: &format!("struct {name}"),
                file: to_file,
            },
            seen_keys,
            out,
        );
    }
}

fn check_enum_ref_layer(
    env: &LayoutEnv<'_>,
    from_layer: Layer,
    from_item: &str,
    from_file: &str,
    eid: vouch_front::ast::EnumId,
    seen_keys: &mut BTreeSet<(String, String, String, String)>,
    out: &mut Vec<LayoutViolation>,
) {
    if let Some(payloads) = env.result_enum_payloads.get(&eid) {
        for pty in payloads {
            check_val_type_layer(env, from_layer, from_item, from_file, pty, seen_keys, out);
        }
        return;
    }
    if let Some((to_layer, name, to_file)) = env.enum_layers.get(&eid) {
        record_layout_violation(
            LayoutEndpoint {
                layer: from_layer,
                item: from_item,
                file: from_file,
            },
            LayoutEndpoint {
                layer: *to_layer,
                item: &format!("enum {name}"),
                file: to_file,
            },
            seen_keys,
            out,
        );
    }
}

fn check_contract_ref_layer(
    env: &LayoutEnv<'_>,
    from_layer: Layer,
    from_item: &str,
    from_file: &str,
    cid: ContractId,
    seen_keys: &mut BTreeSet<(String, String, String, String)>,
    out: &mut Vec<LayoutViolation>,
) {
    if let Some((to_layer, name, to_file)) = env.contract_layers.get(&cid) {
        record_layout_violation(
            LayoutEndpoint {
                layer: from_layer,
                item: from_item,
                file: from_file,
            },
            LayoutEndpoint {
                layer: *to_layer,
                item: &format!("contract {name}"),
                file: to_file,
            },
            seen_keys,
            out,
        );
    }
}

fn check_fn_ref_layer(
    env: &LayoutEnv<'_>,
    from_layer: Layer,
    from_item: &str,
    from_file: &str,
    fid: FnId,
    seen_keys: &mut BTreeSet<(String, String, String, String)>,
    out: &mut Vec<LayoutViolation>,
) {
    if let Some((to_layer, name, to_file)) = env.fn_layers.get(&fid) {
        record_layout_violation(
            LayoutEndpoint {
                layer: from_layer,
                item: from_item,
                file: from_file,
            },
            LayoutEndpoint {
                layer: *to_layer,
                item: &format!("fn {name}"),
                file: to_file,
            },
            seen_keys,
            out,
        );
    }
}

fn check_val_type_layer(
    env: &LayoutEnv<'_>,
    from_layer: Layer,
    from_item: &str,
    from_file: &str,
    ty: &ValType,
    seen_keys: &mut BTreeSet<(String, String, String, String)>,
    out: &mut Vec<LayoutViolation>,
) {
    match ty {
        ValType::Bool
        | ValType::Int
        | ValType::I64
        | ValType::U64
        | ValType::U32
        | ValType::U8
        | ValType::Bytes => {}
        ValType::Tuple(ts) => {
            for t in ts {
                check_val_type_layer(env, from_layer, from_item, from_file, t, seen_keys, out);
            }
        }
        ValType::Option(inner) | ValType::List(inner) => {
            check_val_type_layer(env, from_layer, from_item, from_file, inner, seen_keys, out);
        }
        ValType::Map(k, v) => {
            check_val_type_layer(env, from_layer, from_item, from_file, k, seen_keys, out);
            check_val_type_layer(env, from_layer, from_item, from_file, v, seen_keys, out);
        }
        ValType::Struct(sid, _) => {
            check_struct_ref_layer(env, from_layer, from_item, from_file, *sid, seen_keys, out);
        }
        ValType::Enum(eid, _) => {
            check_enum_ref_layer(env, from_layer, from_item, from_file, *eid, seen_keys, out);
        }
        ValType::Checked { inner, pred_id, .. } => {
            check_fn_ref_layer(
                env, from_layer, from_item, from_file, *pred_id, seen_keys, out,
            );
            check_val_type_layer(env, from_layer, from_item, from_file, inner, seen_keys, out);
        }
    }
}

fn canonical_type_ast_candidates(
    cur_mod: &[String],
    module_path: &[String],
    name: &str,
) -> Vec<String> {
    if module_path.is_empty() {
        let mut out = vec![name.to_string()];
        if !cur_mod.is_empty() {
            out.insert(0, format!("{}__{}", cur_mod.join("__"), name));
        }
        return out;
    }
    let mut anchored: Option<Vec<String>> = None;
    let mut idx = 0usize;
    let mut rel = cur_mod.to_vec();
    match module_path[0].as_str() {
        "crate" => {
            rel.clear();
            idx = 1;
            anchored = Some(rel);
        }
        "self" => {
            idx = 1;
            anchored = Some(rel);
        }
        "super" => {
            while idx < module_path.len() && module_path[idx] == "super" {
                rel.pop();
                idx += 1;
            }
            anchored = Some(rel);
        }
        _ => {}
    }
    let rest = &module_path[idx..];
    if let Some(mut base) = anchored {
        base.extend(rest.iter().cloned());
        if base.is_empty() {
            vec![name.to_string()]
        } else {
            vec![format!("{}__{}", base.join("__"), name)]
        }
    } else {
        let mut out = Vec::new();
        if !cur_mod.is_empty() {
            let mut local = cur_mod.to_vec();
            local.extend(rest.iter().cloned());
            out.push(format!("{}__{}", local.join("__"), name));
        }
        out.push(format!("{}__{}", rest.join("__"), name));
        out
    }
}

fn check_type_ast_layer(
    env: &LayoutEnv<'_>,
    from: LayoutEndpoint<'_>,
    mod_path: &[String],
    ty: &TypeAst,
    seen_keys: &mut BTreeSet<(String, String, String, String)>,
    out: &mut Vec<LayoutViolation>,
) {
    match ty {
        TypeAst::Tuple { elems, .. } => {
            for e in elems {
                check_type_ast_layer(env, from, mod_path, e, seen_keys, out);
            }
        }
        TypeAst::Named {
            module_path,
            name,
            args,
            ..
        } => {
            for cand in canonical_type_ast_candidates(mod_path, module_path, name) {
                if let Some((to_layer, to_file)) = env.struct_by_name.get(&cand) {
                    record_layout_violation(
                        from,
                        LayoutEndpoint {
                            layer: *to_layer,
                            item: &format!("struct {cand}"),
                            file: to_file,
                        },
                        seen_keys,
                        out,
                    );
                    break;
                } else if let Some((to_layer, to_file)) = env.enum_by_name.get(&cand) {
                    record_layout_violation(
                        from,
                        LayoutEndpoint {
                            layer: *to_layer,
                            item: &format!("enum {cand}"),
                            file: to_file,
                        },
                        seen_keys,
                        out,
                    );
                    break;
                } else if let Some((to_layer, to_file)) = env.fn_by_name.get(&cand) {
                    record_layout_violation(
                        from,
                        LayoutEndpoint {
                            layer: *to_layer,
                            item: &format!("fn {cand}"),
                            file: to_file,
                        },
                        seen_keys,
                        out,
                    );
                    break;
                } else if let Some((to_layer, to_file)) = env.alias_by_name.get(&cand) {
                    record_layout_violation(
                        from,
                        LayoutEndpoint {
                            layer: *to_layer,
                            item: &format!("type {cand}"),
                            file: to_file,
                        },
                        seen_keys,
                        out,
                    );
                    break;
                }
            }
            for a in args {
                check_type_ast_layer(env, from, mod_path, a, seen_keys, out);
            }
        }
    }
}

fn check_pattern_layer(
    env: &LayoutEnv<'_>,
    from_layer: Layer,
    from_item: &str,
    from_file: &str,
    pat: &TypedPattern,
    seen_keys: &mut BTreeSet<(String, String, String, String)>,
    out: &mut Vec<LayoutViolation>,
) {
    match pat {
        TypedPattern::Wildcard(_)
        | TypedPattern::BoolLit(_, _)
        | TypedPattern::IntLit(_, _)
        | TypedPattern::I64Lit(_, _)
        | TypedPattern::U64Lit(_, _)
        | TypedPattern::U32Lit(_, _)
        | TypedPattern::U8Lit(_, _)
        | TypedPattern::BytesLit(_, _)
        | TypedPattern::OptionNone(_) => {}
        TypedPattern::Bind { ty, .. } => {
            check_val_type_layer(env, from_layer, from_item, from_file, ty, seen_keys, out);
        }
        TypedPattern::Tuple(ps, _) => {
            for p in ps {
                check_pattern_layer(env, from_layer, from_item, from_file, p, seen_keys, out);
            }
        }
        TypedPattern::OptionSome(p, _) => {
            check_pattern_layer(env, from_layer, from_item, from_file, p, seen_keys, out);
        }
        TypedPattern::EnumVariant {
            enum_id, payload, ..
        } => {
            check_enum_ref_layer(
                env, from_layer, from_item, from_file, *enum_id, seen_keys, out,
            );
            if let Some(p) = payload {
                check_pattern_layer(env, from_layer, from_item, from_file, p, seen_keys, out);
            }
        }
    }
}

fn check_stmts_layer(
    env: &LayoutEnv<'_>,
    from_layer: Layer,
    from_item: &str,
    from_file: &str,
    stmts: &[TypedStmt],
    seen_keys: &mut BTreeSet<(String, String, String, String)>,
    out: &mut Vec<LayoutViolation>,
) {
    for s in stmts {
        match s {
            TypedStmt::Let { ty, value, .. } => {
                check_val_type_layer(env, from_layer, from_item, from_file, ty, seen_keys, out);
                check_expr_layer(env, from_layer, from_item, from_file, value, seen_keys, out);
            }
            TypedStmt::Assign { value, .. } => {
                check_expr_layer(env, from_layer, from_item, from_file, value, seen_keys, out);
            }
            TypedStmt::For {
                pattern,
                elem_ty,
                iter,
                body,
                ..
            } => {
                check_val_type_layer(
                    env, from_layer, from_item, from_file, elem_ty, seen_keys, out,
                );
                check_pattern_layer(
                    env, from_layer, from_item, from_file, pattern, seen_keys, out,
                );
                check_expr_layer(env, from_layer, from_item, from_file, iter, seen_keys, out);
                check_stmts_layer(env, from_layer, from_item, from_file, body, seen_keys, out);
            }
            TypedStmt::Expr { expr, .. } => {
                check_expr_layer(env, from_layer, from_item, from_file, expr, seen_keys, out);
            }
        }
    }
}

fn check_expr_layer(
    env: &LayoutEnv<'_>,
    from_layer: Layer,
    from_item: &str,
    from_file: &str,
    expr: &TypedExpr,
    seen_keys: &mut BTreeSet<(String, String, String, String)>,
    out: &mut Vec<LayoutViolation>,
) {
    if let Some(ty) = &expr.ty {
        check_val_type_layer(env, from_layer, from_item, from_file, ty, seen_keys, out);
    }
    match &expr.kind {
        TypedExprKind::IntLit(_)
        | TypedExprKind::I64Lit(_)
        | TypedExprKind::U64Lit(_)
        | TypedExprKind::U32Lit(_)
        | TypedExprKind::U8Lit(_)
        | TypedExprKind::BytesLit(_)
        | TypedExprKind::BoolLit(_)
        | TypedExprKind::Local { .. } => {}
        TypedExprKind::IntCast {
            expr: inner,
            from_ty,
            to_ty,
            ..
        } => {
            check_val_type_layer(
                env, from_layer, from_item, from_file, from_ty, seen_keys, out,
            );
            check_val_type_layer(env, from_layer, from_item, from_file, to_ty, seen_keys, out);
            check_expr_layer(env, from_layer, from_item, from_file, inner, seen_keys, out);
        }
        TypedExprKind::OptionNone { elem_ty } => {
            check_val_type_layer(
                env, from_layer, from_item, from_file, elem_ty, seen_keys, out,
            );
        }
        TypedExprKind::OptionSome { elem_ty, value }
        | TypedExprKind::CheckedValue {
            inner_ty: elem_ty,
            expr: value,
            ..
        } => {
            check_val_type_layer(
                env, from_layer, from_item, from_file, elem_ty, seen_keys, out,
            );
            check_expr_layer(env, from_layer, from_item, from_file, value, seen_keys, out);
        }
        TypedExprKind::CheckedCheck {
            inner_ty,
            pred_id,
            expr: inner,
            ..
        }
        | TypedExprKind::CheckedFromProved {
            inner_ty,
            pred_id,
            expr: inner,
            ..
        } => {
            check_val_type_layer(
                env, from_layer, from_item, from_file, inner_ty, seen_keys, out,
            );
            check_fn_ref_layer(
                env, from_layer, from_item, from_file, *pred_id, seen_keys, out,
            );
            check_expr_layer(env, from_layer, from_item, from_file, inner, seen_keys, out);
        }
        TypedExprKind::ListLit { elem_ty, items } => {
            check_val_type_layer(
                env, from_layer, from_item, from_file, elem_ty, seen_keys, out,
            );
            for it in items {
                check_expr_layer(env, from_layer, from_item, from_file, it, seen_keys, out);
            }
        }
        TypedExprKind::TupleLit(items) => {
            for it in items {
                check_expr_layer(env, from_layer, from_item, from_file, it, seen_keys, out);
            }
        }
        TypedExprKind::StructLit { id, fields } => {
            check_struct_ref_layer(env, from_layer, from_item, from_file, *id, seen_keys, out);
            for f in fields {
                check_expr_layer(env, from_layer, from_item, from_file, f, seen_keys, out);
            }
        }
        TypedExprKind::FieldProj {
            base, struct_id, ..
        } => {
            check_struct_ref_layer(
                env, from_layer, from_item, from_file, *struct_id, seen_keys, out,
            );
            check_expr_layer(env, from_layer, from_item, from_file, base, seen_keys, out);
        }
        TypedExprKind::MapLit {
            key_ty,
            val_ty,
            entries,
        } => {
            check_val_type_layer(
                env, from_layer, from_item, from_file, key_ty, seen_keys, out,
            );
            check_val_type_layer(
                env, from_layer, from_item, from_file, val_ty, seen_keys, out,
            );
            for (k, v) in entries {
                check_expr_layer(env, from_layer, from_item, from_file, k, seen_keys, out);
                check_expr_layer(env, from_layer, from_item, from_file, v, seen_keys, out);
            }
        }
        TypedExprKind::TupleProj { tuple: inner, .. }
        | TypedExprKind::Unary { expr: inner, .. }
        | TypedExprKind::Return { value: inner } => {
            check_expr_layer(env, from_layer, from_item, from_file, inner, seen_keys, out);
        }
        TypedExprKind::EnumLit { id, payload, .. } => {
            check_enum_ref_layer(env, from_layer, from_item, from_file, *id, seen_keys, out);
            if let Some(p) = payload {
                check_expr_layer(env, from_layer, from_item, from_file, p, seen_keys, out);
            }
        }
        TypedExprKind::Binary { lhs, rhs, .. } => {
            check_expr_layer(env, from_layer, from_item, from_file, lhs, seen_keys, out);
            check_expr_layer(env, from_layer, from_item, from_file, rhs, seen_keys, out);
        }
        TypedExprKind::If {
            cond,
            then_branch,
            else_branch,
        } => {
            check_expr_layer(env, from_layer, from_item, from_file, cond, seen_keys, out);
            check_expr_layer(
                env,
                from_layer,
                from_item,
                from_file,
                then_branch,
                seen_keys,
                out,
            );
            if let Some(eb) = else_branch {
                check_expr_layer(env, from_layer, from_item, from_file, eb, seen_keys, out);
            }
        }
        TypedExprKind::Match { scrutinee, arms } => {
            check_expr_layer(
                env, from_layer, from_item, from_file, scrutinee, seen_keys, out,
            );
            for arm in arms {
                check_pattern_layer(
                    env,
                    from_layer,
                    from_item,
                    from_file,
                    &arm.pattern,
                    seen_keys,
                    out,
                );
                if let Some(g) = &arm.guard {
                    check_expr_layer(env, from_layer, from_item, from_file, g, seen_keys, out);
                }
                check_expr_layer(
                    env, from_layer, from_item, from_file, &arm.body, seen_keys, out,
                );
            }
        }
        TypedExprKind::Call { target, args, .. } => {
            match target {
                CallTarget::Function(fid) => {
                    check_fn_ref_layer(env, from_layer, from_item, from_file, *fid, seen_keys, out);
                }
                CallTarget::Contract(cid) => {
                    check_contract_ref_layer(
                        env, from_layer, from_item, from_file, *cid, seen_keys, out,
                    );
                }
            }
            for a in args {
                check_expr_layer(
                    env, from_layer, from_item, from_file, &a.expr, seen_keys, out,
                );
            }
        }
        TypedExprKind::ContainerOp(cop) => match cop {
            TypedContainerOp::ListLen(a)
            | TypedContainerOp::ListIsEmpty(a)
            | TypedContainerOp::ListSumInt(a)
            | TypedContainerOp::BytesLen(a)
            | TypedContainerOp::BytesIsEmpty(a)
            | TypedContainerOp::BytesToList(a)
            | TypedContainerOp::BytesFromList(a)
            | TypedContainerOp::MapLen(a)
            | TypedContainerOp::MapKeys(a)
            | TypedContainerOp::MapValues(a) => {
                check_expr_layer(env, from_layer, from_item, from_file, a, seen_keys, out);
            }
            TypedContainerOp::ListGet { list: a, index: b }
            | TypedContainerOp::ListContains { list: a, elem: b }
            | TypedContainerOp::ListPush { list: a, elem: b }
            | TypedContainerOp::BytesGet { bytes: a, index: b }
            | TypedContainerOp::MapContains { map: a, key: b }
            | TypedContainerOp::MapGet { map: a, key: b }
            | TypedContainerOp::MapRemove { map: a, key: b } => {
                check_expr_layer(env, from_layer, from_item, from_file, a, seen_keys, out);
                check_expr_layer(env, from_layer, from_item, from_file, b, seen_keys, out);
            }
            TypedContainerOp::BytesSlice {
                bytes: a,
                start: b,
                end: c,
            }
            | TypedContainerOp::MapInsert {
                map: a,
                key: b,
                val: c,
            } => {
                check_expr_layer(env, from_layer, from_item, from_file, a, seen_keys, out);
                check_expr_layer(env, from_layer, from_item, from_file, b, seen_keys, out);
                check_expr_layer(env, from_layer, from_item, from_file, c, seen_keys, out);
            }
            TypedContainerOp::ListMap { list, param, body }
            | TypedContainerOp::ListFilter { list, param, body } => {
                check_expr_layer(env, from_layer, from_item, from_file, list, seen_keys, out);
                check_val_type_layer(
                    env, from_layer, from_item, from_file, &param.ty, seen_keys, out,
                );
                check_expr_layer(env, from_layer, from_item, from_file, body, seen_keys, out);
            }
            TypedContainerOp::ListFold {
                list,
                init,
                acc_param,
                elem_param,
                body,
            } => {
                check_expr_layer(env, from_layer, from_item, from_file, list, seen_keys, out);
                check_expr_layer(env, from_layer, from_item, from_file, init, seen_keys, out);
                check_val_type_layer(
                    env,
                    from_layer,
                    from_item,
                    from_file,
                    &acc_param.ty,
                    seen_keys,
                    out,
                );
                check_val_type_layer(
                    env,
                    from_layer,
                    from_item,
                    from_file,
                    &elem_param.ty,
                    seen_keys,
                    out,
                );
                check_expr_layer(env, from_layer, from_item, from_file, body, seen_keys, out);
            }
            TypedContainerOp::MapMapValues {
                map,
                key_param,
                val_param,
                body,
            } => {
                check_expr_layer(env, from_layer, from_item, from_file, map, seen_keys, out);
                check_val_type_layer(
                    env,
                    from_layer,
                    from_item,
                    from_file,
                    &key_param.ty,
                    seen_keys,
                    out,
                );
                check_val_type_layer(
                    env,
                    from_layer,
                    from_item,
                    from_file,
                    &val_param.ty,
                    seen_keys,
                    out,
                );
                check_expr_layer(env, from_layer, from_item, from_file, body, seen_keys, out);
            }
        },
        TypedExprKind::Quantifier {
            pattern,
            elem_ty,
            coll,
            body,
            ..
        } => {
            check_pattern_layer(
                env, from_layer, from_item, from_file, pattern, seen_keys, out,
            );
            check_val_type_layer(
                env, from_layer, from_item, from_file, elem_ty, seen_keys, out,
            );
            check_expr_layer(env, from_layer, from_item, from_file, coll, seen_keys, out);
            check_expr_layer(env, from_layer, from_item, from_file, body, seen_keys, out);
        }
        TypedExprKind::Block { stmts, tail } => {
            check_stmts_layer(env, from_layer, from_item, from_file, stmts, seen_keys, out);
            if let Some(t) = tail {
                check_expr_layer(env, from_layer, from_item, from_file, t, seen_keys, out);
            }
        }
    }
}

// ============================================================================
// Proof Replay, `.vcert` Binding, & Lockfile Generation
// ============================================================================

enum EarlyGateError {
    Diagnostics { sm: bool, diags: Vec<Diagnostic> },
    Divergence(String),
}

struct ReplayOutputs {
    proof_reports: Vec<ProofReplayReport>,
    lock_entries: Vec<CertLockEntry>,
    universal_certs: Vec<UniversalCertificate>,
    admitted_by_fn: BTreeMap<vouch_sir::SirFnId, AdmittedEnv>,
}

fn replay_and_verify_proofs(
    config_dir: &Path,
    config: &VouchTomlConfig,
    module: &SirModule,
    sm: &SourceMap,
    fuel: u64,
) -> Result<ReplayOutputs, EarlyGateError> {
    let mut proof_reports = Vec::with_capacity(config.proofs.len());
    let mut lock_entries = Vec::new();
    let mut universal_certs = Vec::new();
    let mut admitted_by_fn: BTreeMap<vouch_sir::SirFnId, AdmittedEnv> = BTreeMap::new();

    // Pre-group Alethe proofs targeting the same function in case multiple `.alethe` files
    // jointly discharge multiple `CheckedConstruct` sites on one target.
    let mut alethe_by_fn: BTreeMap<vouch_sir::SirFnId, Vec<usize>> = BTreeMap::new();
    for (idx, p) in config.proofs.iter().enumerate() {
        if p.kind == ProofKindConfig::Alethe
            && let Some(t) = &p.target
            && let Some(fid) = vouch_proof::resolve_target_fn(module, t)
        {
            alethe_by_fn.entry(fid).or_default().push(idx);
        }
    }
    let mut merged_alethe_results: BTreeMap<usize, (AdmittedEnv, Vec<UniversalCertificate>)> =
        BTreeMap::new();

    for (idx, entry) in config.proofs.iter().enumerate() {
        let proof_path = resolve_from_dir(config_dir, &entry.path);
        let rel_proof_path = normalize_rel_path(config_dir, &proof_path);
        let proof_bytes = fs::read(&proof_path).map_err(|e| EarlyGateError::Diagnostics {
            sm: true,
            diags: vec![Diagnostic::new(
                DiagCode::E0001IoOrCli,
                format!("failed to read proof file '{}': {e}", proof_path.display()),
                None,
            )],
        })?;
        let proof_sha256 = sha256_hex(&proof_bytes);
        let proof_src =
            String::from_utf8(proof_bytes).map_err(|e| EarlyGateError::Diagnostics {
                sm: true,
                diags: vec![Diagnostic::new(
                    DiagCode::E0001IoOrCli,
                    format!(
                        "proof file '{}' is not valid UTF-8: {e}",
                        proof_path.display()
                    ),
                    None,
                )],
            })?;

        let cert_resolved_opt = entry.cert.as_ref().map(|c| resolve_from_dir(config_dir, c));
        let rel_cert_path = cert_resolved_opt
            .as_ref()
            .map(|c| normalize_rel_path(config_dir, c));

        type ProofReplayBundle = (
            vouch_sir::SirFnId,
            String,
            LoweredTargetWithObligations,
            Result<(AdmittedEnv, Vec<UniversalCertificate>), String>,
        );

        let (target_fn_id, target_name, lowered_with_ob, fresh_res): ProofReplayBundle = match entry
            .kind
        {
            ProofKindConfig::Vpf => {
                let parsed_target = vouch_proof::parse_vpf_target(&proof_src).map_err(|e| {
                    EarlyGateError::Diagnostics {
                        sm: true,
                        diags: vec![Diagnostic::new(
                            DiagCode::E0301KernelAdmission,
                            e.to_string(),
                            None,
                        )],
                    }
                })?;
                if let Some(expected_t) = &entry.target
                    && expected_t != &parsed_target
                {
                    return Err(EarlyGateError::Diagnostics {
                        sm: true,
                        diags: vec![Diagnostic::new(
                            DiagCode::E0301KernelAdmission,
                            format!(
                                "proof '{}' declares target '{parsed_target}', but `[[proofs]].target` specifies '{expected_t}'",
                                entry.path.display()
                            ),
                            None,
                        )],
                    });
                }
                let Some(fid) = vouch_proof::resolve_target_fn(module, &parsed_target) else {
                    return Err(EarlyGateError::Diagnostics {
                        sm: true,
                        diags: vec![Diagnostic::new(
                            DiagCode::E0301KernelAdmission,
                            format!("proof target function '{parsed_target}' not found in module"),
                            None,
                        )],
                    });
                };
                let lowered =
                    lower_function_env_with_obligations(module, sm, fid).map_err(|e| {
                        EarlyGateError::Diagnostics {
                            sm: true,
                            diags: vec![Diagnostic::new(
                                DiagCode::E0301KernelAdmission,
                                format!("lowering failed: {e}"),
                                Some(e.span()),
                            )],
                        }
                    })?;

                let res = match vouch_proof::prove_vpf_lowered(
                    &proof_src,
                    module,
                    &lowered.lowered,
                    &lowered.obligations,
                    fuel,
                ) {
                    Ok((adm, certs, _)) => {
                        if certs.is_empty() {
                            return Err(EarlyGateError::Diagnostics {
                                sm: true,
                                diags: vec![Diagnostic::new(
                                    DiagCode::E0301KernelAdmission,
                                    format!(
                                        "proof '{}' produced 0 universal certificates",
                                        entry.path.display()
                                    ),
                                    None,
                                )],
                            });
                        }
                        for c in &certs {
                            if let Err(bind_err) =
                                vouch_proof::verify_universal_cert_binding_with_source(
                                    c,
                                    &adm,
                                    &lowered.obligations,
                                    lowered.lowered.target_def,
                                    None,
                                    Some("vpf"),
                                )
                            {
                                return Err(EarlyGateError::Divergence(bind_err));
                            }
                        }
                        Ok((adm, certs))
                    }
                    Err(vouch_proof::ProveError::Kernel(KernelError::GoalBindingMismatch {
                        reason,
                    })) => return Err(EarlyGateError::Divergence(reason)),
                    Err(e) => {
                        return Err(EarlyGateError::Diagnostics {
                            sm: true,
                            diags: vec![Diagnostic::new(
                                DiagCode::E0301KernelAdmission,
                                e.to_string(),
                                None,
                            )],
                        });
                    }
                };
                (fid, parsed_target, lowered, res)
            }
            ProofKindConfig::Alethe => {
                let Some(tname) = &entry.target else {
                    return Err(EarlyGateError::Diagnostics {
                        sm: true,
                        diags: vec![Diagnostic::new(
                            DiagCode::E0001IoOrCli,
                            format!(
                                "`[[proofs]]` alethe entry '{}' requires `target = \"...\"`",
                                entry.path.display()
                            ),
                            None,
                        )],
                    });
                };
                let Some(fid) = vouch_proof::resolve_target_fn(module, tname) else {
                    return Err(EarlyGateError::Diagnostics {
                        sm: true,
                        diags: vec![Diagnostic::new(
                            DiagCode::E0202UnknownSymbol,
                            format!("unknown target '{tname}' for alethe proof"),
                            None,
                        )],
                    });
                };
                let lowered =
                    lower_function_env_with_obligations(module, sm, fid).map_err(|e| {
                        EarlyGateError::Diagnostics {
                            sm: true,
                            diags: vec![Diagnostic::new(
                                DiagCode::E0301KernelAdmission,
                                format!("lowering failed: {e}"),
                                Some(e.span()),
                            )],
                        }
                    })?;
                let ob = vouch_alethe::resolve_obligation(
                    &lowered.obligations,
                    entry.obligation.as_deref(),
                )
                .map_err(|e| EarlyGateError::Diagnostics {
                    sm: true,
                    diags: vec![Diagnostic::new(
                        DiagCode::E0301KernelAdmission,
                        e.to_string(),
                        None,
                    )],
                })?;

                let res = if let Some(merged) = merged_alethe_results.remove(&idx) {
                    Ok(merged)
                } else {
                    match vouch_alethe::prove_alethe_for_unadmitted_env(
                        &proof_src,
                        module,
                        &lowered.lowered,
                        &lowered.obligations,
                        ob,
                        fuel,
                    ) {
                        Ok((adm, out)) => {
                            for c in &out.certs {
                                if let Err(bind_err) =
                                    vouch_proof::verify_universal_cert_binding_with_source(
                                        c,
                                        &adm,
                                        &lowered.obligations,
                                        lowered.lowered.target_def,
                                        None,
                                        Some("alethe-reconstructed"),
                                    )
                                {
                                    return Err(EarlyGateError::Divergence(bind_err));
                                }
                            }
                            Ok((adm, out.certs))
                        }
                        Err(e) if e.is_unknown() => Err(e.to_string()),
                        Err(e) if e.is_binding_divergence() => {
                            return Err(EarlyGateError::Divergence(e.to_string()));
                        }
                        Err(vouch_alethe::AletheError::Kernel(
                            KernelError::UnresolvedCheckedConstruct { .. },
                        )) if alethe_by_fn.get(&fid).is_some_and(|group| group.len() > 1) => {
                            // Multiple Alethe proofs jointly discharge multiple CheckedConstruct sites.
                            let group = &alethe_by_fn[&fid];
                            let prefix_adm = admit_prefix_for_obligations(&lowered.lowered.env)
                                .map_err(|ke| EarlyGateError::Diagnostics {
                                    sm: true,
                                    diags: vec![Diagnostic::new(
                                        DiagCode::E0301KernelAdmission,
                                        ke.to_string(),
                                        None,
                                    )],
                                })?;
                            let mut merged_theorems = Vec::with_capacity(group.len());
                            let mut ob_per_idx = Vec::with_capacity(group.len());
                            let mut group_unknown: Option<String> = None;
                            for &gidx in group {
                                let ge = &config.proofs[gidx];
                                let gp = resolve_from_dir(config_dir, &ge.path);
                                let gsrc = fs::read_to_string(&gp).map_err(|er| {
                                    EarlyGateError::Diagnostics {
                                        sm: true,
                                        diags: vec![Diagnostic::new(
                                            DiagCode::E0001IoOrCli,
                                            format!(
                                                "failed to read proof file '{}': {er}",
                                                gp.display()
                                            ),
                                            None,
                                        )],
                                    }
                                })?;
                                let gob = vouch_alethe::resolve_obligation(
                                    &lowered.obligations,
                                    ge.obligation.as_deref(),
                                )
                                .map_err(|er| {
                                    EarlyGateError::Diagnostics {
                                        sm: true,
                                        diags: vec![Diagnostic::new(
                                            DiagCode::E0301KernelAdmission,
                                            er.to_string(),
                                            None,
                                        )],
                                    }
                                })?;
                                match vouch_alethe::reconstruct_for_obligation(
                                    &gsrc,
                                    module,
                                    &lowered.lowered,
                                    &prefix_adm,
                                    gob,
                                ) {
                                    Ok(rec) => {
                                        ob_per_idx.push((gidx, gob.id.clone()));
                                        merged_theorems.extend(rec.proof_module.theorems);
                                    }
                                    Err(er) if er.is_unknown() => {
                                        group_unknown = Some(er.to_string());
                                        break;
                                    }
                                    Err(er) => {
                                        return Err(EarlyGateError::Diagnostics {
                                            sm: true,
                                            diags: vec![Diagnostic::new(
                                                DiagCode::E0301KernelAdmission,
                                                er.to_string(),
                                                None,
                                            )],
                                        });
                                    }
                                }
                            }
                            if let Some(reason) = group_unknown {
                                Err(reason)
                            } else {
                                let merged_pm = ProofModule {
                                    module_name: format!("alethe::gate::{tname}"),
                                    helper_defs: Vec::new(),
                                    lemmas: Vec::new(),
                                    theorems: merged_theorems,
                                };
                                let (adm, all_certs) = admit_env_with_proof_module(
                                    &lowered.lowered.env,
                                    &lowered.obligations,
                                    &merged_pm,
                                    fuel,
                                    "alethe-reconstructed",
                                )
                                .map_err(|ke| match ke {
                                    KernelError::GoalBindingMismatch { reason } => {
                                        EarlyGateError::Divergence(reason)
                                    }
                                    other => EarlyGateError::Diagnostics {
                                        sm: true,
                                        diags: vec![Diagnostic::new(
                                            DiagCode::E0301KernelAdmission,
                                            other.to_string(),
                                            None,
                                        )],
                                    },
                                })?;
                                for (gidx, oid) in ob_per_idx {
                                    let subset: Vec<UniversalCertificate> = all_certs
                                        .iter()
                                        .filter(|c| c.obligation_id.as_ref() == Some(&oid))
                                        .cloned()
                                        .collect();
                                    for c in &subset {
                                        if let Err(bind_err) =
                                            vouch_proof::verify_universal_cert_binding_with_source(
                                                c,
                                                &adm,
                                                &lowered.obligations,
                                                lowered.lowered.target_def,
                                                None,
                                                Some("alethe-reconstructed"),
                                            )
                                        {
                                            return Err(EarlyGateError::Divergence(bind_err));
                                        }
                                    }
                                    merged_alethe_results.insert(gidx, (adm.clone(), subset));
                                }
                                Ok(merged_alethe_results.remove(&idx).unwrap())
                            }
                        }
                        Err(e) => {
                            return Err(EarlyGateError::Diagnostics {
                                sm: true,
                                diags: vec![Diagnostic::new(
                                    DiagCode::E0301KernelAdmission,
                                    e.to_string(),
                                    None,
                                )],
                            });
                        }
                    }
                };
                (fid, tname.clone(), lowered, res)
            }
        };

        // Optional `.vcert` file hash & exact certificate binding check.
        let cert_bytes_and_hash = if let Some(cp) = &cert_resolved_opt {
            let bytes = fs::read(cp).map_err(|e| {
                EarlyGateError::Divergence(format!(
                    "expected certificate file '{}' could not be read: {e}",
                    cp.display()
                ))
            })?;
            let hash = sha256_hex(&bytes);
            Some((cp.clone(), hash))
        } else {
            None
        };

        match fresh_res {
            Ok((adm, certs)) => {
                if let Some((cp, _)) = &cert_bytes_and_hash {
                    let loaded_certs = vouch_proof::read_universal_certs(cp)
                        .map_err(EarlyGateError::Divergence)?;
                    if loaded_certs.len() != certs.len() {
                        return Err(EarlyGateError::Divergence(format!(
                            "certificate count mismatch in '{}': file has {}, freshly verified proof produced {}",
                            cp.display(),
                            loaded_certs.len(),
                            certs.len()
                        )));
                    }
                    let expected_src = match entry.kind {
                        ProofKindConfig::Vpf => "vpf",
                        ProofKindConfig::Alethe => "alethe-reconstructed",
                    };
                    for (lc, fc) in loaded_certs.iter().zip(&certs) {
                        if let Err(bind_err) =
                            vouch_proof::verify_universal_cert_binding_with_source(
                                lc,
                                &adm,
                                &lowered_with_ob.obligations,
                                lowered_with_ob.lowered.target_def,
                                Some(&fc.proof_digest),
                                Some(expected_src),
                            )
                        {
                            return Err(EarlyGateError::Divergence(bind_err));
                        }
                        if lc != fc {
                            return Err(EarlyGateError::Divergence(format!(
                                "certificate '{}' in '{}' does not match freshly proved certificate",
                                lc.theorem_id,
                                cp.display()
                            )));
                        }
                    }
                }

                let mut tcb_assumptions = Vec::new();
                let mut external_assumptions = Vec::new();
                let mut tcb_seen = BTreeSet::new();
                let mut ext_seen = BTreeSet::new();
                let cert_sha = cert_bytes_and_hash.as_ref().map(|(_, h)| h.clone());

                for c in &certs {
                    let (tcb, ext, _) = classify_cert_assumptions(c, &config.assumptions.allowed);
                    for t in tcb {
                        if tcb_seen.insert(t.clone()) {
                            tcb_assumptions.push(t);
                        }
                    }
                    for e in ext {
                        if ext_seen.insert(e.clone()) {
                            external_assumptions.push(e);
                        }
                    }
                    lock_entries.push(CertLockEntry {
                        kind: entry.kind.as_str().to_string(),
                        proof_path: rel_proof_path.clone(),
                        proof_sha256: proof_sha256.clone(),
                        cert_path: rel_cert_path.clone(),
                        cert_sha256: cert_sha.clone(),
                        vcl_version: c.vcl_version.clone(),
                        theorem_id: c.theorem_id.clone(),
                        property_kind: c.property_kind.to_string(),
                        obligation_id: c.obligation_id.as_ref().map(ObligationId::display_id),
                        obligation_digest: c.obligation_digest.clone(),
                        target_name: c.target_name.clone(),
                        target_version: c.target_version.clone(),
                        target_digest: c.target_digest.clone(),
                        env_digest: c.env_digest.clone(),
                        proof_digest: c.proof_digest.clone(),
                        proved_proposition: c.proved_proposition.clone(),
                        proof_source: c.proof_source.clone(),
                        assumptions: c.assumptions.clone(),
                    });
                }

                admitted_by_fn.insert(target_fn_id, adm);
                proof_reports.push(ProofReplayReport {
                    kind: entry.kind.as_str().to_string(),
                    path: rel_proof_path,
                    proof_sha256,
                    cert_path: rel_cert_path,
                    cert_sha256: cert_sha,
                    status: "UniversalProved".to_string(),
                    target: Some(target_name),
                    certificates: certs.len(),
                    external_assumptions,
                    tcb_assumptions,
                    reason: None,
                });
                universal_certs.extend(certs);
            }
            Err(unknown_reason) => {
                if let Some((cp, _)) = &cert_bytes_and_hash {
                    return Err(EarlyGateError::Divergence(format!(
                        "certificate '{}' exists, but proof '{}' failed with Unknown ({unknown_reason})",
                        cp.display(),
                        proof_path.display()
                    )));
                }
                proof_reports.push(ProofReplayReport {
                    kind: entry.kind.as_str().to_string(),
                    path: rel_proof_path,
                    proof_sha256,
                    cert_path: rel_cert_path,
                    cert_sha256: None,
                    status: "Unknown".to_string(),
                    target: Some(target_name),
                    certificates: 0,
                    external_assumptions: Vec::new(),
                    tcb_assumptions: Vec::new(),
                    reason: Some(unknown_reason),
                });
            }
        }
    }

    Ok(ReplayOutputs {
        proof_reports,
        lock_entries,
        universal_certs,
        admitted_by_fn,
    })
}

// ============================================================================
// Per-Target Evaluation & Non-Hierarchical Gate Evaluation
// ============================================================================

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum ClosedDecStatus {
    ProvedClosed,
    TestedSirOnly,
    Falsified,
    Unknown,
}

struct TargetEvalState {
    target_name: String,
    bound_contract_id: Option<ContractId>,
    has_verify_policy: bool,
    has_via: bool,
    target_admitted: bool,
    admission_note: Option<String>,
    obligations: Vec<ProofObligation>,
    unsupported_obligations: Vec<String>,
    proved_obligations: BTreeMap<ObligationId, UniversalCertificate>,
    unproved_obligation_ids: Vec<String>,
    decision_statuses: BTreeMap<String, ClosedDecStatus>,
    decision_notes: BTreeMap<String, String>,
    corpus_replayed: u64,
    corpus_falsified: bool,
    bounded_domain_checked: bool,
    domain_report: Option<CheckReport>,
    smoke_samples_ran: bool,
    raw_candidate_falsified: bool,
    globally_blocked_by_falsified: bool,
    falsified_reason: Option<String>,
}

impl TargetEvalState {
    fn to_summary(&self) -> TargetSummary {
        TargetSummary {
            target: self.target_name.clone(),
            admitted: self.target_admitted,
            admission_note: self.admission_note.clone(),
            corpus_replayed: self.corpus_replayed,
            corpus_falsified: self.corpus_falsified,
            decisions_checked: self.decision_statuses.len() as u64,
            bounded_domain_checked: self.bounded_domain_checked,
            has_verify_policy: self.has_verify_policy,
            has_via: self.has_via,
            unproved_obligations: self.unproved_obligation_ids.clone(),
            unsupported_obligations: self.unsupported_obligations.clone(),
        }
    }
}

fn resolve_target_fn_ref<'a>(module: &'a SirModule, name: &str) -> Option<&'a SirFunction> {
    if let Some(f) = module.find_function(name) {
        return Some(f);
    }
    if let Some(c) = module.find_contract(name)
        && let Some(fid) = c.spec_body_fn
    {
        return module.function(fid);
    }
    None
}

#[allow(clippy::too_many_arguments)]
fn evaluate_target_state(
    target_name: &str,
    module: &SirModule,
    sm: &SourceMap,
    replay_out: &ReplayOutputs,
    corpus_cases: &[CorpusCase],
    domain_raw: Option<&str>,
    domain_matched_any_target: &mut bool,
    first_domain_err: &mut Option<Diagnostic>,
    fuel: u64,
) -> Result<TargetEvalState, EarlyGateError> {
    let target_fn_opt = resolve_target_fn_ref(module, target_name);
    let contract_opt = module.find_contract(target_name);
    if target_fn_opt.is_none() && contract_opt.is_none() {
        return Err(EarlyGateError::Diagnostics {
            sm: true,
            diags: vec![Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!("unknown gate target '{target_name}'"),
                None,
            )],
        });
    }

    let Some(target_fn) = target_fn_opt else {
        // Abstract contract with no executable `spec` body or candidate function.
        let c = contract_opt.expect("checked above");
        let unsupported = c
            .pointwise_laws
            .iter()
            .chain(&c.cross_input_laws)
            .filter_map(|&lid| module.law(lid).map(|l| format!("law {}", l.name)))
            .collect();
        return Ok(TargetEvalState {
            target_name: target_name.to_string(),
            bound_contract_id: Some(c.id),
            has_verify_policy: false,
            has_via: false,
            target_admitted: false,
            admission_note: Some(format!(
                "abstract contract '{target_name}' has no executable candidate body"
            )),
            obligations: Vec::new(),
            unsupported_obligations: unsupported,
            proved_obligations: BTreeMap::new(),
            unproved_obligation_ids: Vec::new(),
            decision_statuses: BTreeMap::new(),
            decision_notes: BTreeMap::new(),
            corpus_replayed: 0,
            corpus_falsified: false,
            bounded_domain_checked: false,
            domain_report: None,
            smoke_samples_ran: false,
            raw_candidate_falsified: false,
            globally_blocked_by_falsified: false,
            falsified_reason: None,
        });
    };

    let bound_contract_id = match target_fn.role {
        FnRole::Candidate(cid) | FnRole::SpecBody(cid) => Some(cid),
        FnRole::Standalone => None,
    };
    let bound_contract = bound_contract_id.and_then(|cid| module.contract(cid));

    // 1. Lower to VCL & inspect kernel admission status.
    let mut lowered_opt: Option<LoweredTargetWithObligations> = None;
    let mut admitted_base: Option<AdmittedEnv> = None;
    let target_admitted;
    let mut admission_note: Option<String> = None;

    match lower_function_env_with_obligations(module, sm, target_fn.id) {
        Ok(l) => {
            if let Some(adm) = replay_out.admitted_by_fn.get(&target_fn.id) {
                admitted_base = Some(adm.clone());
                target_admitted = true;
            } else {
                match admit_env(&l.lowered.env) {
                    Ok(adm) => {
                        admitted_base = Some(adm);
                        target_admitted = true;
                    }
                    Err(KernelError::UnresolvedCheckedConstruct { def, pred, .. }) => {
                        admitted_base = admit_prefix_for_obligations(&l.lowered.env).ok();
                        target_admitted = false;
                        admission_note =
                            Some(format!("unresolved CheckedConstruct '{pred}' in '{def}'"));
                    }
                    Err(
                        err @ (KernelError::UnresolvedDomainCheck { .. }
                        | KernelError::UnresolvedCalleePrecondition { .. }),
                    ) => {
                        target_admitted = false;
                        admission_note = Some(err.to_string());
                    }
                    Err(other) => {
                        target_admitted = false;
                        admission_note = Some(other.to_string());
                    }
                }
            }
            lowered_opt = Some(l);
        }
        Err(LowerError::PlainFunctionNotAdmissible { .. }) => {
            target_admitted = false;
            admission_note = Some(format!(
                "function '{}' is plain `fn` (not `total fn` / `pure fn`) and not admitted to VCL",
                target_fn.name
            ));
        }
        Err(e) => {
            target_admitted = false;
            admission_note = Some(e.to_string());
        }
    }

    // 2. Match verified universal certificates against source obligations.
    let mut proved_obligations: BTreeMap<ObligationId, UniversalCertificate> = BTreeMap::new();
    let mut unproved_obligation_ids: Vec<String> = Vec::new();
    let mut obligations: Vec<ProofObligation> = Vec::new();
    let mut unsupported_obligations: Vec<String> = Vec::new();

    if let Some(l) = &lowered_opt {
        obligations = l.obligations.clone();
        unsupported_obligations = l
            .unsupported_obligations
            .iter()
            .map(|u| u.law_name.clone())
            .collect();

        if target_admitted && let Some(adm) = &admitted_base {
            for ob in &l.obligations {
                let ob_digest = compute_obligation_digest(adm, ob);
                let matched = replay_out.universal_certs.iter().find(|c| {
                    c.property_kind != PropertyKind::UserTheorem
                        && (c.target_def == l.lowered.target_def
                            || (c.property_kind == PropertyKind::CheckedConstruct
                                && ob.target_def == c.target_def))
                        && c.obligation_id.as_ref() == Some(&ob.id)
                        && c.obligation_digest.as_deref() == Some(ob_digest.as_str())
                });
                if let Some(cert) = matched {
                    proved_obligations.insert(ob.id.clone(), cert.clone());
                } else {
                    unproved_obligation_ids.push(ob.id.display_id());
                }
            }
        } else {
            for ob in &l.obligations {
                unproved_obligation_ids.push(ob.id.display_id());
            }
        }

        // Also record `ensures`/`laws` that failed lowering when `!target_admitted` or unsupported.
        if let Some(c) = bound_contract {
            for law in module.laws.iter().filter(|lw| lw.target_contract == c.id) {
                let tracked = l.obligations.iter().any(|o| {
                    o.id.property_kind == PropertyKind::ContractLaw && o.id.law_name == law.name
                });
                if !tracked && !unsupported_obligations.contains(&law.name) {
                    unsupported_obligations.push(law.name.clone());
                }
            }
        }
    } else if let Some(c) = bound_contract {
        for (idx, _) in c.ensures.iter().enumerate() {
            unsupported_obligations.push(format!("ensures_{idx}"));
        }
        for law in module.laws.iter().filter(|lw| lw.target_contract == c.id) {
            unsupported_obligations.push(law.name.clone());
        }
    }

    // 3. Replay `[project].corpus` FIRST (unambiguously identifies corpus-reproduced `Falsified`).
    let budget = SearchBudget {
        fuel_per_eval: fuel,
        ..SearchBudget::default()
    };
    let mut corpus_replayed = 0u64;
    let mut corpus_falsified = false;
    let mut falsified_reason: Option<String> = None;

    if !corpus_cases.is_empty() {
        let corpus_rep =
            check_candidate_with_corpus(module, target_fn, None, None, &[], corpus_cases, budget);
        corpus_replayed = corpus_rep.corpus_replayed;
        if corpus_rep.finding == CheckFinding::Falsified {
            corpus_falsified = true;
            falsified_reason = corpus_rep
                .failure
                .as_ref()
                .map(|f| format!("corpus {} ({})", f.kind, f.condition));
        }
    }

    // 4. Run optional `[project].domain` bounded domain check.
    let mut loaded_domain: Option<(Option<InputDomainSpec>, Option<SamplingProfile>)> = None;
    if let Some(raw) = domain_raw {
        match load_toml_domains(module, raw, &target_fn.params, None) {
            Ok(ld) => {
                *domain_matched_any_target = true;
                loaded_domain = Some((ld.input, ld.sampling));
            }
            Err(d_fn) => {
                if let Some(c) = bound_contract {
                    match load_toml_domains(module, raw, &c.params, None) {
                        Ok(ld) => {
                            *domain_matched_any_target = true;
                            loaded_domain = Some((ld.input, ld.sampling));
                        }
                        Err(_) => {
                            if first_domain_err.is_none() {
                                *first_domain_err = Some(d_fn);
                            }
                        }
                    }
                } else if first_domain_err.is_none() {
                    *first_domain_err = Some(d_fn);
                }
            }
        }
    }

    let (domain_report, bounded_domain_checked, domain_falsified) =
        if let Some((in_dom, samp)) = loaded_domain {
            if in_dom.is_some() || samp.is_some() {
                let rep = check_candidate_with_corpus(
                    module,
                    target_fn,
                    in_dom.as_ref(),
                    samp.as_ref(),
                    &[],
                    &[],
                    budget,
                );
                let bounded_ok = rep.finding == CheckFinding::BoundedPassed
                    && in_dom.is_some()
                    && rep.valid_calls > 0;
                let fals = rep.finding == CheckFinding::Falsified;
                if fals && falsified_reason.is_none() {
                    falsified_reason = rep
                        .failure
                        .as_ref()
                        .map(|f| format!("domain check {} ({})", f.kind, f.condition));
                }
                (Some(rep), bounded_ok, fals)
            } else {
                (None, false, false)
            }
        } else {
            (None, false, false)
        };

    // 5. Dual-evaluate every `DecisionCase` attached to `target_fn`'s contract.
    let (decision_statuses, decision_notes, dec_falsified, dec_fail_msg) =
        evaluate_target_decisions(
            module,
            sm,
            target_fn,
            lowered_opt.as_ref(),
            admitted_base.as_ref(),
            target_admitted,
            fuel,
        )?;
    if dec_falsified && falsified_reason.is_none() {
        falsified_reason = dec_fail_msg;
    }

    let has_verify_policy = target_fn.verify_policy.is_some();
    let raw_candidate_falsified = corpus_falsified || domain_falsified || dec_falsified;
    let globally_blocked_by_falsified =
        corpus_falsified || (!has_verify_policy && (domain_falsified || dec_falsified));
    let smoke_samples_ran = corpus_replayed > 0
        || domain_report
            .as_ref()
            .is_some_and(|r| r.valid_calls > 0 || r.decisions_checked > 0)
        || !decision_statuses.is_empty();

    Ok(TargetEvalState {
        target_name: target_name.to_string(),
        bound_contract_id,
        has_verify_policy,
        has_via: target_fn.via.is_some(),
        target_admitted,
        admission_note,
        obligations,
        unsupported_obligations,
        proved_obligations,
        unproved_obligation_ids,
        decision_statuses,
        decision_notes,
        corpus_replayed,
        corpus_falsified,
        bounded_domain_checked,
        domain_report,
        smoke_samples_ran,
        raw_candidate_falsified,
        globally_blocked_by_falsified,
        falsified_reason,
    })
}

type DecisionEvalOutcome = (
    BTreeMap<String, ClosedDecStatus>,
    BTreeMap<String, String>,
    bool,
    Option<String>,
);

fn evaluate_target_decisions(
    module: &SirModule,
    sm: &SourceMap,
    target_fn: &SirFunction,
    lowered_opt: Option<&LoweredTargetWithObligations>,
    admitted_base: Option<&AdmittedEnv>,
    target_admitted: bool,
    fuel: u64,
) -> Result<DecisionEvalOutcome, EarlyGateError> {
    let mut statuses = BTreeMap::new();
    let mut notes = BTreeMap::new();
    let mut any_falsified = false;
    let mut first_fail_msg = None;

    let bound_contract = match target_fn.role {
        FnRole::Candidate(cid) | FnRole::SpecBody(cid) => module.contract(cid),
        FnRole::Standalone => None,
    };
    let Some(contract) = bound_contract else {
        return Ok((statuses, notes, false, None));
    };
    let decs: Vec<&DecisionCase> = contract
        .decisions
        .iter()
        .filter_map(|&did| module.decision(did))
        .collect();
    if decs.is_empty() {
        return Ok((statuses, notes, false, None));
    }

    // Prepare VCL goal environment when target was lowered & admitted.
    let mut dec_goals: Vec<(&DecisionCase, Option<LoweredDecisionGoal>)> = Vec::new();
    let mut dec_env_opt = lowered_opt.map(|l| l.lowered.env.clone());
    for dec in &decs {
        if let Some(env) = &mut dec_env_opt {
            match lower_decision_goal_any(module, sm, target_fn, dec, env) {
                Ok(g) => dec_goals.push((dec, Some(g))),
                Err(_) => dec_goals.push((dec, None)),
            }
        } else {
            dec_goals.push((dec, None));
        }
    }

    let admitted_for_decs: Option<AdmittedEnv> = if !target_admitted {
        None
    } else if let Some(env) = &dec_env_opt {
        match admit_env(env) {
            Ok(a) => Some(a),
            Err(_) => admitted_base.cloned(),
        }
    } else {
        admitted_base.cloned()
    };

    let cert_target_def = lowered_opt
        .and_then(|l| l.lowered.via_dec_eval_def.or(Some(l.lowered.target_def)))
        .unwrap_or(DefId(target_fn.id.0));
    let contract_ret_ty = &contract.ret_ty;
    let empty = BTreeMap::new();

    for (dec, lowered_goal_opt) in dec_goals {
        let mut x_sir = Vec::with_capacity(dec.inputs.len());
        let mut eval_err = None;
        for ie in &dec.inputs {
            match evaluate_expr_with_locals(module, ie, &empty, fuel, None) {
                Ok(v) => x_sir.push(v),
                Err(e) => {
                    eval_err = Some(e);
                    break;
                }
            }
        }
        if let Some(e) = eval_err {
            statuses.insert(dec.name.clone(), ClosedDecStatus::Unknown);
            notes.insert(dec.name.clone(), format!("SIR input eval error: {e:?}"));
            continue;
        }

        // 1. Evaluate in SIR (`vouch-explore`).
        let sir_passed = if target_fn.via.is_some() {
            match evaluate_candidate_via(module, target_fn, &x_sir, fuel) {
                Ok(ve) => {
                    if !ve.adapter_ok {
                        notes.insert(
                            dec.name.clone(),
                            ve.failed_condition
                                .unwrap_or_else(|| "AdapterOk violated".to_string()),
                        );
                        Ok(Some((false, None)))
                    } else {
                        let proj = ve.projected.unwrap();
                        let ok = check_sir_expect(module, dec, &proj, fuel)?;
                        if !ok {
                            notes.insert(
                                dec.name.clone(),
                                format!("decision '{}' mismatch: got {proj}", dec.name),
                            );
                        }
                        Ok(Some((ok, Some(proj))))
                    }
                }
                Err(vouch_explore::SirEvalError::DomainError { message, .. }) => {
                    notes.insert(dec.name.clone(), message);
                    Ok(Some((false, None)))
                }
                Err(_) => Ok(None),
            }
        } else {
            match evaluate_function(module, target_fn.id, &x_sir, fuel) {
                Ok((val, _)) => {
                    let ok = check_sir_expect(module, dec, &val, fuel)?;
                    if !ok {
                        notes.insert(
                            dec.name.clone(),
                            format!("decision '{}' mismatch: got {val}", dec.name),
                        );
                    }
                    Ok(Some((ok, Some(val))))
                }
                Err(vouch_explore::SirEvalError::DomainError { message, .. }) => {
                    notes.insert(dec.name.clone(), message);
                    Ok(Some((false, None)))
                }
                Err(_) => Ok(None),
            }
        }?;

        let Some((sir_ok, sir_val_opt)) = sir_passed else {
            statuses.insert(dec.name.clone(), ClosedDecStatus::Unknown);
            notes.insert(dec.name.clone(), "SIR evaluation incomplete".to_string());
            continue;
        };

        // 2. Dual-evaluate in VCL kernel when admitted.
        if let (Some(adm), Some(goal)) = (&admitted_for_decs, &lowered_goal_opt) {
            let (goal_id, vcl_res) = match goal {
                LoweredDecisionGoal::EvalEq(g) => (g.goal_id.as_str(), check_eval_eq(adm, g, fuel)),
                LoweredDecisionGoal::EvalPred(g) => {
                    (g.goal_id.as_str(), check_eval_pred(adm, g, fuel))
                }
            };
            match vcl_res {
                Ok(cert) => {
                    if let Err(bind_err) =
                        verify_certificate_binding(&cert, goal_id, adm, cert_target_def)
                    {
                        return Err(EarlyGateError::Divergence(bind_err));
                    }
                    if !sir_ok {
                        return Err(EarlyGateError::Divergence(format!(
                            "dual-eval divergence on '{}': SIR failed while VCL proved {}",
                            dec.name, cert.canonical_value
                        )));
                    }
                    if let Some(sir_v) = &sir_val_opt {
                        let expected_vcl = if target_fn.via.is_some() {
                            VclValue::Tuple(vec![
                                VclValue::Bool(true),
                                sir_to_vcl_val_in_module(module, sir_v, contract_ret_ty),
                            ])
                        } else {
                            sir_to_vcl_val_in_module(module, sir_v, &target_fn.ret_ty)
                        };
                        if expected_vcl != cert.canonical_value {
                            return Err(EarlyGateError::Divergence(format!(
                                "dual-eval divergence on '{}': SIR={}, VCL={}",
                                dec.name, sir_v, cert.canonical_value
                            )));
                        }
                    }
                    statuses.insert(dec.name.clone(), ClosedDecStatus::ProvedClosed);
                    notes.insert(
                        dec.name.clone(),
                        format!(
                            "goal={} proved closed in SIR + VCL ({})",
                            cert.goal_id, cert.vcl_version
                        ),
                    );
                }
                Err(KernelError::EvalNotEqual { .. }) => {
                    if sir_ok {
                        return Err(EarlyGateError::Divergence(format!(
                            "dual-eval divergence on '{}': SIR passed while VCL rejected",
                            dec.name
                        )));
                    }
                    statuses.insert(dec.name.clone(), ClosedDecStatus::Falsified);
                    any_falsified = true;
                    if first_fail_msg.is_none() {
                        first_fail_msg = notes.get(&dec.name).cloned();
                    }
                }
                Err(KernelError::GoalBindingMismatch { reason }) => {
                    return Err(EarlyGateError::Divergence(reason));
                }
                Err(KernelError::BudgetExhausted { .. }) => {
                    statuses.insert(dec.name.clone(), ClosedDecStatus::Unknown);
                    notes.insert(dec.name.clone(), "VCL budget exhausted".to_string());
                }
                Err(KernelError::StuckDomainError { .. }) => {
                    if sir_ok {
                        return Err(EarlyGateError::Divergence(format!(
                            "dual-eval divergence on '{}': SIR passed while VCL hit StuckDomainError",
                            dec.name
                        )));
                    }
                    statuses.insert(dec.name.clone(), ClosedDecStatus::Falsified);
                    any_falsified = true;
                    if first_fail_msg.is_none() {
                        first_fail_msg = notes.get(&dec.name).cloned();
                    }
                }
                Err(_) => {
                    statuses.insert(dec.name.clone(), ClosedDecStatus::Unknown);
                }
            }
        } else if sir_ok {
            statuses.insert(dec.name.clone(), ClosedDecStatus::TestedSirOnly);
            notes.insert(
                dec.name.clone(),
                "passed in SIR only (target not kernel-admitted)".to_string(),
            );
        } else {
            statuses.insert(dec.name.clone(), ClosedDecStatus::Falsified);
            any_falsified = true;
            if first_fail_msg.is_none() {
                first_fail_msg = notes.get(&dec.name).cloned();
            }
        }
    }

    Ok((statuses, notes, any_falsified, first_fail_msg))
}

fn check_sir_expect(
    module: &SirModule,
    dec: &DecisionCase,
    actual: &SirValue,
    fuel: u64,
) -> Result<bool, EarlyGateError> {
    let empty = BTreeMap::new();
    match &dec.expect {
        DecisionExpect::Exact(exp_expr) => {
            let Ok(exp) = evaluate_expr_with_locals(module, exp_expr, &empty, fuel, None) else {
                return Ok(false);
            };
            Ok(actual == &exp)
        }
        DecisionExpect::Where {
            binder_id,
            predicate,
            ..
        } => {
            let locals = BTreeMap::from([(*binder_id, actual.clone())]);
            match evaluate_expr_with_locals(module, predicate, &locals, fuel, None) {
                Ok(SirValue::Bool(b)) => Ok(b),
                _ => Ok(false),
            }
        }
    }
}

fn evaluate_gate_rule(
    gate: &GateDeclConfig,
    state: &TargetEvalState,
    module: &SirModule,
) -> Result<GateResult, Diagnostic> {
    let prop = gate.property.trim();
    let bound_contract = state.bound_contract_id.and_then(|cid| module.contract(cid));

    let make_res =
        |primary: EvidenceKind, observed: Vec<EvidenceKind>, detail: String, deps: Vec<String>| {
            let observed_core: Vec<self_gate_policy::EvidenceKind> =
                observed.iter().map(|ev| ev.to_self_core()).collect();
            let allowed_core: Vec<self_gate_policy::AllowEvidence> = gate
                .allow_evidence
                .iter()
                .map(|al| al.to_self_core())
                .collect();
            let satisfied = self_gate_policy::gate_satisfied(
                state.globally_blocked_by_falsified,
                &observed_core,
                &allowed_core,
            );
            GateResult {
                target: state.target_name.clone(),
                property: gate.property.clone(),
                required: gate.required,
                allow_evidence: gate.allow_evidence.clone(),
                primary_evidence: primary,
                observed_evidence: observed,
                satisfied,
                target_admitted: state.target_admitted,
                detail,
                dependencies: deps,
            }
        };

    if state.globally_blocked_by_falsified {
        let reason = state
            .falsified_reason
            .as_deref()
            .unwrap_or("reproduced counterexample on target");
        return Ok(make_res(
            EvidenceKind::Falsified,
            vec![EvidenceKind::Falsified],
            format!("blocked by Falsified on '{}': {reason}", state.target_name),
            vec![],
        ));
    }

    if prop == "resource_bound" {
        let mut observed = vec![EvidenceKind::Unknown];
        let detail = if state.smoke_samples_ran {
            observed.push(EvidenceKind::Tested);
            "Heap, stack, and execution-time upper bounds are not proved by VCL (smoke samples executed)"
                .to_string()
        } else {
            "Heap, stack, and execution-time upper bounds are not proved by VCL".to_string()
        };
        return Ok(make_res(EvidenceKind::Unknown, observed, detail, vec![]));
    }

    if prop == "decisions" {
        if state.decision_statuses.is_empty() {
            return Ok(make_res(
                EvidenceKind::Unknown,
                vec![EvidenceKind::Unknown],
                format!("no decisions attached to target '{}'", state.target_name),
                vec![],
            ));
        }
        if state
            .decision_statuses
            .values()
            .any(|s| *s == ClosedDecStatus::Falsified)
        {
            return Ok(make_res(
                EvidenceKind::Falsified,
                vec![EvidenceKind::Falsified],
                "one or more decisions failed".to_string(),
                vec![],
            ));
        }
        if state
            .decision_statuses
            .values()
            .all(|s| *s == ClosedDecStatus::ProvedClosed)
        {
            return Ok(make_res(
                EvidenceKind::ProvedClosed,
                vec![EvidenceKind::ProvedClosed],
                format!(
                    "all {} decision(s) proved closed in SIR + VCL",
                    state.decision_statuses.len()
                ),
                vec![],
            ));
        }
        if state.decision_statuses.values().all(|s| {
            matches!(
                s,
                ClosedDecStatus::ProvedClosed | ClosedDecStatus::TestedSirOnly
            )
        }) {
            return Ok(make_res(
                EvidenceKind::Tested,
                vec![EvidenceKind::Tested],
                "decisions passed in SIR (VCL kernel admission pending)".to_string(),
                vec![],
            ));
        }
        return Ok(make_res(
            EvidenceKind::Unknown,
            vec![EvidenceKind::Unknown],
            "decision evaluation incomplete".to_string(),
            vec![],
        ));
    }

    if let Some(dec_name) = prop.strip_prefix("dec:") {
        let Some(status) = state.decision_statuses.get(dec_name).copied() else {
            return Err(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!(
                    "gate property '{}' references unknown decision '{dec_name}' on target '{}'",
                    gate.property, state.target_name
                ),
                None,
            ));
        };
        let note = state
            .decision_notes
            .get(dec_name)
            .cloned()
            .unwrap_or_default();
        let ev = match status {
            ClosedDecStatus::ProvedClosed => EvidenceKind::ProvedClosed,
            ClosedDecStatus::TestedSirOnly => EvidenceKind::Tested,
            ClosedDecStatus::Falsified => EvidenceKind::Falsified,
            ClosedDecStatus::Unknown => EvidenceKind::Unknown,
        };
        return Ok(make_res(ev, vec![ev], note, vec![]));
    }

    if prop == "adapter_ok" {
        if !state.has_via {
            return Err(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!(
                    "gate property 'adapter_ok' requires target '{}' to use `implements ... via`",
                    state.target_name
                ),
                None,
            ));
        }
        let ob_proved = state
            .obligations
            .iter()
            .find(|o| o.id.property_kind == PropertyKind::AdapterOk)
            .and_then(|o| state.proved_obligations.get(&o.id));
        if let Some(cert) = ob_proved {
            let mut obs = vec![EvidenceKind::Proved];
            if state.has_verify_policy {
                obs.push(EvidenceKind::RuntimeCheckedAdapterOk);
            }
            return Ok(make_res(
                EvidenceKind::Proved,
                obs,
                format!("AdapterOk universally proved (theorem {})", cert.theorem_id),
                cert.rules_used.clone(),
            ));
        }
        if state.has_verify_policy {
            return Ok(make_res(
                EvidenceKind::RuntimeCheckedAdapterOk,
                vec![EvidenceKind::RuntimeCheckedAdapterOk],
                "runtime wrapper enforces `via` guards and frame preservation before commit"
                    .to_string(),
                vec![],
            ));
        }
        if state.raw_candidate_falsified {
            return Ok(make_res(
                EvidenceKind::Falsified,
                vec![EvidenceKind::Falsified],
                state
                    .falsified_reason
                    .clone()
                    .unwrap_or_else(|| "AdapterOk violated".to_string()),
                vec![],
            ));
        }
        if state.bounded_domain_checked {
            return Ok(make_res(
                EvidenceKind::BoundedVerified,
                vec![EvidenceKind::BoundedVerified],
                "AdapterOk checked over explicit finite domain".to_string(),
                vec![],
            ));
        }
        return Ok(make_res(
            EvidenceKind::Unknown,
            vec![EvidenceKind::Unknown],
            "AdapterOk universal obligation not proved".to_string(),
            vec![],
        ));
    }

    if let Some(cs_name) = prop.strip_prefix("checker_soundness:") {
        let alt_ens = format!("ensures_{cs_name}");
        let ob_opt = state.obligations.iter().find(|o| {
            o.id.property_kind == PropertyKind::CheckerSoundness
                && (o.id.law_name == cs_name || o.id.law_name == alt_ens)
        });
        let known_contract_prop = bound_contract.is_some_and(|c| {
            (0..c.ensures.len()).any(|i| {
                let en = format!("ensures_{i}");
                en == cs_name || en == alt_ens
            }) || module
                .laws
                .iter()
                .any(|l| l.target_contract == c.id && l.name == cs_name)
        });
        if ob_opt.is_none() && !known_contract_prop {
            return Err(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!(
                    "gate property '{}' does not match any ensures/law on target '{}'",
                    gate.property, state.target_name
                ),
                None,
            ));
        }
        if !state.has_verify_policy {
            return Ok(make_res(
                EvidenceKind::Unknown,
                vec![EvidenceKind::Unknown],
                format!(
                    "target '{}' has no `@verify` runtime policy",
                    state.target_name
                ),
                vec![],
            ));
        }
        if let Some(ob) = ob_opt
            && let Some(cert) = state.proved_obligations.get(&ob.id)
        {
            return Ok(make_res(
                EvidenceKind::RuntimeCheckedProvedChecker,
                vec![EvidenceKind::RuntimeCheckedProvedChecker],
                format!(
                    "runtime checker soundness universally proved (theorem {})",
                    cert.theorem_id
                ),
                cert.rules_used.clone(),
            ));
        }
        return Ok(make_res(
            EvidenceKind::RuntimeCheckedUnproved,
            vec![EvidenceKind::RuntimeCheckedUnproved],
            "runtime wrapper active, but CheckerSoundness is not universally proved".to_string(),
            vec![],
        ));
    }

    if let Some(law_name) = prop.strip_prefix("law:") {
        let is_declared_law = bound_contract.is_some_and(|c| {
            module
                .laws
                .iter()
                .any(|l| l.target_contract == c.id && l.name == law_name)
        });
        let ob_opt = state
            .obligations
            .iter()
            .find(|o| o.id.property_kind == PropertyKind::ContractLaw && o.id.law_name == law_name);
        if ob_opt.is_none() && !is_declared_law {
            // Fall through if `law:...` is a full ObligationId display_id (e.g. `law:settle/conservation@settle_model`).
            if let Some(full_ob) = state.obligations.iter().find(|o| o.id.display_id() == prop) {
                return eval_single_obligation_gate(full_ob, state, &make_res);
            }
            return Err(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!(
                    "gate property '{}' references unknown law '{law_name}' on target '{}'",
                    gate.property, state.target_name
                ),
                None,
            ));
        }
        if state.raw_candidate_falsified {
            return Ok(make_res(
                EvidenceKind::Falsified,
                vec![EvidenceKind::Falsified],
                state
                    .falsified_reason
                    .clone()
                    .unwrap_or_else(|| format!("law '{law_name}' falsified")),
                vec![],
            ));
        }
        if let Some(ob) = ob_opt
            && let Some(cert) = state.proved_obligations.get(&ob.id)
        {
            return Ok(make_res(
                EvidenceKind::Proved,
                vec![EvidenceKind::Proved],
                format!(
                    "universally proved (theorem {}, obligation {})",
                    cert.theorem_id,
                    ob.id.display_id()
                ),
                cert.rules_used.clone(),
            ));
        }
        // Check if `@verify` has CheckerSoundness for this law.
        if state.has_verify_policy {
            if let Some(cs_ob) = state.obligations.iter().find(|o| {
                o.id.property_kind == PropertyKind::CheckerSoundness && o.id.law_name == law_name
            }) && let Some(cert) = state.proved_obligations.get(&cs_ob.id)
            {
                return Ok(make_res(
                    EvidenceKind::RuntimeCheckedProvedChecker,
                    vec![EvidenceKind::RuntimeCheckedProvedChecker],
                    format!(
                        "runtime checked with proved checker (theorem {})",
                        cert.theorem_id
                    ),
                    cert.rules_used.clone(),
                ));
            }
            return Ok(make_res(
                EvidenceKind::RuntimeCheckedUnproved,
                vec![EvidenceKind::RuntimeCheckedUnproved],
                format!("runtime wrapper active for law '{law_name}' (unproved checker)"),
                vec![],
            ));
        }
        let is_cross = bound_contract.is_some_and(|c| {
            c.cross_input_laws
                .iter()
                .any(|&lid| module.law(lid).is_some_and(|l| l.name == law_name))
        });
        if !is_cross && state.bounded_domain_checked {
            return Ok(make_res(
                EvidenceKind::BoundedVerified,
                vec![EvidenceKind::BoundedVerified],
                format!("law '{law_name}' passed bounded finite input domain"),
                vec![],
            ));
        }
        if state.domain_report.as_ref().is_some_and(|r| {
            r.finding == CheckFinding::BoundedPassed
                && r.cross_laws_checked.iter().any(|n| n == law_name)
        }) {
            return Ok(make_res(
                EvidenceKind::Tested,
                vec![EvidenceKind::Tested],
                format!("cross-input law '{law_name}' sampled (not universally proved)"),
                vec![],
            ));
        }
        let detail = if state.unsupported_obligations.iter().any(|u| u == law_name) {
            format!("law '{law_name}' is unsupported in VCL universal obligations (Unknown)")
        } else {
            state
                .admission_note
                .clone()
                .unwrap_or_else(|| format!("law '{law_name}' is not universally proved"))
        };
        return Ok(make_res(
            EvidenceKind::Unknown,
            vec![EvidenceKind::Unknown],
            detail,
            vec![],
        ));
    }

    if let Some(ens_name) = prop.strip_prefix("ensures:") {
        let alt_ens = format!("ensures_{ens_name}");
        let ob_opt = state.obligations.iter().find(|o| {
            o.id.property_kind == PropertyKind::ContractEnsures
                && (o.id.law_name == ens_name || o.id.law_name == alt_ens)
        });
        let declared_ens = bound_contract.is_some_and(|c| {
            (0..c.ensures.len()).any(|i| {
                let en = format!("ensures_{i}");
                en == ens_name || en == alt_ens
            })
        });
        if ob_opt.is_none() && !declared_ens {
            if let Some(full_ob) = state.obligations.iter().find(|o| o.id.display_id() == prop) {
                return eval_single_obligation_gate(full_ob, state, &make_res);
            }
            return Err(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!(
                    "gate property '{}' references unknown ensures '{ens_name}' on target '{}'",
                    gate.property, state.target_name
                ),
                None,
            ));
        }
        if state.raw_candidate_falsified {
            return Ok(make_res(
                EvidenceKind::Falsified,
                vec![EvidenceKind::Falsified],
                state
                    .falsified_reason
                    .clone()
                    .unwrap_or_else(|| format!("ensures '{ens_name}' falsified")),
                vec![],
            ));
        }
        if let Some(ob) = ob_opt
            && let Some(cert) = state.proved_obligations.get(&ob.id)
        {
            return Ok(make_res(
                EvidenceKind::Proved,
                vec![EvidenceKind::Proved],
                format!("ensures universally proved (theorem {})", cert.theorem_id),
                cert.rules_used.clone(),
            ));
        }
        if state.has_verify_policy {
            if let Some(cs_ob) = state.obligations.iter().find(|o| {
                o.id.property_kind == PropertyKind::CheckerSoundness
                    && (o.id.law_name == ens_name || o.id.law_name == alt_ens)
            }) && let Some(cert) = state.proved_obligations.get(&cs_ob.id)
            {
                return Ok(make_res(
                    EvidenceKind::RuntimeCheckedProvedChecker,
                    vec![EvidenceKind::RuntimeCheckedProvedChecker],
                    format!(
                        "runtime checked with proved checker (theorem {})",
                        cert.theorem_id
                    ),
                    cert.rules_used.clone(),
                ));
            }
            return Ok(make_res(
                EvidenceKind::RuntimeCheckedUnproved,
                vec![EvidenceKind::RuntimeCheckedUnproved],
                "runtime wrapper active (CheckerSoundness unproved)".to_string(),
                vec![],
            ));
        }
        if state.bounded_domain_checked {
            return Ok(make_res(
                EvidenceKind::BoundedVerified,
                vec![EvidenceKind::BoundedVerified],
                format!("ensures '{ens_name}' passed bounded finite input domain"),
                vec![],
            ));
        }
        return Ok(make_res(
            EvidenceKind::Unknown,
            vec![EvidenceKind::Unknown],
            state
                .admission_note
                .clone()
                .unwrap_or_else(|| format!("ensures '{ens_name}' is not universally proved")),
            vec![],
        ));
    }

    if let Some(chk_name) = prop.strip_prefix("checked:") {
        let alt_chk = format!("checked_{chk_name}");
        let ob_opt = state.obligations.iter().find(|o| {
            o.id.property_kind == PropertyKind::CheckedConstruct
                && (o.id.law_name == chk_name || o.id.law_name == alt_chk)
        });
        if ob_opt.is_none() {
            if let Some(full_ob) = state.obligations.iter().find(|o| o.id.display_id() == prop) {
                return eval_single_obligation_gate(full_ob, state, &make_res);
            }
            return Err(Diagnostic::new(
                DiagCode::E0202UnknownSymbol,
                format!(
                    "gate property '{}' references unknown CheckedConstruct '{chk_name}' on target '{}'",
                    gate.property, state.target_name
                ),
                None,
            ));
        }
        let ob = ob_opt.unwrap();
        return eval_single_obligation_gate(ob, state, &make_res);
    }

    if prop == "all_source_obligations" || prop == "*" {
        if state.raw_candidate_falsified {
            return Ok(make_res(
                EvidenceKind::Falsified,
                vec![EvidenceKind::Falsified],
                state
                    .falsified_reason
                    .clone()
                    .unwrap_or_else(|| "target falsified".to_string()),
                vec![],
            ));
        }
        if !state.target_admitted {
            return Ok(make_res(
                EvidenceKind::Unknown,
                vec![EvidenceKind::Unknown],
                state
                    .admission_note
                    .clone()
                    .unwrap_or_else(|| "target not kernel-admitted".to_string()),
                vec![],
            ));
        }
        if !state.unsupported_obligations.is_empty() {
            return Ok(make_res(
                EvidenceKind::Unknown,
                vec![EvidenceKind::Unknown],
                format!(
                    "unsupported universal obligation(s): {}",
                    state.unsupported_obligations.join(", ")
                ),
                vec![],
            ));
        }
        if !state.unproved_obligation_ids.is_empty() {
            return Ok(make_res(
                EvidenceKind::Unknown,
                vec![EvidenceKind::Unknown],
                format!(
                    "{} unproved source obligation(s): {}",
                    state.unproved_obligation_ids.len(),
                    state.unproved_obligation_ids.join(", ")
                ),
                vec![],
            ));
        }
        if state.obligations.is_empty() {
            return Ok(make_res(
                EvidenceKind::Unknown,
                vec![EvidenceKind::Unknown],
                format!("target '{}' has 0 source obligations", state.target_name),
                vec![],
            ));
        }
        return Ok(make_res(
            EvidenceKind::Proved,
            vec![EvidenceKind::Proved],
            format!(
                "all {} source obligation(s) universally proved",
                state.obligations.len()
            ),
            vec![],
        ));
    }

    let stripped = prop.strip_prefix("obligation:").unwrap_or(prop);
    if let Some(ob) = state
        .obligations
        .iter()
        .find(|o| o.id.display_id() == stripped || o.id.theorem_key() == stripped)
    {
        return eval_single_obligation_gate(ob, state, &make_res);
    }

    Err(Diagnostic::new(
        DiagCode::E0202UnknownSymbol,
        format!(
            "unknown gate property '{}' for target '{}'",
            gate.property, state.target_name
        ),
        None,
    ))
}

fn eval_single_obligation_gate(
    ob: &ProofObligation,
    state: &TargetEvalState,
    make_res: &impl Fn(EvidenceKind, Vec<EvidenceKind>, String, Vec<String>) -> GateResult,
) -> Result<GateResult, Diagnostic> {
    if state.raw_candidate_falsified
        && !matches!(
            ob.id.property_kind,
            PropertyKind::CheckerSoundness | PropertyKind::AdapterOk
        )
    {
        return Ok(make_res(
            EvidenceKind::Falsified,
            vec![EvidenceKind::Falsified],
            state
                .falsified_reason
                .clone()
                .unwrap_or_else(|| "target falsified".to_string()),
            vec![],
        ));
    }
    if let Some(cert) = state.proved_obligations.get(&ob.id) {
        let ev = match ob.id.property_kind {
            PropertyKind::CheckerSoundness => EvidenceKind::RuntimeCheckedProvedChecker,
            _ => EvidenceKind::Proved,
        };
        return Ok(make_res(
            ev,
            vec![ev],
            format!(
                "obligation {} proved (theorem {})",
                ob.id.display_id(),
                cert.theorem_id
            ),
            cert.rules_used.clone(),
        ));
    }
    let ev = match ob.id.property_kind {
        PropertyKind::CheckerSoundness if state.has_verify_policy => {
            EvidenceKind::RuntimeCheckedUnproved
        }
        PropertyKind::AdapterOk if state.has_verify_policy => EvidenceKind::RuntimeCheckedAdapterOk,
        _ => EvidenceKind::Unknown,
    };
    let detail = state
        .admission_note
        .clone()
        .unwrap_or_else(|| format!("obligation {} not proved", ob.id.display_id()));
    Ok(make_res(ev, vec![ev], detail, vec![]))
}

// ============================================================================
// Output Rendering
// ============================================================================

#[derive(Serialize)]
struct GateJsonDiagnostic {
    code: String,
    message: String,
    location: Option<SourceLocation>,
}

fn render_gate_diag(
    format: OutputFormat,
    sm: Option<&SourceMap>,
    diags: &[Diagnostic],
) -> CliOutcome {
    match format {
        OutputFormat::Text => {
            let lines: Vec<String> = diags
                .iter()
                .map(|d| match sm {
                    Some(m) => m.format_diagnostic(d),
                    None => format!("error[{}]: {}", d.code, d.message),
                })
                .collect();
            CliOutcome {
                exit_code: 2,
                stdout: String::new(),
                stderr: lines.join("\n") + "\n",
            }
        }
        OutputFormat::Json => {
            let items: Vec<GateJsonDiagnostic> = diags
                .iter()
                .map(|d| GateJsonDiagnostic {
                    code: d.code.to_string(),
                    message: d.message.clone(),
                    location: d.span.and_then(|sp| sm.and_then(|m| m.locate(sp))),
                })
                .collect();
            let payload = serde_json::json!({
                "command": "gate",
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

fn render_gate_divergence(format: OutputFormat, reason: &str) -> CliOutcome {
    match format {
        OutputFormat::Text => CliOutcome {
            exit_code: 4,
            stdout: String::new(),
            stderr: format!("error[CONSISTENCY]: {reason}\n"),
        },
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "command": "gate",
                "finding": "LockOrCertConsistencyError",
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

fn render_early_error(
    format: OutputFormat,
    sm: Option<&SourceMap>,
    err: EarlyGateError,
) -> CliOutcome {
    match err {
        EarlyGateError::Diagnostics { sm: use_sm, diags } => {
            render_gate_diag(format, if use_sm { sm } else { None }, &diags)
        }
        EarlyGateError::Divergence(msg) => render_gate_divergence(format, &msg),
    }
}

fn render_layout_failure(
    format: OutputFormat,
    project: &str,
    config_path: &Path,
    violations: &[LayoutViolation],
) -> CliOutcome {
    match format {
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "command": "gate",
                "project": project,
                "config_path": config_path.display().to_string(),
                "status": "LayoutViolation",
                "layout_checked": true,
                "layout_violations": violations,
                "exit_code": 2,
            });
            CliOutcome {
                exit_code: 2,
                stdout: serde_json::to_string_pretty(&payload).unwrap() + "\n",
                stderr: String::new(),
            }
        }
        OutputFormat::Text => {
            let mut err = String::new();
            use std::fmt::Write;
            let _ = writeln!(
                &mut err,
                "error[LAYOUT]: {} one-way dependency violation(s) in '{}':",
                violations.len(),
                config_path.display()
            );
            for v in violations {
                let _ = writeln!(&mut err, "  - {}", v.message);
            }
            CliOutcome {
                exit_code: 2,
                stdout: String::new(),
                stderr: err,
            }
        }
    }
}

fn render_gate_report(format: OutputFormat, report: &GateReport) -> CliOutcome {
    match format {
        OutputFormat::Json => CliOutcome {
            exit_code: report.exit_code,
            stdout: serde_json::to_string_pretty(report).unwrap() + "\n",
            stderr: String::new(),
        },
        OutputFormat::Text => {
            let mut out = String::new();
            use std::fmt::Write;
            let _ = writeln!(
                &mut out,
                "gate {} [{}] => {} (no_cache={}, lockfile={})",
                report.project,
                report.vcl_version,
                report.status,
                report.no_cache,
                report.lockfile_status
            );
            if !report.disallowed_assumptions.is_empty() {
                let _ = writeln!(
                    &mut out,
                    "  disallowed external assumptions: {}",
                    report.disallowed_assumptions.join(", ")
                );
            }
            for p in &report.proofs {
                let _ = writeln!(
                    &mut out,
                    "  proof {} [{}]: {} (certs={}, sha256={})",
                    p.path,
                    p.kind,
                    p.status,
                    p.certificates,
                    &p.proof_sha256[..p.proof_sha256.len().min(12)]
                );
            }
            for t in &report.targets {
                let _ = writeln!(
                    &mut out,
                    "  target {} [admitted={}, corpus_replayed={}, corpus_falsified={}, decisions={}, bounded={}]",
                    t.target,
                    t.admitted,
                    t.corpus_replayed,
                    t.corpus_falsified,
                    t.decisions_checked,
                    t.bounded_domain_checked
                );
            }
            for g in &report.gates {
                let allowed: Vec<String> =
                    g.allow_evidence.iter().map(ToString::to_string).collect();
                let obs: Vec<String> = g
                    .observed_evidence
                    .iter()
                    .map(ToString::to_string)
                    .collect();
                let _ = writeln!(
                    &mut out,
                    "  [{}] {}::{} => {} (observed=[{}], allowed=[{}], required={}): {}",
                    if g.satisfied { "PASS" } else { "FAIL" },
                    g.target,
                    g.property,
                    g.primary_evidence,
                    obs.join(", "),
                    allowed.join(", "),
                    g.required,
                    g.detail
                );
            }
            CliOutcome {
                exit_code: report.exit_code,
                stdout: out,
                stderr: String::new(),
            }
        }
    }
}

// ============================================================================
// Unit Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;
    use std::sync::atomic::{AtomicU64, Ordering};

    static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

    struct Scratch(PathBuf);

    impl Scratch {
        fn new(tag: &str) -> Self {
            let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir().join(format!(
                "vouch_gate_test_{tag}_{}_{}",
                std::process::id(),
                id
            ));
            let _ = fs::remove_dir_all(&dir);
            fs::create_dir_all(&dir).unwrap();
            Self(dir)
        }

        fn path(&self, rel: &str) -> PathBuf {
            self.0.join(rel)
        }

        fn write(&self, rel: &str, content: &str) -> PathBuf {
            let p = self.0.join(rel);
            if let Some(parent) = p.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::write(&p, content).unwrap();
            p
        }

        fn copy_from_ws(&self, ws_rel: &str, local_rel: &str) -> PathBuf {
            let src = workspace_root().join(ws_rel);
            let dst = self.0.join(local_rel);
            if let Some(parent) = dst.parent() {
                fs::create_dir_all(parent).unwrap();
            }
            fs::copy(&src, &dst).unwrap_or_else(|e| {
                panic!("copy {} -> {}: {e}", src.display(), dst.display());
            });
            dst
        }
    }

    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }

    fn workspace_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .unwrap()
            .parent()
            .unwrap()
            .to_path_buf()
    }

    fn run_gate_json(opts: &GateOptions) -> (i32, serde_json::Value) {
        let out = exec_gate(OutputFormat::Json, opts);
        let val: serde_json::Value = serde_json::from_str(&out.stdout).unwrap_or_else(|e| {
            panic!(
                "expected JSON output (exit={}): {e}\nstdout={}\nstderr={}",
                out.exit_code, out.stdout, out.stderr
            )
        });
        (out.exit_code, val)
    }

    fn setup_settlement_scratch(tag: &str) -> Scratch {
        let tmp = Scratch::new(tag);
        tmp.copy_from_ws("examples/settlement/v1.vch", "v1.vch");
        tmp.copy_from_ws(
            "examples/settlement/decisions/DEC-001.vch",
            "decisions/DEC-001.vch",
        );
        tmp.copy_from_ws(
            "examples/settlement/decisions/DEC-002.vch",
            "decisions/DEC-002.vch",
        );
        tmp.copy_from_ws(
            "examples/settlement/decisions/DEC-003.vch",
            "decisions/DEC-003.vch",
        );
        tmp.copy_from_ws(
            "examples/settlement/proofs/all_laws.vpf",
            "proofs/all_laws.vpf",
        );
        tmp.copy_from_ws(
            "examples/settlement/proofs/conservation.vpf",
            "proofs/conservation.vpf",
        );
        tmp.copy_from_ws("examples/settlement/small.toml", "small.toml");
        tmp
    }

    #[test]
    fn settlement_all_laws_write_lock_validate_and_no_cache() {
        let tmp = setup_settlement_scratch("all_laws_ok");
        let cfg = tmp.write(
            "vouch.toml",
            r#"
[project]
name = "settlement"
files = ["v1.vch"]
decisions = "decisions"
domain = "small.toml"

[layout]
specs = ["v1.vch"]
witnesses = []
src = []
proofs = ["proofs/all_laws.vpf"]

[assumptions]
allowed = []

[[proofs]]
kind = "vpf"
path = "proofs/all_laws.vpf"
target = "settle_model"

[[gates]]
target = "settle_model"
property = "law:conservation"
allow_evidence = ["Proved"]

[[gates]]
target = "settle_model"
property = "law:empty_batch"
allow_evidence = ["Proved"]

[[gates]]
target = "settle_model"
property = "law:split_two"
allow_evidence = ["Proved"]

[[gates]]
target = "settle_model"
property = "law:swap_neighbors"
allow_evidence = ["Proved"]

[[gates]]
target = "settle_model"
property = "all_source_obligations"
allow_evidence = ["Proved"]

[[gates]]
target = "settle_model"
property = "decisions"
allow_evidence = ["ProvedClosed"]

[[gates]]
target = "settle_model"
property = "dec:DEC_002"
allow_evidence = ["ProvedClosed"]

[[gates]]
target = "settle_model"
property = "resource_bound"
allow_evidence = ["Tested"]
"#,
        );

        let (c_write, j_write) = run_gate_json(&GateOptions {
            config_path: cfg.clone(),
            write_lock: true,
            ..Default::default()
        });
        assert_eq!(c_write, 0, "write_lock failed: {j_write}");
        assert_eq!(j_write["status"], "GatePassed");
        assert_eq!(j_write["lockfile_status"], "Written");
        assert_eq!(j_write["vcl_version"], VCL_VERSION);

        let lock_raw = fs::read_to_string(tmp.path("vouch.certs.lock")).unwrap();
        let lock_doc: CertsLockFile = toml::from_str(&lock_raw).unwrap();
        assert_eq!(lock_doc.schema, CERTS_LOCK_SCHEMA);
        assert_eq!(lock_doc.vcl_version, VCL_VERSION);
        assert_eq!(lock_doc.entries.len(), 4);

        let (c_val, j_val) = run_gate_json(&GateOptions {
            config_path: cfg.clone(),
            ..Default::default()
        });
        assert_eq!(c_val, 0, "validate failed: {j_val}");
        assert_eq!(j_val["lockfile_status"], "Verified");

        let (c_nc, j_nc) = run_gate_json(&GateOptions {
            config_path: cfg,
            no_cache: true,
            ..Default::default()
        });
        assert_eq!(c_nc, 0, "no_cache failed: {j_nc}");
        assert_eq!(j_nc["lockfile_status"], "VerifiedNoCacheReplay");
        assert_eq!(j_nc["no_cache"], true);
    }

    #[test]
    fn partial_proof_non_hierarchical_evidence_and_resource_bound_fail_closed() {
        let tmp = setup_settlement_scratch("non_hier");
        // 1. `conservation.vpf` only proves conservation; `split_two` and `all_source_obligations` fail.
        // 2. `decisions` with `allow_evidence = ["Proved"]` MUST FAIL (`ProvedClosed` != `Proved`).
        // 3. `resource_bound` with `allow_evidence = ["Proved"]` MUST FAIL.
        // 4. `resource_bound` with `allow_evidence = ["Tested"]` WITHOUT any corpus/domain/decisions MUST FAIL.
        let cfg = tmp.write(
            "vouch.toml",
            r#"
[project]
name = "partial"
files = ["v1.vch"]

[[proofs]]
kind = "vpf"
path = "proofs/conservation.vpf"

[[gates]]
target = "settle_model"
property = "law:conservation"
allow_evidence = ["Proved"]

[[gates]]
target = "settle_model"
property = "law:split_two"
allow_evidence = ["Proved"]

[[gates]]
target = "settle_model"
property = "all_source_obligations"
allow_evidence = ["Proved"]

[[gates]]
target = "settle_model"
property = "resource_bound"
allow_evidence = ["Proved"]

[[gates]]
target = "settle_model"
property = "resource_bound"
allow_evidence = ["Tested"]
"#,
        );
        let (code, j) = run_gate_json(&GateOptions {
            config_path: cfg,
            ..Default::default()
        });
        assert_eq!(code, 1, "expected gate failure: {j}");
        let gates = j["gates"].as_array().unwrap();
        assert_eq!(gates[0]["satisfied"], true);
        assert_eq!(gates[1]["satisfied"], false);
        assert_eq!(gates[2]["satisfied"], false);
        assert_eq!(gates[3]["satisfied"], false);
        assert_eq!(gates[3]["primary_evidence"], "Unknown");
        assert_eq!(gates[4]["satisfied"], false);

        // With decisions loaded: `decisions` with `Proved` fails, `ProvedClosed` passes.
        let cfg_dec = tmp.write(
            "vouch_dec.toml",
            r#"
[project]
name = "dec-non-hier"
files = ["v1.vch"]
decisions = "decisions"

[[gates]]
target = "settle_model"
property = "decisions"
allow_evidence = ["Proved"]

[[gates]]
target = "settle_model"
property = "dec:DEC_001"
allow_evidence = ["ProvedClosed"]
"#,
        );
        let (cd, jd) = run_gate_json(&GateOptions {
            config_path: cfg_dec,
            ..Default::default()
        });
        assert_eq!(cd, 1, "decisions requiring Proved must fail: {jd}");
        assert_eq!(jd["gates"][0]["satisfied"], false);
        assert_eq!(jd["gates"][0]["primary_evidence"], "ProvedClosed");
        assert_eq!(jd["gates"][1]["satisfied"], true);
    }

    #[test]
    fn lockfile_source_proof_and_cert_tampering_exit_4() {
        let tmp = setup_settlement_scratch("tamper");
        // Issue a genuine .vcert first via `prove`.
        let cert_path = tmp.path("certs/all_laws.vcert");
        let prove_out = crate::run_from_iter([
            "vouch",
            "--format",
            "json",
            "prove",
            tmp.path("v1.vch").to_str().unwrap(),
            "--proof",
            tmp.path("proofs/all_laws.vpf").to_str().unwrap(),
            "--cert-out",
            cert_path.to_str().unwrap(),
        ]);
        assert_eq!(prove_out.exit_code, 0, "{}", prove_out.stdout);

        let cfg = tmp.write(
            "vouch.toml",
            r#"
[project]
name = "tamper-test"
files = ["v1.vch"]

[[proofs]]
kind = "vpf"
path = "proofs/all_laws.vpf"
cert = "certs/all_laws.vcert"

[[gates]]
target = "settle_model"
property = "law:conservation"
allow_evidence = ["Proved"]
"#,
        );

        let (cw, _) = run_gate_json(&GateOptions {
            config_path: cfg.clone(),
            write_lock: true,
            ..Default::default()
        });
        assert_eq!(cw, 0);

        let lock_path = tmp.path("vouch.certs.lock");
        let orig_lock = fs::read_to_string(&lock_path).unwrap();

        // 1. Tamper obligation_digest in lockfile -> exit 4 even with --no-cache.
        let mut tampered_doc: CertsLockFile = toml::from_str(&orig_lock).unwrap();
        tampered_doc.entries[0].obligation_digest = Some("deadbeef".repeat(8));
        fs::write(&lock_path, toml::to_string_pretty(&tampered_doc).unwrap()).unwrap();
        let (c_tamper_nc, j_tamper_nc) = run_gate_json(&GateOptions {
            config_path: cfg.clone(),
            no_cache: true,
            ..Default::default()
        });
        assert_eq!(
            c_tamper_nc, 4,
            "tampered lockfile must exit 4 under --no-cache: {j_tamper_nc}"
        );

        // 2. Tamper vcl_version in lockfile -> exit 4.
        let mut old_ver_doc: CertsLockFile = toml::from_str(&orig_lock).unwrap();
        old_ver_doc.vcl_version = "vcl-k2-v1".to_string();
        fs::write(&lock_path, toml::to_string_pretty(&old_ver_doc).unwrap()).unwrap();
        let (c_ver, _) = run_gate_json(&GateOptions {
            config_path: cfg.clone(),
            ..Default::default()
        });
        assert_eq!(c_ver, 4);

        // Restore valid lockfile, then tamper `.vcert` file -> exit 4.
        fs::write(&lock_path, &orig_lock).unwrap();
        let orig_cert = fs::read_to_string(&cert_path).unwrap();
        fs::write(&cert_path, orig_cert.replace("vcl-k3-v0", "vcl-k2-v2")).unwrap();
        let (c_cert, _) = run_gate_json(&GateOptions {
            config_path: cfg.clone(),
            ..Default::default()
        });
        assert_eq!(c_cert, 4, "legacy/tampered .vcert must exit 4");

        // Restore `.vcert`, then alter source `v1.vch` -> stale lock/cert exit 4.
        fs::write(&cert_path, &orig_cert).unwrap();
        let orig_v1 = fs::read_to_string(tmp.path("v1.vch")).unwrap();
        fs::write(
            tmp.path("v1.vch"),
            format!("{orig_v1}\npub total fn extra_fn(x: Int) -> Int {{ x }}\n"),
        )
        .unwrap();
        // Note: `v1.vch` change won't touch `settle_model` digest unless `settle_model` or its contract changes;
        // edit `settle_model` itself (add harmless `let _k = 0;`) to test semantic digest drift!
        let mutated_v1 = orig_v1.replace(
            "pub total fn settle_model(before: Ledger, txs: List<Transfer>) -> Outcome\n    implements settle\n{",
            "pub total fn settle_model(before: Ledger, txs: List<Transfer>) -> Outcome\n    implements settle\n{\n    let _drift_marker = 0;",
        );
        fs::write(tmp.path("v1.vch"), mutated_v1).unwrap();
        let (c_src, _) = run_gate_json(&GateOptions {
            config_path: cfg,
            ..Default::default()
        });
        assert_eq!(
            c_src, 4,
            "source drift must invalidate lockfile/cert with exit 4"
        );
    }

    #[test]
    fn layout_one_way_dependency_violations_exit_2() {
        // 1. Clean layering: specs <- witnesses <- src passes.
        let tmp_ok = Scratch::new("layout_ok");
        tmp_ok.write(
            "specs/model.vch",
            r#"
pub struct Item { v: Int }
contract positive(x: Item) -> Item
    ensures |r| r.v >= 0
pub total fn spec_pos(x: Item) -> Item implements positive {
    if x.v < 0 { Item { v: 0 } } else { x }
}
"#,
        );
        tmp_ok.write(
            "verify/witnesses/check.vch",
            r#"
pub total fn wit_pos(x: Item, r: Item) -> bool {
    r.v >= 0
}
"#,
        );
        tmp_ok.write(
            "src/fast.vch",
            r#"
pub total fn fast_pos(x: Item) -> Item implements positive {
    spec_pos(x)
}
"#,
        );
        let cfg_ok = tmp_ok.write(
            "vouch.toml",
            r#"
[project]
name = "layered"
files = ["specs/model.vch", "verify/witnesses/check.vch", "src/fast.vch"]

[layout]
specs = ["specs"]
witnesses = ["verify/witnesses"]
src = ["src"]

[[gates]]
target = "spec_pos"
property = "resource_bound"
allow_evidence = ["UnknownAllowed"]
"#,
        );
        let (c_ok, j_ok) = run_gate_json(&GateOptions {
            config_path: cfg_ok,
            ..Default::default()
        });
        assert_eq!(c_ok, 0, "clean layout should pass: {j_ok}");

        // 2. `specs/` calls `src/` -> exit 2 LayoutViolation.
        let tmp_s_src = Scratch::new("layout_s_src");
        tmp_s_src.write(
            "specs/model.vch",
            r#"
contract c(x: Int) -> Int
pub total fn m(x: Int) -> Int implements c { helper_in_src(x) }
"#,
        );
        tmp_s_src.write(
            "src/impl.vch",
            r#"
pub total fn helper_in_src(x: Int) -> Int { x + 1 }
"#,
        );
        let cfg_s_src = tmp_s_src.write(
            "vouch.toml",
            r#"
[project]
name = "bad-s-src"
files = ["specs/model.vch", "src/impl.vch"]

[layout]
specs = ["specs"]
src = ["src"]
"#,
        );
        let (c1, j1) = run_gate_json(&GateOptions {
            config_path: cfg_s_src,
            ..Default::default()
        });
        assert_eq!(c1, 2, "specs -> src must exit 2: {j1}");
        assert_eq!(j1["status"], "LayoutViolation");

        // 3. `specs/` references `witnesses/` -> exit 2 LayoutViolation.
        let tmp_s_w = Scratch::new("layout_s_w");
        tmp_s_w.write(
            "specs/model.vch",
            r#"
pub total fn s(x: Int) -> Int { w_helper(x) }
"#,
        );
        tmp_s_w.write(
            "verify/witnesses/w.vch",
            r#"
pub total fn w_helper(x: Int) -> Int { x }
"#,
        );
        let cfg_s_w = tmp_s_w.write(
            "vouch.toml",
            r#"
[project]
name = "bad-s-w"
files = ["specs/model.vch", "verify/witnesses/w.vch"]

[layout]
specs = ["specs"]
witnesses = ["verify/witnesses"]
"#,
        );
        let (c2, j2) = run_gate_json(&GateOptions {
            config_path: cfg_s_w,
            ..Default::default()
        });
        assert_eq!(c2, 2, "specs -> witnesses must exit 2: {j2}");
        assert_eq!(j2["status"], "LayoutViolation");

        // 4. `witnesses/` references `src/` -> exit 2 LayoutViolation.
        let tmp_w_src = Scratch::new("layout_w_src");
        tmp_w_src.write(
            "specs/model.vch",
            r#"
contract c(x: Int) -> Int
"#,
        );
        tmp_w_src.write(
            "verify/witnesses/w.vch",
            r#"
pub total fn wit(x: Int, r: SrcWrap) -> bool { r.v == x }
"#,
        );
        tmp_w_src.write(
            "src/impl.vch",
            r#"
pub struct SrcWrap { v: Int }
"#,
        );
        let cfg_w_src = tmp_w_src.write(
            "vouch.toml",
            r#"
[project]
name = "bad-w-src"
files = ["specs/model.vch", "verify/witnesses/w.vch", "src/impl.vch"]

[layout]
specs = ["specs"]
witnesses = ["verify/witnesses"]
src = ["src"]
"#,
        );
        let (c3, j3) = run_gate_json(&GateOptions {
            config_path: cfg_w_src,
            ..Default::default()
        });
        assert_eq!(c3, 2, "witnesses -> src must exit 2: {j3}");
        assert_eq!(j3["status"], "LayoutViolation");
    }

    #[test]
    fn assumptions_allowlist_blocks_disallowed_external_axioms() {
        let cert = UniversalCertificate {
            vcl_version: VCL_VERSION.to_string(),
            property_kind: PropertyKind::ContractLaw,
            theorem_id: "t::law".to_string(),
            obligation_id: None,
            obligation_digest: None,
            proved_proposition: "true".to_string(),
            target_def: DefId(0),
            target_name: "t".to_string(),
            target_version: None,
            target_digest: "0".repeat(64),
            env_digest: "0".repeat(64),
            proof_digest: "0".repeat(64),
            scope: "UniversalProved".to_string(),
            assumptions: vec![
                BUILTIN_KERNEL_TCB_ASSUMPTIONS[0].to_string(),
                "ffi:external_oracle_trusted".to_string(),
            ],
            rules_used: vec!["Refl".to_string()],
            proof_source: Some("vpf".to_string()),
        };

        let (_, ext_empty, dis_empty) = classify_cert_assumptions(&cert, &[]);
        assert_eq!(ext_empty, vec!["ffi:external_oracle_trusted"]);
        assert_eq!(dis_empty, vec!["ffi:external_oracle_trusted"]);

        let (_, ext_ok, dis_ok) =
            classify_cert_assumptions(&cert, &["ffi:external_oracle_trusted".to_string()]);
        assert_eq!(ext_ok, vec!["ffi:external_oracle_trusted"]);
        assert!(dis_ok.is_empty());
    }

    #[test]
    fn runtime_checked_witness_and_alethe_and_checked_construct_gates() {
        let tmp = Scratch::new("runtime_alethe");
        tmp.copy_from_ws("examples/plan/v1.vch", "plan/v1.vch");
        tmp.copy_from_ws("examples/plan/candidates.vch", "plan/candidates.vch");
        tmp.copy_from_ws(
            "examples/plan/proofs/checker_soundness.vpf",
            "plan/proofs/checker_soundness.vpf",
        );

        // 1. Without soundness proof: `RuntimeCheckedUnproved`.
        let cfg_unproved = tmp.write(
            "vouch_unproved.toml",
            r#"
[project]
name = "plan-unproved"
files = ["plan/v1.vch", "plan/candidates.vch"]

[[gates]]
target = "plan_buggy_overdraft"
property = "checker_soundness:ensures_0"
allow_evidence = ["RuntimeCheckedProvedChecker"]
"#,
        );
        let (cu, ju) = run_gate_json(&GateOptions {
            config_path: cfg_unproved,
            ..Default::default()
        });
        assert_eq!(cu, 1, "{ju}");
        assert_eq!(ju["gates"][0]["primary_evidence"], "RuntimeCheckedUnproved");

        // 2. With soundness proof: `RuntimeCheckedProvedChecker` passes, `RuntimeCheckedUnproved` fails (no hierarchy!).
        let cfg_proved = tmp.write(
            "vouch_proved.toml",
            r#"
[project]
name = "plan-proved"
files = ["plan/v1.vch", "plan/candidates.vch"]

[[proofs]]
kind = "vpf"
path = "plan/proofs/checker_soundness.vpf"

[[gates]]
target = "plan_buggy_overdraft"
property = "checker_soundness:ensures_0"
allow_evidence = ["RuntimeCheckedProvedChecker"]

[[gates]]
target = "plan_buggy_overdraft"
property = "checker_soundness:ensures_0"
allow_evidence = ["RuntimeCheckedUnproved"]
required = false
"#,
        );
        let (cp, jp) = run_gate_json(&GateOptions {
            config_path: cfg_proved,
            ..Default::default()
        });
        assert_eq!(cp, 0, "{jp}");
        assert_eq!(jp["gates"][0]["satisfied"], true);
        assert_eq!(
            jp["gates"][0]["primary_evidence"],
            "RuntimeCheckedProvedChecker"
        );
        assert_eq!(jp["gates"][1]["satisfied"], false);

        // 3. CheckedConstruct via `.vpf` + `.alethe` (`examples/checked/v1.vch`).
        tmp.copy_from_ws("examples/checked/v1.vch", "checked/v1.vch");
        tmp.copy_from_ws(
            "examples/checked/proofs/checked_sorted.vpf",
            "checked/proofs/checked_sorted.vpf",
        );
        tmp.copy_from_ws(
            "examples/checked/proofs/clamp_nonneg.alethe",
            "checked/proofs/clamp_nonneg.alethe",
        );
        let cfg_chk = tmp.write(
            "vouch_checked.toml",
            r#"
[project]
name = "checked"
files = ["checked/v1.vch"]

[[proofs]]
kind = "vpf"
path = "checked/proofs/checked_sorted.vpf"

[[proofs]]
kind = "alethe"
path = "checked/proofs/clamp_nonneg.alethe"
target = "clamp_nonneg"
obligation = "checked:clamp_nonneg/checked_0@clamp_nonneg"

[[gates]]
target = "pair_sorted"
property = "checked:checked_0"
allow_evidence = ["Proved"]

[[gates]]
target = "pair_sorted"
property = "all_source_obligations"
allow_evidence = ["Proved"]

[[gates]]
target = "clamp_nonneg"
property = "checked:checked_0"
allow_evidence = ["Proved"]
"#,
        );
        let (cc, jc) = run_gate_json(&GateOptions {
            config_path: cfg_chk,
            write_lock: true,
            ..Default::default()
        });
        assert_eq!(cc, 0, "{jc}");
        assert_eq!(jc["lockfile_status"], "Written");
    }

    #[test]
    fn corpus_falsified_blocks_all_gates_and_unadmitted_target_never_proved() {
        let tmp = Scratch::new("falsified_unadmitted");
        tmp.write(
            "src.vch",
            r#"
contract abs(x: Int) -> Int
    ensures |y| y >= 0

pub total fn abs_bad(x: Int) -> Int implements abs { x }

pub total fn div_unsafe(a: Int, b: Int) -> Int {
    a / b
}
"#,
        );
        // Generate a real `.vcases.json` corpus via `falsify`.
        let corpus_path = tmp.path("corpus/abs.vcases.json");
        let f_out = crate::run_from_iter([
            "vouch",
            "--format",
            "json",
            "falsify",
            tmp.path("src.vch").to_str().unwrap(),
            "--target",
            "abs_bad",
            "--input",
            "x=-3..=3",
            "--corpus",
            corpus_path.to_str().unwrap(),
        ]);
        assert_eq!(f_out.exit_code, 1, "{}", f_out.stdout);

        let cfg = tmp.write(
            "vouch.toml",
            r#"
[project]
name = "falsify-block"
files = ["src.vch"]
corpus = "corpus/abs.vcases.json"

[[gates]]
target = "abs_bad"
property = "resource_bound"
allow_evidence = ["UnknownAllowed"]

[[gates]]
target = "div_unsafe"
property = "resource_bound"
allow_evidence = ["Proved"]
required = false
"#,
        );
        let (cg, jg) = run_gate_json(&GateOptions {
            config_path: cfg,
            ..Default::default()
        });
        assert_eq!(
            cg, 1,
            "corpus falsified must block all gates on abs_bad: {jg}"
        );
        assert_eq!(jg["gates"][0]["primary_evidence"], "Falsified");
        assert_eq!(jg["gates"][0]["satisfied"], false);
        assert_eq!(jg["targets"][1]["admitted"], false);
    }

    #[test]
    fn alethe_unknown_cannot_grant_proved_or_write_lock() {
        let tmp = Scratch::new("alethe_unknown");
        tmp.copy_from_ws("examples/abs/strict.vch", "strict.vch");
        tmp.write(
            "proofs/hole.alethe",
            r#"
unsat
(
  (assume a0 (not (>= (abs_ok x) 0)))
  (step t1 (cl) :rule trust)
)
"#,
        );
        let cfg = tmp.write(
            "vouch.toml",
            r#"
[project]
name = "alethe-unknown"
files = ["strict.vch"]

[[proofs]]
kind = "alethe"
path = "proofs/hole.alethe"
target = "abs_ok"
obligation = "ensures:abs/ensures_0@abs_ok"

[[gates]]
target = "abs_ok"
property = "ensures:ensures_0"
allow_evidence = ["Proved"]
"#,
        );
        let (cw, jw) = run_gate_json(&GateOptions {
            config_path: cfg.clone(),
            write_lock: true,
            ..Default::default()
        });
        assert_eq!(cw, 1, "{jw}");
        assert_eq!(jw["lockfile_status"], "RefusedWrite");
        assert!(!tmp.path("vouch.certs.lock").exists());
        assert_eq!(jw["proofs"][0]["status"], "Unknown");
        assert_eq!(jw["gates"][0]["primary_evidence"], "Unknown");
    }

    #[test]
    fn runtime_checked_adapter_ok_bounded_verified_and_text_output() {
        let tmp = Scratch::new("adapter_ok_bounded");
        tmp.copy_from_ws("examples/settlement/v1.vch", "v1.vch");
        tmp.copy_from_ws("examples/settlement/fast.vch", "fast.vch");
        tmp.copy_from_ws("examples/settlement/verified.vch", "verified.vch");
        tmp.copy_from_ws(
            "examples/settlement/decisions/DEC-003.vch",
            "decisions/DEC-003.vch",
        );
        tmp.copy_from_ws("examples/settlement/small.toml", "small.toml");

        let cfg = tmp.write(
            "vouch.toml",
            r#"
[project]
name = "settlement-runtime"
files = ["v1.vch", "fast.vch", "verified.vch"]
decisions = "decisions"
domain = "small.toml"

[[gates]]
target = "settle_batch_guarded"
property = "adapter_ok"
allow_evidence = ["RuntimeCheckedAdapterOk"]

[[gates]]
target = "settle_batch_guarded"
property = "adapter_ok"
allow_evidence = ["Proved"]
required = false

[[gates]]
target = "settle_model"
property = "law:conservation"
allow_evidence = ["BoundedVerified"]
"#,
        );
        let opts = GateOptions {
            config_path: cfg,
            ..Default::default()
        };
        let (code, j) = run_gate_json(&opts);
        assert_eq!(code, 0, "{j}");
        assert_eq!(j["gates"][0]["satisfied"], true);
        assert_eq!(j["gates"][0]["primary_evidence"], "RuntimeCheckedAdapterOk");
        assert_eq!(j["gates"][1]["satisfied"], false);
        assert_eq!(j["gates"][2]["satisfied"], true);
        assert_eq!(j["gates"][2]["primary_evidence"], "BoundedVerified");

        let text = exec_gate(OutputFormat::Text, &opts);
        assert_eq!(text.exit_code, 0);
        assert!(text.stdout.contains("GatePassed"));
        assert!(text.stdout.contains("RuntimeCheckedAdapterOk"));
        assert!(text.stdout.contains("BoundedVerified"));
    }
}
