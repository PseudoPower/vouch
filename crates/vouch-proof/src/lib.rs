#![forbid(unsafe_code)]

mod ast;
mod compiler;
mod lexer;
mod lia;
mod parser;

use std::fmt;
use std::fs;
use std::path::Path;

use vouch_front::span::SourceMap;
use vouch_kernel::{
    AdmittedEnv, DefId, KernelError, ProofModule, ProofObligation, PropertyKind,
    UniversalCertificate, VCL_VERSION, admit_env_with_proof_module, admit_prefix_for_obligations,
    compute_obligation_digest,
};
use vouch_lower::{
    LowerError, LoweredEnv, UnsupportedObligation, lower_function_env_with_obligations,
};
use vouch_sir::{SirFnId, SirModule};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VpfError {
    pub message: String,
    pub line: Option<usize>,
    pub column: Option<usize>,
}

impl VpfError {
    pub fn new(message: impl Into<String>) -> Self {
        Self {
            message: message.into(),
            line: None,
            column: None,
        }
    }

    pub fn at(message: impl Into<String>, line: usize, column: usize) -> Self {
        Self {
            message: message.into(),
            line: Some(line),
            column: Some(column),
        }
    }
}

impl fmt::Display for VpfError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match (self.line, self.column) {
            (Some(l), Some(c)) => write!(f, "vpf error at {l}:{c}: {}", self.message),
            (Some(l), None) => write!(f, "vpf error at line {l}: {}", self.message),
            _ => write!(f, "vpf error: {}", self.message),
        }
    }
}

impl std::error::Error for VpfError {}

#[derive(Debug, Clone)]
pub enum ProveError {
    Vpf(VpfError),
    TargetNotFound { name: String },
    Lower(LowerError),
    Admit(KernelError),
    Kernel(KernelError),
}

impl fmt::Display for ProveError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            ProveError::Vpf(e) => write!(f, "{e}"),
            ProveError::TargetNotFound { name } => {
                write!(f, "proof target function '{name}' not found in module")
            }
            ProveError::Lower(e) => write!(f, "lowering failed: {e}"),
            ProveError::Admit(e) => write!(f, "kernel admission failed: {e}"),
            ProveError::Kernel(e) => write!(f, "kernel proof verification failed: {e}"),
        }
    }
}

impl std::error::Error for ProveError {}

impl From<VpfError> for ProveError {
    fn from(err: VpfError) -> Self {
        ProveError::Vpf(err)
    }
}

#[derive(Debug, Clone)]
pub struct CompiledVpf {
    pub target_name: String,
    pub proof_module: ProofModule,
}

pub struct ProveOutput {
    pub compiled: CompiledVpf,
    pub lowered: LoweredEnv,
    pub obligations: Vec<ProofObligation>,
    pub unsupported_obligations: Vec<UnsupportedObligation>,
    pub admitted: AdmittedEnv,
    pub certs: Vec<UniversalCertificate>,
}

/// Quickly extract the target function name from a `.vpf` header (`proof_module <name> for <target>`).
pub fn parse_vpf_target(vpf_src: &str) -> Result<String, VpfError> {
    parser::parse_vpf_target(vpf_src)
}

/// Resolve a `.vpf` target name against `SirModule`, supporting both direct function names
/// (e.g. `abs_ok`, `settle_model`, `sum$body`) and `spec` contract names (`sum` -> `sum$body`).
pub fn resolve_target_fn(module: &SirModule, target_name: &str) -> Option<SirFnId> {
    if let Some(f) = module.find_function(target_name) {
        return Some(f.id);
    }
    if let Some(c) = module.find_contract(target_name)
        && let Some(fid) = c.spec_body_fn
    {
        return Some(fid);
    }
    let body_name = format!("{target_name}$body");
    module.find_function(&body_name).map(|f| f.id)
}

/// Parse and compile a `.vpf` proof script into a typed `vouch_kernel::ProofModule`
/// strictly outside the kernel TCB. Every compiled proof MUST be independently verified
/// by `vouch_kernel::check_proof_against_obligations`.
pub fn compile_vpf(
    vpf_src: &str,
    module: &SirModule,
    lowered: &LoweredEnv,
    admitted: &AdmittedEnv,
) -> Result<CompiledVpf, VpfError> {
    compile_vpf_with_obligations(vpf_src, module, lowered, admitted, &[])
}

/// Compile a `.vpf` proof script against independently lowered source `ProofObligation`s.
pub fn compile_vpf_with_obligations(
    vpf_src: &str,
    module: &SirModule,
    lowered: &LoweredEnv,
    admitted: &AdmittedEnv,
    obligations: &[ProofObligation],
) -> Result<CompiledVpf, VpfError> {
    let (target_name, proof_module) =
        compiler::compile_module_with_obligations(vpf_src, module, lowered, admitted, obligations)?;
    Ok(CompiledVpf {
        target_name,
        proof_module,
    })
}

/// Compile a `.vpf` proof script and serialize the resulting `ProofModule` as canonical JSON.
pub fn compile_vpf_json(
    vpf_src: &str,
    module: &SirModule,
    lowered: &LoweredEnv,
    admitted: &AdmittedEnv,
) -> Result<String, VpfError> {
    compile_vpf_json_with_obligations(vpf_src, module, lowered, admitted, &[])
}

/// Compile a `.vpf` proof script against source obligations and serialize as canonical JSON.
pub fn compile_vpf_json_with_obligations(
    vpf_src: &str,
    module: &SirModule,
    lowered: &LoweredEnv,
    admitted: &AdmittedEnv,
    obligations: &[ProofObligation],
) -> Result<String, VpfError> {
    let compiled = compile_vpf_with_obligations(vpf_src, module, lowered, admitted, obligations)?;
    proof_module_to_json(&compiled.proof_module)
}

/// Serialize a `ProofModule` to deterministic pretty JSON.
pub fn proof_module_to_json(proof_module: &ProofModule) -> Result<String, VpfError> {
    serde_json::to_string_pretty(proof_module)
        .map_err(|e| VpfError::new(format!("failed to serialize ProofModule JSON: {e}")))
}

/// Deserialize a `ProofModule` from JSON.
pub fn proof_module_from_json(json: &str) -> Result<ProofModule, VpfError> {
    serde_json::from_str(json)
        .map_err(|e| VpfError::new(format!("failed to deserialize ProofModule JSON: {e}")))
}

/// Compile and verify a `.vpf` proof script against an already-lowered target environment
/// and its obligations using two-stage topological admission (`admit_prefix_for_obligations`
/// + `admit_env_with_proof_module`), supporting modules with pending `CheckedConstruct` sites.
pub fn prove_vpf_lowered(
    vpf_src: &str,
    module: &SirModule,
    lowered: &LoweredEnv,
    obligations: &[ProofObligation],
    max_eval_steps: u64,
) -> Result<(AdmittedEnv, Vec<UniversalCertificate>, CompiledVpf), ProveError> {
    let prefix_admitted = admit_prefix_for_obligations(&lowered.env).map_err(ProveError::Admit)?;
    let compiled =
        compile_vpf_with_obligations(vpf_src, module, lowered, &prefix_admitted, obligations)?;
    if compiled.proof_module.theorems.is_empty() {
        return Err(ProveError::Vpf(VpfError::new(
            "proof module contains no `theorem` declarations; at least one theorem is required for universal proof verification",
        )));
    }
    let (admitted, certs) = admit_env_with_proof_module(
        &lowered.env,
        obligations,
        &compiled.proof_module,
        max_eval_steps,
        "vpf",
    )
    .map_err(|ke| match ke {
        KernelError::UnresolvedCheckedConstruct { .. } => ProveError::Admit(ke),
        other => ProveError::Kernel(other),
    })?;
    Ok((admitted, certs, compiled))
}

/// End-to-end proof pipeline with independent source obligation lowering:
/// extract target, lower target + source obligations to VCL, compile `.vpf` into primitive
/// `ProofStep` trees (rejecting zero-theorem modules), and independently verify via two-stage
/// `vouch_kernel::admit_env_with_proof_module`.
pub fn prove_vpf_with_obligations(
    vpf_src: &str,
    module: &SirModule,
    sm: &SourceMap,
    max_eval_steps: u64,
) -> Result<ProveOutput, ProveError> {
    let target_name = parse_vpf_target(vpf_src)?;
    let target_fn_id =
        resolve_target_fn(module, &target_name).ok_or_else(|| ProveError::TargetNotFound {
            name: target_name.clone(),
        })?;
    let lowered_with_ob =
        lower_function_env_with_obligations(module, sm, target_fn_id).map_err(ProveError::Lower)?;
    let (admitted, certs, compiled) = prove_vpf_lowered(
        vpf_src,
        module,
        &lowered_with_ob.lowered,
        &lowered_with_ob.obligations,
        max_eval_steps,
    )?;
    Ok(ProveOutput {
        compiled,
        lowered: lowered_with_ob.lowered,
        obligations: lowered_with_ob.obligations,
        unsupported_obligations: lowered_with_ob.unsupported_obligations,
        admitted,
        certs,
    })
}

/// End-to-end proof pipeline preserving the 4-tuple return signature.
pub fn prove_vpf(
    vpf_src: &str,
    module: &SirModule,
    sm: &SourceMap,
    max_eval_steps: u64,
) -> Result<
    (
        CompiledVpf,
        LoweredEnv,
        AdmittedEnv,
        Vec<UniversalCertificate>,
    ),
    ProveError,
> {
    let out = prove_vpf_with_obligations(vpf_src, module, sm, max_eval_steps)?;
    Ok((out.compiled, out.lowered, out.admitted, out.certs))
}

/// Read universal certificates from a `.vcert` JSON file (supports array or single object),
/// explicitly rejecting legacy `vcl-k1-v1` certificates without silent upgrade.
pub fn read_universal_certs(path: &Path) -> Result<Vec<UniversalCertificate>, String> {
    let raw = fs::read_to_string(path)
        .map_err(|e| format!("failed to read certificate file '{}': {e}", path.display()))?;
    let val: serde_json::Value = serde_json::from_str(&raw).map_err(|e| {
        format!(
            "failed to parse certificate JSON from '{}': {e}",
            path.display()
        )
    })?;
    let items: Vec<serde_json::Value> = match val {
        serde_json::Value::Array(arr) => arr,
        obj @ serde_json::Value::Object(_) => vec![obj],
        _ => {
            return Err(format!(
                "invalid certificate JSON in '{}': expected object or array",
                path.display()
            ));
        }
    };
    if items.is_empty() {
        return Err(format!(
            "certificate file '{}' contains 0 certificates",
            path.display()
        ));
    }
    for (idx, item) in items.iter().enumerate() {
        if let Some(ver) = item.get("vcl_version").and_then(|v| v.as_str())
            && ver != VCL_VERSION
        {
            return Err(format!(
                "unsupported certificate version '{ver}' at entry {idx} in '{}' (expected '{VCL_VERSION}'); legacy certificates lack obligation bindings and cannot be silently upgraded — re-run `vouch prove` to issue a '{VCL_VERSION}' certificate",
                path.display()
            ));
        }
    }
    let mut certs = Vec::with_capacity(items.len());
    for (idx, item) in items.into_iter().enumerate() {
        let cert: UniversalCertificate = serde_json::from_value(item).map_err(|e| {
            format!(
                "failed to decode {VCL_VERSION} UniversalCertificate at entry {idx} in '{}': {e}",
                path.display()
            )
        })?;
        certs.push(cert);
    }
    Ok(certs)
}

/// Write universal certificates to a `.vcert` JSON file in deterministic pretty format.
pub fn write_universal_certs(path: &Path, certs: &[UniversalCertificate]) -> Result<(), String> {
    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
    {
        fs::create_dir_all(parent).map_err(|e| {
            format!(
                "failed to create parent directory '{}': {e}",
                parent.display()
            )
        })?;
    }
    let json = serde_json::to_string_pretty(certs)
        .map_err(|e| format!("failed to serialize universal certificates: {e}"))?;
    fs::write(path, format!("{json}\n"))
        .map_err(|e| format!("failed to write certificate file '{}': {e}", path.display()))
}

/// Verify that a `.vcert` `UniversalCertificate` matches the freshly admitted target definition,
/// environment digest, VCL version, universal scope, obligation binding, and (optionally) proof digest.
pub fn verify_universal_cert_binding(
    cert: &UniversalCertificate,
    admitted: &AdmittedEnv,
    obligations: &[ProofObligation],
    expected_target_def: DefId,
    expected_proof_digest: Option<&str>,
) -> Result<(), String> {
    verify_universal_cert_binding_with_source(
        cert,
        admitted,
        obligations,
        expected_target_def,
        expected_proof_digest,
        None,
    )
}

/// Like [`verify_universal_cert_binding`], also enforcing `expected_proof_source`
/// (e.g. `"vpf"` or `"alethe-reconstructed"`) when provided so `.vpf` and `.alethe`
/// certificates cannot be cross-replayed.
pub fn verify_universal_cert_binding_with_source(
    cert: &UniversalCertificate,
    admitted: &AdmittedEnv,
    obligations: &[ProofObligation],
    expected_target_def: DefId,
    expected_proof_digest: Option<&str>,
    expected_proof_source: Option<&str>,
) -> Result<(), String> {
    if cert.vcl_version != VCL_VERSION {
        return Err(format!(
            "certificate VCL version mismatch: cert has '{}', expected '{VCL_VERSION}'; re-run `vouch prove` to issue a '{VCL_VERSION}' certificate",
            cert.vcl_version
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
    let adef = admitted.get(bound_def_id).ok_or_else(|| {
        format!(
            "expected target DefId({}) not found in admitted environment",
            bound_def_id.0
        )
    })?;
    if cert.target_name != adef.def.name {
        return Err(format!(
            "certificate target_name mismatch: cert has '{}', freshly admitted has '{}'",
            cert.target_name, adef.def.name
        ));
    }
    if cert.target_version != adef.def.version {
        return Err(format!(
            "certificate target_version mismatch for '{}': cert has {:?}, freshly admitted has {:?}",
            adef.def.name, cert.target_version, adef.def.version
        ));
    }
    if cert.target_digest != adef.digest {
        return Err(format!(
            "certificate target_digest mismatch for '{}': cert has '{}', freshly admitted has '{}'",
            adef.def.name, cert.target_digest, adef.digest
        ));
    }
    if cert.env_digest != admitted.env_digest() {
        return Err(format!(
            "certificate env_digest mismatch: cert has '{}', freshly admitted has '{}'",
            cert.env_digest,
            admitted.env_digest()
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
            let ob_digest = cert.obligation_digest.as_deref().ok_or_else(|| {
                format!(
                    "{} certificate '{}' is missing required obligation_digest",
                    cert.property_kind, cert.theorem_id
                )
            })?;
            if ob_id.property_kind != cert.property_kind {
                return Err(format!(
                    "certificate '{}' has mismatched obligation_id kind {} (expected {})",
                    cert.theorem_id, ob_id.property_kind, cert.property_kind
                ));
            }
            let ob = obligations
                .iter()
                .find(|o| o.id == *ob_id && o.target_def == bound_def_id)
                .ok_or_else(|| {
                    format!(
                        "stale certificate: {} obligation '{}' does not match any current obligation for '{}'",
                        cert.property_kind,
                        ob_id.display_id(),
                        adef.def.name
                    )
                })?;
            let expected_ob_digest = compute_obligation_digest(admitted, ob);
            if ob_digest != expected_ob_digest {
                return Err(format!(
                    "stale certificate: obligation_digest mismatch for '{}': cert has '{}', current source obligation has '{}'",
                    ob_id.display_id(),
                    ob_digest,
                    expected_ob_digest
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
    if let Some(expected_pd) = expected_proof_digest
        && cert.proof_digest != expected_pd
    {
        return Err(format!(
            "certificate proof_digest mismatch: cert has '{}', freshly compiled has '{expected_pd}'",
            cert.proof_digest
        ));
    }
    if let Some(expected_src) = expected_proof_source {
        let actual_src = cert.proof_source.as_deref().unwrap_or("vpf");
        if actual_src != expected_src {
            return Err(format!(
                "certificate proof_source mismatch: cert has '{actual_src}', replay expects '{expected_src}'"
            ));
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::path::PathBuf;
    use vouch_kernel::{
        ProofStep, ReduceRule, admit_env, check_proof, check_proof_against_obligations,
        compute_proof_digest,
    };
    use vouch_lower::lower_function_env;
    use vouch_sir::compile_single;

    fn workspace_root() -> PathBuf {
        PathBuf::from(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("crates dir")
            .parent()
            .expect("workspace root")
            .to_path_buf()
    }

    fn load_example(rel_vch: &str, rel_vpf: &str) -> (String, String, SourceMap, SirModule) {
        let root = workspace_root();
        let vch_path = root.join(rel_vch);
        let vpf_path = root.join(rel_vpf);
        let vch_src = fs::read_to_string(&vch_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", vch_path.display()));
        let vpf_src = fs::read_to_string(&vpf_path)
            .unwrap_or_else(|e| panic!("read {}: {e}", vpf_path.display()));
        let (sm, res) = compile_single(rel_vch, vch_src.clone());
        let module = res.unwrap_or_else(|diags| panic!("compile {rel_vch} failed: {diags:?}"));
        (vch_src, vpf_src, sm, module)
    }

    #[test]
    fn t22_abs_nonneg_vpf_end_to_end() {
        let (_vch, vpf_src, sm, module) = load_example(
            "examples/abs/strict.vch",
            "examples/abs/proofs/abs_nonneg.vpf",
        );
        assert_eq!(parse_vpf_target(&vpf_src).unwrap(), "abs_ok");

        let out = prove_vpf_with_obligations(&vpf_src, &module, &sm, 10_000)
            .expect("abs_nonneg.vpf must verify");
        assert_eq!(out.compiled.target_name, "abs_ok");
        assert_eq!(out.certs.len(), 1);
        let cert = &out.certs[0];
        assert_eq!(cert.vcl_version, VCL_VERSION);
        assert_eq!(cert.property_kind, PropertyKind::UserTheorem);
        assert_eq!(cert.obligation_id, None);
        assert_eq!(cert.obligation_digest, None);
        assert_eq!(cert.scope, "UniversalProved");
        assert_eq!(cert.theorem_id, "abs_ok::nonneg");
        assert_eq!(cert.target_name, "abs_ok");
        assert!(cert.rules_used.iter().any(|r| r == "DefUnfold"));
        assert!(cert.rules_used.iter().any(|r| r == "CaseSplit"));
        assert!(cert.rules_used.iter().any(|r| r == "LinearArith"));

        let expected_pd = compute_proof_digest(&out.compiled.proof_module);
        verify_universal_cert_binding(
            cert,
            &out.admitted,
            &out.obligations,
            out.lowered.target_def,
            Some(&expected_pd),
        )
        .expect("cert binding must verify");
    }

    #[test]
    fn t22_sum_concat_vpf_end_to_end() {
        let (_vch, vpf_src, sm, module) = load_example(
            "examples/sum/spec_sum.vch",
            "examples/sum/proofs/sum_concat.vpf",
        );
        assert_eq!(parse_vpf_target(&vpf_src).unwrap(), "sum");

        let out = prove_vpf_with_obligations(&vpf_src, &module, &sm, 10_000)
            .expect("sum_concat.vpf must verify");
        assert_eq!(out.compiled.target_name, "sum");
        assert_eq!(out.certs.len(), 1);
        let cert = &out.certs[0];
        assert_eq!(cert.vcl_version, VCL_VERSION);
        assert_eq!(cert.property_kind, PropertyKind::UserTheorem);
        assert_eq!(cert.obligation_id, None);
        assert_eq!(cert.obligation_digest, None);
        assert_eq!(cert.scope, "UniversalProved");
        assert_eq!(cert.theorem_id, "sum::concat_additive");
        assert_eq!(cert.target_name, "sum$body");
        assert!(cert.rules_used.iter().any(|r| r == "ListInduct"));
        assert!(cert.rules_used.iter().any(|r| r == "LinearArith"));
        assert!(cert.rules_used.iter().any(|r| r == "DefUnfold"));

        let expected_pd = compute_proof_digest(&out.compiled.proof_module);
        verify_universal_cert_binding(
            cert,
            &out.admitted,
            &out.obligations,
            out.lowered.target_def,
            Some(&expected_pd),
        )
        .expect("cert binding must verify");
    }

    #[test]
    fn t23_settlement_conservation_vpf_end_to_end_and_json_roundtrip() {
        let (_vch, vpf_src, sm, module) = load_example(
            "examples/settlement/v1.vch",
            "examples/settlement/proofs/conservation.vpf",
        );
        assert_eq!(parse_vpf_target(&vpf_src).unwrap(), "settle_model");

        let out = prove_vpf_with_obligations(&vpf_src, &module, &sm, 10_000)
            .expect("settlement/proofs/conservation.vpf must verify end-to-end");
        assert_eq!(out.compiled.target_name, "settle_model");
        assert_eq!(out.certs.len(), 1);
        let cert = &out.certs[0];
        assert_eq!(cert.vcl_version, VCL_VERSION);
        assert_eq!(cert.property_kind, PropertyKind::ContractLaw);
        assert_eq!(
            cert.obligation_id.as_ref().map(|o| o.display_id()),
            Some("law:settle/conservation@settle_model".to_string())
        );
        assert!(cert.obligation_digest.is_some());
        assert!(
            cert.proved_proposition.contains("nonnegative"),
            "proved_proposition must include contract precondition: {}",
            cert.proved_proposition
        );
        assert_eq!(cert.scope, "UniversalProved");
        assert_eq!(cert.theorem_id, "settle_model::conservation");
        assert_eq!(cert.target_name, "settle_model");
        assert!(cert.rules_used.iter().any(|r| r == "DefUnfold"));
        assert!(cert.rules_used.iter().any(|r| r == "MatchSplit"));
        assert!(cert.rules_used.iter().any(|r| r == "CaseSplit"));
        assert!(cert.rules_used.iter().any(|r| r == "ListInduct"));
        assert!(cert.rules_used.iter().any(|r| r == "MapInduct"));
        assert!(cert.rules_used.iter().any(|r| r == "Rewrite"));
        assert!(cert.rules_used.iter().any(|r| r == "LinearArith"));
        assert!(cert.rules_used.iter().any(|r| r == "ImplIntro"));
        assert!(
            cert.rules_used
                .iter()
                .any(|r| r == "StepReduce::MapSumInsertFresh")
        );
        assert!(
            cert.rules_used
                .iter()
                .any(|r| r == "StepReduce::MapMapValuesInsert")
        );
        assert!(
            cert.rules_used
                .iter()
                .any(|r| r == "StepReduce::MapContainsMapValues")
        );

        let expected_pd = compute_proof_digest(&out.compiled.proof_module);
        verify_universal_cert_binding(
            cert,
            &out.admitted,
            &out.obligations,
            out.lowered.target_def,
            Some(&expected_pd),
        )
        .expect("cert binding must verify");

        // JSON serialization/deserialization round-trip of ProofModule + kernel re-check
        let json = compile_vpf_json_with_obligations(
            &vpf_src,
            &module,
            &out.lowered,
            &out.admitted,
            &out.obligations,
        )
        .expect("compile_vpf_json_with_obligations succeeds");
        let roundtripped = proof_module_from_json(&json).expect("proof_module_from_json succeeds");
        assert_eq!(roundtripped, out.compiled.proof_module);
        let certs_rt =
            check_proof_against_obligations(&out.admitted, &out.obligations, &roundtripped, 10_000)
                .expect("round-tripped ProofModule re-verifies in vouch-kernel");
        assert_eq!(certs_rt, out.certs);

        // Certificate file write/read round-trip in temp file
        let tmp_cert = std::env::temp_dir().join("vouch_proof_test_conservation.vcert");
        write_universal_certs(&tmp_cert, &out.certs).expect("write_universal_certs succeeds");
        let read_back = read_universal_certs(&tmp_cert).expect("read_universal_certs succeeds");
        let _ = fs::remove_file(&tmp_cert);
        assert_eq!(read_back, out.certs);
    }

    fn corrupt_m1_fresh_hyp(step: &mut ProofStep) -> bool {
        match step {
            ProofStep::StepReduce {
                rule: ReduceRule::MapSumInsertFresh { fresh_hyp },
                ..
            } => {
                *fresh_hyp = "missing_forged_fresh".to_string();
                true
            }
            ProofStep::Sym(s)
            | ProofStep::BoolTrueIntro(s)
            | ProofStep::BoolTrueElim(s)
            | ProofStep::BoolEqElim(s)
            | ProofStep::BoolEqIntro(s)
            | ProofStep::AndElimLeft(s)
            | ProofStep::AndElimRight(s)
            | ProofStep::ImplIntro { body: s, .. }
            | ProofStep::ForallIntro { body: s, .. }
            | ProofStep::ForallElim {
                forall_proof: s, ..
            } => corrupt_m1_fresh_hyp(s),
            ProofStep::Trans(a, b)
            | ProofStep::AndIntro(a, b)
            | ProofStep::ModusPonens { imp: a, ant: b }
            | ProofStep::Contradiction {
                hyp_a: a, hyp_b: b, ..
            }
            | ProofStep::Cut {
                proof: a, cont: b, ..
            }
            | ProofStep::CaseSplit {
                then_proof: a,
                else_proof: b,
                ..
            }
            | ProofStep::Rewrite {
                eq_proof: a,
                base_proof: b,
                ..
            }
            | ProofStep::ListInduct {
                base: a, step: b, ..
            }
            | ProofStep::MapInduct {
                base: a, step: b, ..
            } => corrupt_m1_fresh_hyp(a) || corrupt_m1_fresh_hyp(b),
            ProofStep::Cong { holes, .. } => holes.iter_mut().any(|(_, s)| corrupt_m1_fresh_hyp(s)),
            ProofStep::MatchSplit { arms, .. } => {
                arms.iter_mut().any(|a| corrupt_m1_fresh_hyp(&mut a.proof))
            }
            ProofStep::DefUnfold { precond_proofs, .. } => {
                precond_proofs.iter_mut().any(corrupt_m1_fresh_hyp)
            }
            _ => false,
        }
    }

    fn corrupt_list_induct_base(step: &mut ProofStep) -> bool {
        match step {
            ProofStep::ListInduct { base, .. } => {
                **base = ProofStep::Refl(vouch_kernel::VclTerm::int_lit(0));
                true
            }
            ProofStep::ForallElim { forall_proof, .. } => corrupt_list_induct_base(forall_proof),
            ProofStep::ForallIntro { body, .. } | ProofStep::ImplIntro { body, .. } => {
                corrupt_list_induct_base(body)
            }
            ProofStep::Cut { proof, cont, .. } => {
                corrupt_list_induct_base(proof) || corrupt_list_induct_base(cont)
            }
            _ => false,
        }
    }

    fn corrupt_map_induct_base(step: &mut ProofStep) -> bool {
        match step {
            ProofStep::MapInduct { base, .. } => {
                **base = ProofStep::Refl(vouch_kernel::VclTerm::int_lit(0));
                true
            }
            ProofStep::ForallElim { forall_proof, .. } => corrupt_map_induct_base(forall_proof),
            ProofStep::ForallIntro { body, .. } | ProofStep::ImplIntro { body, .. } => {
                corrupt_map_induct_base(body)
            }
            ProofStep::Cut { proof, cont, .. } => {
                corrupt_map_induct_base(proof) || corrupt_map_induct_base(cont)
            }
            _ => false,
        }
    }

    #[test]
    fn t24_destructive_rejections_and_cert_tamper_detection() {
        // 1a. Dropping `base` case in `.vpf` list_induct -> VpfError
        let (_vch_sum, vpf_sum, sm_sum, mod_sum) = load_example(
            "examples/sum/spec_sum.vch",
            "examples/sum/proofs/sum_concat.vpf",
        );
        let dropped_base_vpf = r#"
            proof_module bad_sum for sum {
                lemma fold_acc(xs: List<Int>):
                    forall (acc: Int).
                        list_fold(xs, acc, @lifted(fold, 0), [])
                        == acc + list_fold(xs, 0, @lifted(fold, 0), [])
                by {
                    list_induct xs {
                        step (h, t, ih) => {
                            intro acc;
                            lia;
                        }
                    }
                }
            }
        "#;
        assert!(matches!(
            prove_vpf(dropped_base_vpf, &mod_sum, &sm_sum, 10_000),
            Err(ProveError::Vpf(_))
        ));

        // 1b. Corrupting compiled `ListInduct.base` in `sum_concat` ProofModule -> KernelError::ProofRejected
        let (compiled_sum, _low_sum, adm_sum, _) =
            prove_vpf(&vpf_sum, &mod_sum, &sm_sum, 10_000).unwrap();
        let mut corrupted_sum = compiled_sum.proof_module.clone();
        assert!(corrupt_list_induct_base(&mut corrupted_sum.lemmas[0].proof));
        assert!(matches!(
            check_proof(&adm_sum, &corrupted_sum, 10_000),
            Err(KernelError::ProofRejected { .. })
        ));

        // 2. Corrupting compiled `conservation.vpf` ProofModule to invoke M1 without `fresh` -> KernelError::ProofRejected
        let (vch_settle, vpf_settle, sm_settle, mod_settle) = load_example(
            "examples/settlement/v1.vch",
            "examples/settlement/proofs/conservation.vpf",
        );
        let out_settle =
            prove_vpf_with_obligations(&vpf_settle, &mod_settle, &sm_settle, 10_000).unwrap();
        let (compiled_settle, low_settle, adm_settle, certs_settle, obs_settle) = (
            out_settle.compiled,
            out_settle.lowered,
            out_settle.admitted,
            out_settle.certs,
            out_settle.obligations,
        );
        let mut corrupted_m1 = compiled_settle.proof_module.clone();
        assert!(
            corrupted_m1
                .lemmas
                .iter_mut()
                .any(|l| corrupt_m1_fresh_hyp(&mut l.proof))
        );
        assert!(matches!(
            check_proof(&adm_settle, &corrupted_m1, 10_000),
            Err(KernelError::ProofRejected { .. })
        ));

        // 3. Bad explicit `lia` weights (`lia [h_def * 1, h_lt * -1];`) -> rejected by `vouch-kernel`!
        let (_vch_abs, _vpf_abs, sm_abs, mod_abs) = load_example(
            "examples/abs/strict.vch",
            "examples/abs/proofs/abs_nonneg.vpf",
        );
        let bad_lia_vpf = r#"
            proof_module bad_lia for abs_ok {
                theorem nonneg for abs_ok::nonneg (x: Int):
                    abs_ok(x) >= 0
                by {
                    unfold abs_ok(x) as h_def;
                    case_split (x < 0) as (h_lt, h_ge) {
                        true => {
                            rewrite h_lt in h_def;
                            reduce_hyp h_def;
                            lia [h_def * 1, h_lt * -1];
                        }
                        false => {
                            rewrite h_ge in h_def;
                            reduce_hyp h_def;
                            lia;
                        }
                    }
                }
            }
        "#;
        assert!(matches!(
            prove_vpf(bad_lia_vpf, &mod_abs, &sm_abs, 10_000),
            Err(ProveError::Kernel(KernelError::ProofRejected { .. }))
        ));

        // 4a. Self-cyclic `use_lemma` -> rejected by `vouch-kernel`!
        let cyclic_vpf = r#"
            proof_module bad_cycle for abs_ok {
                lemma loop_self(x: Int): abs_ok(x) >= 0 by {
                    apply_lemma loop_self(x);
                }
                theorem nonneg for abs_ok::nonneg (x: Int): abs_ok(x) >= 0 by {
                    apply_lemma loop_self(x);
                }
            }
        "#;
        assert!(matches!(
            prove_vpf(cyclic_vpf, &mod_abs, &sm_abs, 10_000),
            Err(ProveError::Kernel(KernelError::ProofRejected { .. }))
        ));

        // 4b. Forward `use_lemma` -> rejected by `vouch-kernel`!
        let forward_vpf = r#"
            proof_module bad_forward for abs_ok {
                lemma first_lemma(x: Int): x == x by {
                    apply_lemma second_lemma(x);
                }
                lemma second_lemma(x: Int): x == x by {
                    refl;
                }
                theorem t for abs_ok::t (x: Int): x == x by {
                    apply_lemma first_lemma(x);
                }
            }
        "#;
        assert!(matches!(
            prove_vpf(forward_vpf, &mod_abs, &sm_abs, 10_000),
            Err(ProveError::Kernel(KernelError::ProofRejected { .. }))
        ));

        // 5. Mutating `settle_model` source and checking old `.vcert` via `verify_universal_cert_binding` -> Err!
        let mutated_vch = vch_settle.replace("t.amount <= 0", "t.amount < 0");
        assert_ne!(mutated_vch, vch_settle);
        let (sm_mut, res_mut) = compile_single("examples/settlement/v1_mutated.vch", mutated_vch);
        let mod_mut = res_mut.expect("mutated v1.vch compiles");
        let target_mut = resolve_target_fn(&mod_mut, "settle_model").unwrap();
        let low_mut = lower_function_env(&mod_mut, &sm_mut, target_mut).unwrap();
        let adm_mut = admit_env(&low_mut.env).unwrap();

        let err = verify_universal_cert_binding(
            &certs_settle[0],
            &adm_mut,
            &obs_settle,
            low_mut.target_def,
            None,
        )
        .unwrap_err();
        assert!(
            err.contains("target_digest mismatch") || err.contains("env_digest mismatch"),
            "unexpected binding error message: {err}"
        );

        // Also check proof_digest mismatch fails binding verification
        let err_pd = verify_universal_cert_binding(
            &certs_settle[0],
            &adm_settle,
            &obs_settle,
            low_settle.target_def,
            Some("deadbeef"),
        )
        .unwrap_err();
        assert!(err_pd.contains("proof_digest mismatch"));

        // 6. Corrupting `MapInduct.base` in compiled `conservation.vpf` -> KernelError::ProofRejected
        let mut corrupted_map_base = compiled_settle.proof_module.clone();
        assert!(corrupt_map_induct_base(
            &mut corrupted_map_base.lemmas[0].proof
        ));
        assert!(matches!(
            check_proof(&adm_settle, &corrupted_map_base, 10_000),
            Err(KernelError::ProofRejected { .. })
        ));

        // 7. Dropping `base` in `map_induct` `.vpf` -> VpfError with line/column
        let dropped_map_base_vpf = r#"
            proof_module bad_map_base for settle_model {
                type Ledger = Map<u64, Int>;
                lemma bad(m: Ledger): list_sum(map_values(m)) == list_sum(map_values(m)) by {
                    map_induct m {
                        step (rest, k, v, fresh, ih) => { refl; }
                    }
                }
            }
        "#;
        let Err(ProveError::Vpf(err_vpf)) =
            prove_vpf(dropped_map_base_vpf, &mod_settle, &sm_settle, 10_000)
        else {
            panic!("expected VpfError for missing map_induct base case");
        };
        assert!(err_vpf.line.is_some() && err_vpf.column.is_some());
    }

    #[test]
    fn t25_compilation_and_certificates_are_byte_deterministic() {
        for (vch, vpf) in [
            (
                "examples/abs/strict.vch",
                "examples/abs/proofs/abs_nonneg.vpf",
            ),
            (
                "examples/sum/spec_sum.vch",
                "examples/sum/proofs/sum_concat.vpf",
            ),
            (
                "examples/settlement/v1.vch",
                "examples/settlement/proofs/conservation.vpf",
            ),
        ] {
            let (_src, vpf_src, sm, module) = load_example(vch, vpf);
            let (c1, _, _, certs1) = prove_vpf(&vpf_src, &module, &sm, 10_000).unwrap();
            let (c2, _, _, certs2) = prove_vpf(&vpf_src, &module, &sm, 10_000).unwrap();
            assert_eq!(
                proof_module_to_json(&c1.proof_module).unwrap(),
                proof_module_to_json(&c2.proof_module).unwrap(),
                "ProofModule JSON must be byte-deterministic for {vpf}"
            );
            assert_eq!(
                serde_json::to_string_pretty(&certs1).unwrap(),
                serde_json::to_string_pretty(&certs2).unwrap(),
                "UniversalCertificate JSON must be byte-deterministic for {vpf}"
            );
        }
    }

    #[test]
    fn k1_2_stage_d_rejects_empty_module_and_legacy_v1_cert() {
        let (_vch, _vpf, sm, module) = load_example(
            "examples/settlement/v1.vch",
            "examples/settlement/proofs/conservation.vpf",
        );

        // 1. T34: empty proof module (0 theorems) is rejected by `prove_vpf`.
        let empty_vpf = "proof_module empty_mod for settle_model { }";
        assert!(matches!(
            prove_vpf(empty_vpf, &module, &sm, 10_000),
            Err(ProveError::Vpf(_))
        ));

        // 2. Lemma-only proof module (0 theorems) is also rejected by `prove_vpf`,
        //    while `vouch-kernel::check_proof` still permits internal lemma-only compilation units.
        let lemma_only_vpf = r#"
            proof_module lemma_only for settle_model {
                lemma triv(x: Int): x == x by { refl; }
            }
        "#;
        assert!(matches!(
            prove_vpf(lemma_only_vpf, &module, &sm, 10_000),
            Err(ProveError::Vpf(_))
        ));
        let target_id = resolve_target_fn(&module, "settle_model").unwrap();
        let low = lower_function_env(&module, &sm, target_id).unwrap();
        let adm = admit_env(&low.env).unwrap();
        let compiled_lemma_only = compile_vpf(lemma_only_vpf, &module, &low, &adm).unwrap();
        let certs_internal = check_proof(&adm, &compiled_lemma_only.proof_module, 10_000).unwrap();
        assert!(certs_internal.is_empty());

        // 3. Legacy `vcl-k1-v1` and `vcl-k1-v2` `.vcert` files are explicitly rejected without silent upgrade.
        for legacy_ver in ["vcl-k1-v1", "vcl-k1-v2"] {
            let tmp_legacy =
                std::env::temp_dir().join(format!("vouch_proof_test_legacy_{legacy_ver}.vcert"));
            let legacy_json = format!(
                r#"[{{
                "vcl_version": "{legacy_ver}",
                "theorem_id": "settle_model::conservation",
                "target_def": 1,
                "target_name": "settle_model",
                "target_version": null,
                "target_digest": "abcd",
                "env_digest": "ef01",
                "proof_digest": "2345",
                "scope": "UniversalProved",
                "assumptions": [],
                "rules_used": []
            }}]"#
            );
            fs::write(&tmp_legacy, legacy_json).unwrap();
            let err = read_universal_certs(&tmp_legacy).unwrap_err();
            let _ = fs::remove_file(&tmp_legacy);
            assert!(
                err.contains(legacy_ver) && err.contains(VCL_VERSION),
                "expected legacy migration error for {legacy_ver}, got: {err}"
            );
        }
    }

    #[test]
    fn k1_2_2_stage_d_lifted_wraparound_zero_occupied_validation_and_determinism() {
        use vouch_kernel::DefId;
        use vouch_sir::{SirFnId, compile_single};

        let (sm, res) = compile_single(
            "wrap_zero_occ.vch",
            r#"
            total fn keep_zero(x: Int) -> Int { x }
            total fn g(xs: List<Int>) -> List<Int> { xs.map(|x| x + 1).map(|y| y + 2) }
            "#,
        );
        let mut module = res.unwrap();
        // Occupy DefId(0) with `keep_zero`, put `g` at `u32::MAX - 1000` so the two lifted
        // map closures allocate `DefId(u32::MAX)` then wrap past 0 to `DefId(1)`.
        module.functions[0].id = SirFnId(0);
        module.functions[1].id = SirFnId(u32::MAX - 1000);
        let low = lower_function_env(&module, &sm, SirFnId(u32::MAX - 1000)).unwrap();
        assert_eq!(low.lifted_by_kind["map"], vec![DefId(u32::MAX), DefId(1)]);
        let adm = admit_env(&low.env).unwrap();

        let script = r#"proof_module p for g {
            theorem first for g::first (): @lifted(map, 0)(0) == 1 by { eval_eq; }
            theorem second for g::second (): @lifted(map, 1)(0) == 2 by { eval_eq; }
        }"#;
        let c1 = compile_vpf(script, &module, &low, &adm).unwrap();
        let c2 = compile_vpf(script, &module, &low, &adm).unwrap();
        let certs1 = check_proof(&adm, &c1.proof_module, 1000).unwrap();
        let certs2 = check_proof(&adm, &c2.proof_module, 1000).unwrap();
        assert_eq!(certs1.len(), 2);
        assert_eq!(
            proof_module_to_json(&c1.proof_module).unwrap(),
            proof_module_to_json(&c2.proof_module).unwrap(),
            "wraparound compilation must be byte-deterministic"
        );
        assert_eq!(
            serde_json::to_string_pretty(&certs1).unwrap(),
            serde_json::to_string_pretty(&certs2).unwrap(),
            "wraparound certificates must be byte-deterministic"
        );

        // Out-of-bounds @lifted index must fail cleanly.
        let oob_script = r#"proof_module p for g {
            theorem bad for g::bad (): @lifted(map, 2)(0) == 3 by { eval_eq; }
        }"#;
        assert!(compile_vpf(oob_script, &module, &low, &adm).is_err());

        // Duplicate entry in `lifted_by_kind` must fail cleanly.
        let mut dup_low = lower_function_env(&module, &sm, SirFnId(u32::MAX - 1000)).unwrap();
        dup_low
            .lifted_by_kind
            .get_mut("map")
            .unwrap()
            .push(DefId(u32::MAX));
        assert!(compile_vpf(script, &module, &dup_low, &adm).is_err());

        // Omitted lifted closure in `lifted_by_kind` must fail closed.
        let mut missing_low = lower_function_env(&module, &sm, SirFnId(u32::MAX - 1000)).unwrap();
        missing_low.lifted_by_kind.get_mut("map").unwrap().pop();
        assert!(compile_vpf(script, &module, &missing_low, &adm).is_err());

        // Reference to a lifted closure missing from `admitted` must fail cleanly.
        let mut extra_low = lower_function_env(&module, &sm, SirFnId(u32::MAX - 1000)).unwrap();
        extra_low
            .lifted_by_kind
            .get_mut("map")
            .unwrap()
            .push(DefId(999_999));
        assert!(compile_vpf(script, &module, &extra_low, &adm).is_err());
    }

    #[test]
    fn k2_0_t57_checker_soundness_plan_proof_and_bogus_witness_rejection() {
        let plan_src = r#"
            pub type Ledger = Map<u64, Int>
            pub struct Transfer { from: u64, to: u64, amount: Int }

            pub total fn nonnegative(l: Ledger) -> bool {
                forall (_, b) in l: b >= 0
            }

            pub total fn executes_to(before: Ledger, steps: List<Transfer>, target: Ledger) -> bool {
                let mut cur = before;
                for t in steps {
                    if t.amount <= 0 || t.from == t.to {
                        return false;
                    }
                    match (cur.get(t.from), cur.get(t.to)) {
                        (Some(fb), Some(tb)) if fb >= t.amount => {
                            cur.set(t.from, fb - t.amount);
                            cur.set(t.to, tb + t.amount);
                        }
                        _ => return false,
                    }
                }
                cur == target
            }

            pub total fn plan_witness(before: Ledger, target: Ledger, steps: List<Transfer>) -> bool {
                executes_to(before, steps, target)
            }

            @nondet
            contract plan@v1(before: Ledger, target: Ledger) -> List<Transfer>
                requires nonnegative(before)
                requires nonnegative(target)
                ensures |steps| executes_to(before, steps, target)

            pub total fn plan_canonical(before: Ledger, target: Ledger) -> List<Transfer>
                implements plan
            {
                []
            }

            @verify(witness = plan_witness, fallback = plan_canonical)
            pub total fn plan_buggy_overdraft(before: Ledger, target: Ledger) -> List<Transfer>
                implements plan
            {
                []
            }
        "#;
        let (sm, res) = compile_single("plan_cs.vch", plan_src);
        let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));

        // 1. Prove `plan_buggy_overdraft::checker_soundness::ensures_0` via `.vpf`.
        let vpf = r#"
            proof_module plan_checker_soundness for plan_buggy_overdraft {
                type Ledger = Map<u64, Int>;

                theorem soundness for plan_buggy_overdraft::checker_soundness::ensures_0
                    (before: Ledger, target: Ledger, steps: List<Transfer>):
                    bool_true(nonnegative(before))
                    ==> bool_true(nonnegative(target))
                    ==> bool_true(plan_witness(before, target, steps))
                    ==> bool_true(executes_to(before, steps, target))
                by {
                    intro h_b, h_t, h_w;
                    unfold plan_witness(before, target, steps) in h_w;
                    assume h_w;
                }
            }
        "#;
        let out = prove_vpf_with_obligations(vpf, &module, &sm, 10_000)
            .expect("CheckerSoundness proof for plan_witness must verify");
        assert_eq!(out.certs.len(), 1);
        let cert = &out.certs[0];
        assert_eq!(cert.vcl_version, VCL_VERSION);
        assert_eq!(cert.property_kind, PropertyKind::CheckerSoundness);
        assert_eq!(
            cert.theorem_id,
            "plan_buggy_overdraft::checker_soundness::ensures_0"
        );
        assert_eq!(
            cert.obligation_id.as_ref().map(|o| o.display_id()),
            Some("checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft".to_string())
        );
        assert!(cert.obligation_digest.is_some());
        assert_eq!(cert.proof_source.as_deref(), Some("vpf"));

        let expected_pd = compute_proof_digest(&out.compiled.proof_module);
        verify_universal_cert_binding(
            cert,
            &out.admitted,
            &out.obligations,
            out.lowered.target_def,
            Some(&expected_pd),
        )
        .expect("CheckerSoundness certificate binding must verify");

        // 2. Replace `plan_witness` with bogus `always_true`:
        //    - Proof via `assume` or `refl` MUST fail!
        //    - Old valid `CheckerSoundness` cert MUST fail `verify_universal_cert_binding`!
        let bogus_src = plan_src
            .replace("executes_to(before, steps, target)", "true")
            .replacen(
                "ensures |steps| true",
                "ensures |steps| executes_to(before, steps, target)",
                1,
            );
        assert!(bogus_src.contains("ensures |steps| executes_to(before, steps, target)"));
        let (sm_bogus, res_bogus) = compile_single("plan_bogus.vch", bogus_src);
        let mod_bogus = res_bogus.unwrap();

        assert!(
            prove_vpf_with_obligations(vpf, &mod_bogus, &sm_bogus, 10_000).is_err(),
            "bogus always_true witness must not prove CheckerSoundness via unfold/assume"
        );
        let bogus_refl_vpf = r#"
            proof_module bogus_refl for plan_buggy_overdraft {
                type Ledger = Map<u64, Int>;
                theorem soundness for plan_buggy_overdraft::checker_soundness::ensures_0
                    (before: Ledger, target: Ledger, steps: List<Transfer>):
                    bool_true(nonnegative(before))
                    ==> bool_true(nonnegative(target))
                    ==> bool_true(plan_witness(before, target, steps))
                    ==> bool_true(executes_to(before, steps, target))
                by {
                    intro h_b, h_t, h_w;
                    refl;
                }
            }
        "#;
        assert!(
            prove_vpf_with_obligations(bogus_refl_vpf, &mod_bogus, &sm_bogus, 10_000).is_err(),
            "bogus always_true witness must not prove CheckerSoundness via refl"
        );

        let target_bogus = resolve_target_fn(&mod_bogus, "plan_buggy_overdraft").unwrap();
        let low_bogus =
            lower_function_env_with_obligations(&mod_bogus, &sm_bogus, target_bogus).unwrap();
        let adm_bogus = admit_env(&low_bogus.lowered.env).unwrap();
        let stale_err = verify_universal_cert_binding(
            cert,
            &adm_bogus,
            &low_bogus.obligations,
            low_bogus.lowered.target_def,
            None,
        )
        .unwrap_err();
        assert!(
            stale_err.contains("env_digest mismatch")
                || stale_err.contains("obligation_digest mismatch"),
            "mutating witness must invalidate old CheckerSoundness cert, got: {stale_err}"
        );
    }

    #[test]
    fn k2_0_t58_adapter_ok_ensures_multi_segment_headers_and_settlement_obligations() {
        // 1. Prove BOTH `AdapterOk` (`inc_via::adapter_ok`) and `ContractEnsures` (`inc_via::ensures::ensures_0`)
        //    in a single `.vpf` module using multi-segment `::` headers and `$`-suffixed via defs!
        let via_src = r#"
            pub enum RawCode { Ok, Err }
            pub enum Res { Done(Int), Fail }

            contract inc@v1(x: Int) -> Res
                requires x >= 0
                ensures |y| match y {
                    Res::Done(v) => v >= 1,
                    Res::Fail => false,
                }

            pub total fn inc_via(inout x: Int) -> RawCode
                implements inc(old(x)) via |code| {
                    RawCode::Ok => Res::Done(x),
                    RawCode::Err => Res::Fail,
                }
            {
                x = x + 1;
                RawCode::Ok
            }
        "#;
        let (sm, res) = compile_single("inc_via.vch", via_src);
        let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));

        let via_vpf = r#"
            proof_module inc_via_proofs for inc_via {
                theorem ok_thm for inc_via::adapter_ok (x: Int):
                    x >= 0 ==> inc_via$dec_eval(x).0
                by {
                    intro hx;
                    unfold inc_via$dec_eval(x);
                    unfold inc_via(x);
                    reduce;
                    unfold inc_via$adapter_ok(x, (RawCode::Ok, x + 1));
                    reduce;
                    refl;
                }

                theorem ens_thm for inc_via::ensures::ensures_0 (x: Int):
                    x >= 0
                    ==> (inc_via$dec_eval(x).0
                         && match inc_via$dec_eval(x).1 {
                                Res::Done(v) => v >= 1,
                                Res::Fail => false,
                            })
                by {
                    intro hx;
                    split_and {
                        unfold inc_via$dec_eval(x);
                        unfold inc_via(x);
                        reduce;
                        unfold inc_via$adapter_ok(x, (RawCode::Ok, x + 1));
                        reduce;
                        refl;
                    } {
                        unfold inc_via$dec_eval(x);
                        unfold inc_via(x);
                        reduce;
                        unfold inc_via$obs(x, (RawCode::Ok, x + 1));
                        reduce;
                        lia;
                    }
                }
            }
        "#;
        let out = prove_vpf_with_obligations(via_vpf, &module, &sm, 10_000)
            .expect("AdapterOk and ContractEnsures .vpf proofs must verify");
        assert_eq!(out.certs.len(), 2);
        assert_eq!(out.certs[0].vcl_version, VCL_VERSION);
        assert_eq!(out.certs[0].property_kind, PropertyKind::AdapterOk);
        assert_eq!(
            out.certs[0].obligation_id.as_ref().map(|o| o.display_id()),
            Some("adapter_ok:inc@v1@inc_via".to_string())
        );
        assert_eq!(out.certs[1].vcl_version, VCL_VERSION);
        assert_eq!(out.certs[1].property_kind, PropertyKind::ContractEnsures);
        assert_eq!(
            out.certs[1].obligation_id.as_ref().map(|o| o.display_id()),
            Some("ensures:inc@v1/ensures_0@inc_via".to_string())
        );

        let expected_pd = compute_proof_digest(&out.compiled.proof_module);
        for cert in &out.certs {
            verify_universal_cert_binding(
                cert,
                &out.admitted,
                &out.obligations,
                out.lowered.target_def,
                Some(&expected_pd),
            )
            .expect("AdapterOk / ContractEnsures cert binding must verify");
        }

        // Tampering `property_kind` mismatch in cert is rejected by `verify_universal_cert_binding`.
        let mut tampered = out.certs[0].clone();
        tampered.property_kind = PropertyKind::ContractEnsures;
        let err = verify_universal_cert_binding(
            &tampered,
            &out.admitted,
            &out.obligations,
            out.lowered.target_def,
            None,
        )
        .unwrap_err();
        assert!(err.contains("mismatched obligation_id kind"), "got: {err}");

        // 2. Verify `settle_model` generates 4 ContractLaw obligations (`conservation`,
        //    `empty_batch`, `swap_neighbors`, `split_two`) while `examples/settlement/proofs/conservation.vpf`
        //    continues to verify unchanged, AND `settle_batch` generates `AdapterOk` + 4 `via` laws!
        let root = workspace_root();
        let v1 = fs::read_to_string(root.join("examples/settlement/v1.vch")).unwrap();
        let fast = fs::read_to_string(root.join("examples/settlement/fast.vch")).unwrap();
        let cons_vpf =
            fs::read_to_string(root.join("examples/settlement/proofs/conservation.vpf")).unwrap();
        let (sm_s, res_s) =
            vouch_sir::compile(&[("v1.vch".to_string(), v1), ("fast.vch".to_string(), fast)]);
        let mod_s = res_s.unwrap();

        let out_model = prove_vpf_with_obligations(&cons_vpf, &mod_s, &sm_s, 10_000)
            .expect("conservation.vpf must still prove cleanly with fast.vch loaded");
        let model_obs: Vec<String> = out_model
            .obligations
            .iter()
            .map(|o| o.id.display_id())
            .collect();
        assert_eq!(
            model_obs,
            vec![
                "law:settle/conservation@settle_model",
                "law:settle/empty_batch@settle_model",
                "law:settle/swap_neighbors@settle_model",
                "law:settle/split_two@settle_model",
            ]
        );
        assert!(out_model.unsupported_obligations.is_empty());

        let batch_fn = resolve_target_fn(&mod_s, "settle_batch").unwrap();
        let low_batch = lower_function_env_with_obligations(&mod_s, &sm_s, batch_fn).unwrap();
        let batch_obs: Vec<String> = low_batch
            .obligations
            .iter()
            .map(|o| o.id.display_id())
            .collect();
        assert_eq!(
            batch_obs,
            vec![
                "adapter_ok:settle@settle_batch",
                "law:settle/conservation@settle_batch",
                "law:settle/empty_batch@settle_batch",
                "law:settle/swap_neighbors@settle_batch",
                "law:settle/split_two@settle_batch",
            ]
        );
    }

    #[test]
    fn k2_2_vpf_checked_pred_value_reduce_two_stage_and_anti_circularity() {
        let src = r#"
            pub total fn is_nonneg(x: Int) -> bool { x >= 0 }
            pub total fn is_ordered_pair(p: (Int, Int)) -> bool {
                p.0 <= p.1
            }

            pub type NonNegInt = Checked<Int, is_nonneg>
            pub type OrderedPair = Checked<(Int, Int), is_ordered_pair>

            pub total fn pair_sorted(a: Int, b: Int) -> OrderedPair {
                if a <= b {
                    OrderedPair::from_proved((a, b))
                } else {
                    OrderedPair::from_proved((b, a))
                }
            }

            contract add_nonneg_spec(a: NonNegInt, b: NonNegInt) -> NonNegInt
                ensures |r| r.value() == a.value() + b.value()
                ensures |r| r.value() >= 0

            pub total fn add_nonneg_impl(a: NonNegInt, b: NonNegInt) -> NonNegInt implements add_nonneg_spec {
                NonNegInt::from_proved(a.value() + b.value())
            }

            pub total fn bad_self(x: Int) -> NonNegInt {
                NonNegInt::from_proved(x)
            }
        "#;

        let (sm, res) = compile_single("checked_vpf.vch", src);
        let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));

        // 1. Two-stage proving of `add_nonneg_impl`:
        //    proves `add_nonneg_impl::checked::checked_0` (using `checked_pred`) AND
        //    `add_nonneg_impl::ensures::ensures_0` (using `unfold add_nonneg_impl`, `.value()`, and `CheckedValueFromProved` in `reduce;`)!
        let add_vpf = r#"
            proof_module add_nonneg_proof for add_nonneg_impl {
                type NonNegInt = Checked<Int, is_nonneg>;

                theorem add_site_0 for add_nonneg_impl::checked::checked_0(a: NonNegInt, b: NonNegInt):
                    is_nonneg(a.value() + b.value())
                by {
                    checked_pred a as ha;
                    checked_pred b as hb;
                    unfold is_nonneg(a.value()) in ha;
                    unfold is_nonneg(b.value()) in hb;
                    unfold is_nonneg(a.value() + b.value());
                    lia;
                }

                theorem add_ensures_0 for add_nonneg_impl::ensures::ensures_0(a: NonNegInt, b: NonNegInt):
                    add_nonneg_impl(a, b).value() == a.value() + b.value()
                by {
                    unfold add_nonneg_impl(a, b);
                    reduce;
                    refl;
                }

                theorem add_ensures_1 for add_nonneg_impl::ensures::ensures_1(a: NonNegInt, b: NonNegInt):
                    add_nonneg_impl(a, b).value() >= 0
                by {
                    checked_pred a as ha;
                    checked_pred b as hb;
                    unfold is_nonneg(a.value()) in ha;
                    unfold is_nonneg(b.value()) in hb;
                    unfold add_nonneg_impl(a, b);
                    reduce;
                    lia;
                }
            }
        "#;

        let out_add = prove_vpf_with_obligations(add_vpf, &module, &sm, 10_000)
            .expect("two-stage add_nonneg_impl .vpf proof must verify");
        assert_eq!(out_add.certs.len(), 3);
        assert_eq!(out_add.certs[0].vcl_version, VCL_VERSION);
        assert_eq!(
            out_add.certs[0].property_kind,
            PropertyKind::CheckedConstruct
        );
        assert_eq!(
            out_add.certs[0]
                .obligation_id
                .as_ref()
                .map(|o| o.display_id()),
            Some("checked:add_nonneg_impl/checked_0@add_nonneg_impl".to_string())
        );
        assert!(
            out_add.certs[0]
                .rules_used
                .iter()
                .any(|r| r == "CheckedPred")
        );
        assert_eq!(
            out_add.certs[1].property_kind,
            PropertyKind::ContractEnsures
        );
        assert_eq!(
            out_add.certs[2].property_kind,
            PropertyKind::ContractEnsures
        );
        assert!(
            out_add.certs[1]
                .rules_used
                .iter()
                .any(|r| r == "StepReduce::CheckedValueFromProved")
        );
        assert!(
            out_add.certs[2]
                .rules_used
                .iter()
                .any(|r| r == "CheckedPred")
        );

        let expected_pd = compute_proof_digest(&out_add.compiled.proof_module);
        for cert in &out_add.certs {
            verify_universal_cert_binding_with_source(
                cert,
                &out_add.admitted,
                &out_add.obligations,
                out_add.lowered.target_def,
                Some(&expected_pd),
                Some("vpf"),
            )
            .expect("CheckedConstruct + ContractEnsures cert binding must verify");
        }

        // 2. Multi-site `pair_sorted` using both `pair_sorted::checked::checked_0` and
        //    full display_id `checked:pair_sorted/checked_1@pair_sorted`, plus turbofish / alias terms:
        let pair_vpf = r#"
            proof_module pair_sorted_proof for pair_sorted {
                type OrderedPair = Checked<(Int, Int), is_ordered_pair>;

                lemma unbox_from_proved():
                    Checked::<(Int, Int), is_ordered_pair>::from_proved((3, 5)).value() == (3, 5)
                by {
                    reduce;
                    refl;
                }

                theorem site_0 for pair_sorted::checked::checked_0(a: Int, b: Int):
                    if a <= b then is_ordered_pair((a, b)) else true
                by {
                    case_split (a <= b) as (h_le, h_gt) {
                        true => {
                            rewrite h_le;
                            reduce;
                            unfold is_ordered_pair((a, b));
                            reduce;
                            lia;
                        }
                        false => {
                            rewrite h_gt;
                            reduce;
                            refl;
                        }
                    }
                }

                theorem site_1 for checked:pair_sorted/checked_1@pair_sorted(a: Int, b: Int):
                    if a <= b then true else is_ordered_pair((b, a))
                by {
                    case_split (a <= b) as (h_le, h_gt) {
                        true => {
                            rewrite h_le;
                            reduce;
                            refl;
                        }
                        false => {
                            rewrite h_gt;
                            reduce;
                            unfold is_ordered_pair((b, a));
                            reduce;
                            lia;
                        }
                    }
                }
            }
        "#;
        let out_pair = prove_vpf_with_obligations(pair_vpf, &module, &sm, 10_000)
            .expect("multi-site pair_sorted .vpf proof must verify");
        assert_eq!(out_pair.certs.len(), 2);
        assert_eq!(
            out_pair.certs[0].property_kind,
            PropertyKind::CheckedConstruct
        );
        assert_eq!(
            out_pair.certs[1].property_kind,
            PropertyKind::CheckedConstruct
        );

        // 3. Anti-circularity: attempting to unfold `bad_self` inside its own `CheckedConstruct`
        //    proof (either directly or indirectly through a lemma) MUST be rejected by `vouch-kernel`!
        let circular_direct_vpf = r#"
            proof_module circular_direct for bad_self {
                theorem site_0 for bad_self::checked::checked_0(x: Int):
                    is_nonneg(x)
                by {
                    checked_pred bad_self(x) as h_circ;
                    unfold bad_self(x) in h_circ;
                    reduce_hyp h_circ;
                    assume h_circ;
                }
            }
        "#;
        assert!(matches!(
            prove_vpf_with_obligations(circular_direct_vpf, &module, &sm, 10_000),
            Err(ProveError::Kernel(KernelError::ProofRejected { .. }))
        ));

        let circular_lemma_vpf = r#"
            proof_module circular_lemma for bad_self {
                lemma sneaky(x: Int):
                    is_nonneg(x)
                by {
                    checked_pred bad_self(x) as h_circ;
                    unfold bad_self(x) in h_circ;
                    reduce_hyp h_circ;
                    assume h_circ;
                }

                theorem site_0 for bad_self::checked::checked_0(x: Int):
                    is_nonneg(x)
                by {
                    apply_lemma sneaky(x);
                }
            }
        "#;
        assert!(matches!(
            prove_vpf_with_obligations(circular_lemma_vpf, &module, &sm, 10_000),
            Err(ProveError::Kernel(KernelError::ProofRejected { .. }))
        ));
    }

    #[test]
    fn k2_2_settlement_all_laws_vpf_end_to_end() {
        let (vch_src, vpf_src, sm, module) = load_example(
            "examples/settlement/v1.vch",
            "examples/settlement/proofs/all_laws.vpf",
        );
        assert_eq!(parse_vpf_target(&vpf_src).unwrap(), "settle_model");

        let out = prove_vpf_with_obligations(&vpf_src, &module, &sm, 10_000)
            .expect("examples/settlement/proofs/all_laws.vpf must verify all 4 laws end-to-end");
        assert_eq!(out.compiled.target_name, "settle_model");
        assert!(out.unsupported_obligations.is_empty());
        assert_eq!(out.obligations.len(), 4);
        assert_eq!(out.certs.len(), 4);
        assert_eq!(VCL_VERSION, "vcl-k2-v2");

        let expected_pd = compute_proof_digest(&out.compiled.proof_module);
        for cert in &out.certs {
            assert_eq!(cert.vcl_version, VCL_VERSION);
            assert_eq!(cert.property_kind, PropertyKind::ContractLaw);
            assert_eq!(cert.scope, "UniversalProved");
            assert_eq!(cert.target_name, "settle_model");
            assert_eq!(cert.proof_source.as_deref(), Some("vpf"));
            assert!(cert.obligation_digest.is_some());
            assert_eq!(
                cert.assumptions.len(),
                2,
                "zero ad-hoc business axioms allowed; got assumptions: {:?}",
                cert.assumptions
            );
            assert!(
                cert.proved_proposition.contains("nonnegative"),
                "proved_proposition must include contract precondition: {}",
                cert.proved_proposition
            );
            verify_universal_cert_binding_with_source(
                cert,
                &out.admitted,
                &out.obligations,
                out.lowered.target_def,
                Some(&expected_pd),
                Some("vpf"),
            )
            .expect("ContractLaw cert binding must verify");
        }

        let mut cert_ob_ids: Vec<String> = out
            .certs
            .iter()
            .map(|c| {
                c.obligation_id
                    .as_ref()
                    .expect("ContractLaw cert carries obligation_id")
                    .display_id()
            })
            .collect();
        cert_ob_ids.sort();
        let mut expected_ob_ids: Vec<String> =
            out.obligations.iter().map(|o| o.id.display_id()).collect();
        expected_ob_ids.sort();
        assert_eq!(
            cert_ob_ids,
            vec![
                "law:settle/conservation@settle_model",
                "law:settle/empty_batch@settle_model",
                "law:settle/split_two@settle_model",
                "law:settle/swap_neighbors@settle_model",
            ]
        );
        assert_eq!(cert_ob_ids, expected_ob_ids);

        // JSON round-trip + kernel re-verification + byte-determinism
        let json = compile_vpf_json_with_obligations(
            &vpf_src,
            &module,
            &out.lowered,
            &out.admitted,
            &out.obligations,
        )
        .expect("compile_vpf_json_with_obligations succeeds");
        let roundtripped = proof_module_from_json(&json).expect("proof_module_from_json succeeds");
        assert_eq!(roundtripped, out.compiled.proof_module);
        let certs_rt =
            check_proof_against_obligations(&out.admitted, &out.obligations, &roundtripped, 10_000)
                .expect("round-tripped ProofModule re-verifies in vouch-kernel");
        assert_eq!(certs_rt, out.certs);

        let out2 = prove_vpf_with_obligations(&vpf_src, &module, &sm, 10_000)
            .expect("second prove_vpf_with_obligations run succeeds");
        assert_eq!(
            proof_module_to_json(&out.compiled.proof_module).unwrap(),
            proof_module_to_json(&out2.compiled.proof_module).unwrap()
        );
        assert_eq!(
            serde_json::to_string_pretty(&out.certs).unwrap(),
            serde_json::to_string_pretty(&out2.certs).unwrap()
        );

        // Certificate file write/read round-trip
        let tmp_cert = std::env::temp_dir().join("vouch_proof_test_settlement_all_laws.vcert");
        write_universal_certs(&tmp_cert, &out.certs).expect("write_universal_certs succeeds");
        let read_back = read_universal_certs(&tmp_cert).expect("read_universal_certs succeeds");
        let _ = fs::remove_file(&tmp_cert);
        assert_eq!(read_back, out.certs);

        // Multi-file settlement package (`v1.vch` + `fast.vch`) also verifies all 4 laws cleanly
        let fast_src =
            fs::read_to_string(workspace_root().join("examples/settlement/fast.vch")).unwrap();
        let (sm_multi, res_multi) = vouch_sir::compile(&[
            ("v1.vch".to_string(), vch_src),
            ("fast.vch".to_string(), fast_src),
        ]);
        let mod_multi = res_multi.expect("multi-file settlement package compiles");
        let out_multi = prove_vpf_with_obligations(&vpf_src, &mod_multi, &sm_multi, 10_000)
            .expect("all_laws.vpf verifies cleanly across multi-file settlement package");
        assert_eq!(out_multi.obligations.len(), 4);
        assert_eq!(out_multi.certs.len(), 4);
    }
}
