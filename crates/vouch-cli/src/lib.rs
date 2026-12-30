pub mod domain;

use std::fs;
use std::path::{Path, PathBuf};

use clap::{Parser, Subcommand, ValueEnum};
use serde::Serialize;

use vouch_explore::{
    CheckFinding, CheckReport, ProbeFinding, ProbeReport, ScalarDomain, SearchBudget, SirValue,
    check_candidate, diff_candidates, evaluate_function, probe_contract,
};
use vouch_front::ast::ValType;
use vouch_front::span::{DiagCode, Diagnostic, SourceLocation, SourceMap};
use vouch_kernel::{KernelError, VclCertificate, VclValue, admit_env, check_eval_eq, format_def};
use vouch_lower::{lower_decision_goal, lower_function_env, make_closed_value_goal};
use vouch_sir::{SirFunction, SirModule, compile};

use crate::domain::{load_toml_domains, parse_inline_input_domain, parse_scalar_domain};

#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum OutputFormat {
    Text,
    Json,
}

#[derive(Debug, Parser)]
#[command(
    name = "vouch",
    version,
    about = "Vouch S0/K0 Contract-first prototype verifier"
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
        /// One or more `.vch` source files.
        #[arg(required = true)]
        files: Vec<PathBuf>,

        /// Target contract name.
        #[arg(long)]
        target: String,

        /// Inline input domain, e.g. `'x=-1'` or `'x=-16..=16'`.
        #[arg(long, allow_hyphen_values = true)]
        input: Option<String>,

        /// Inline output domain, e.g. `'0..=2'` or `'-16..=16'`.
        #[arg(long, allow_hyphen_values = true)]
        output: Option<String>,

        /// Optional TOML domain configuration file.
        #[arg(long)]
        domain: Option<PathBuf>,

        #[arg(long, default_value_t = 100_000)]
        max_inputs: u64,

        #[arg(long, default_value_t = 100_000)]
        max_outputs: u64,

        #[arg(long, default_value_t = 10_000_000)]
        max_pairs: u64,

        #[arg(long, default_value_t = 10_000)]
        fuel: u64,
    },

    /// Check a candidate function (or `spec`) against its contract, laws, and decisions.
    Check {
        /// One or more `.vch` source files.
        #[arg(required = true)]
        files: Vec<PathBuf>,

        /// Target candidate function or `spec` name.
        #[arg(long)]
        target: String,

        /// Optional inline input domain, e.g. `'x=-1'` or `'x=-16..=16'`.
        #[arg(long, allow_hyphen_values = true)]
        input: Option<String>,

        /// Optional TOML domain configuration file.
        #[arg(long)]
        domain: Option<PathBuf>,

        /// Optional path (file or directory) containing additional `.vch` decision files.
        #[arg(long)]
        decisions: Option<PathBuf>,

        /// Also admit into VCL K0 kernel and dual-evaluate closed points / decisions.
        #[arg(long)]
        kernel: bool,

        /// Print lowered VCL definitions checked by the kernel.
        #[arg(long)]
        show_vcl: bool,

        #[arg(long, default_value_t = 100_000)]
        max_inputs: u64,

        #[arg(long, default_value_t = 10_000)]
        fuel: u64,
    },

    /// Compare two candidate implementations semantically over decisions and bounded inputs.
    Diff {
        /// Enable semantic behavioral comparison.
        #[arg(long)]
        semantic: bool,

        /// Old `.vch` file.
        old_file: PathBuf,

        /// New `.vch` file.
        new_file: PathBuf,

        /// Target function name (used for both old and new unless `--new-target` is set).
        #[arg(long)]
        target: String,

        /// Optional distinct target function name in `new_file`.
        #[arg(long)]
        new_target: Option<String>,

        /// Optional inline input domain.
        #[arg(long, allow_hyphen_values = true)]
        input: Option<String>,

        /// Optional TOML domain file.
        #[arg(long)]
        domain: Option<PathBuf>,

        /// Optional external decision file or directory.
        #[arg(long)]
        decisions: Option<PathBuf>,

        #[arg(long, default_value_t = 100_000)]
        max_inputs: u64,

        #[arg(long, default_value_t = 10_000)]
        fuel: u64,
    },

    /// Inspect or re-audit VCL kernel terms and admission status for a `total fn` or `spec`.
    Audit {
        /// Print the actual lowered VCL definitions inspected by the kernel.
        #[arg(long)]
        show: String,

        #[arg(long)]
        no_cache: bool,

        /// `.vch` source files.
        #[arg(required = true)]
        files: Vec<PathBuf>,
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

    execute_cli(cli)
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
            kernel,
            show_vcl,
            max_inputs,
            fuel,
        } => exec_check(
            format,
            &files,
            decisions.as_deref(),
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
        Command::Diff {
            semantic: _,
            old_file,
            new_file,
            target,
            new_target,
            input,
            domain,
            decisions,
            max_inputs,
            fuel,
        } => exec_diff(
            format,
            &old_file,
            &new_file,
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
        ),
        Command::Audit {
            show,
            no_cache: _,
            files,
        } => exec_audit(format, &files, &show),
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
    Ok(out)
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

fn exec_probe(
    format: OutputFormat,
    files: &[PathBuf],
    target: &str,
    inline_input: Option<&str>,
    inline_output: Option<&str>,
    domain_file: Option<&Path>,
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

    let (toml_in, toml_out) = if let Some(df) = domain_file {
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
        match load_toml_domains(&raw, &contract.params, Some(&contract.ret_ty)) {
            Ok(pair) => pair,
            Err(d) => return render_diagnostics(format, Some(&sm), &[d]),
        }
    } else {
        (None, None)
    };

    let input_domain = if let Some(raw_in) = inline_input {
        match parse_inline_input_domain(raw_in, &contract.params) {
            Ok(d) => d,
            Err(diag) => return render_diagnostics(format, Some(&sm), &[diag]),
        }
    } else if let Some(d) = toml_in {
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
            Ok(d) => d,
            Err(diag) => return render_diagnostics(format, Some(&sm), &[diag]),
        }
    } else if let Some(d) = toml_out {
        d
    } else if contract.ret_ty == ValType::Bool {
        ScalarDomain::bool_full()
    } else {
        let diag = Diagnostic::new(
            DiagCode::E0002InvalidDomain,
            format!(
                "missing `--output <min..=max>` or `--domain` to bound return type {} of '{target}'",
                contract.ret_ty
            ),
            Some(contract.span),
        );
        return render_diagnostics(format, Some(&sm), &[diag]);
    };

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

    let toml_in = if let Some(df) = domain_file {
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
        match load_toml_domains(&raw, &target_fn.params, None) {
            Ok((inp, _)) => inp,
            Err(d) => return render_diagnostics(format, Some(&sm), &[d]),
        }
    } else {
        None
    };

    let input_domain = if let Some(raw_in) = inline_input {
        match parse_inline_input_domain(raw_in, &target_fn.params) {
            Ok(d) => Some(d),
            Err(diag) => return render_diagnostics(format, Some(&sm), &[diag]),
        }
    } else {
        toml_in
    };

    // If `--kernel` is requested, first lower and run VCL K0 admission check!
    let mut kernel_certs: Vec<VclCertificate> = Vec::new();
    let mut rendered_vcl: Vec<String> = Vec::new();

    if run_kernel {
        let lowered = match lower_function_env(&module, &sm, target_fn.id) {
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

        let report = check_candidate(&module, target_fn, input_domain.as_ref(), &[], budget);

        // Dual-evaluate decisions and bounded inputs between SIR and VCL kernel!
        if let vouch_front::sema::FnRole::Candidate(cid) | vouch_front::sema::FnRole::SpecBody(cid) =
            target_fn.role
            && let Some(contract) = module.contract(cid)
        {
            for &did in &contract.decisions {
                if let Some(dec) = module.decision(did) {
                    let goal = match lower_decision_goal(&sm, target_fn, dec) {
                        Ok(g) => g,
                        Err(e) => {
                            let diag = Diagnostic::new(
                                DiagCode::E0301KernelAdmission,
                                e.to_string(),
                                Some(e.span()),
                            );
                            return render_diagnostics(format, Some(&sm), &[diag]);
                        }
                    };
                    match check_eval_eq(&admitted, &goal, budget.fuel_per_eval) {
                        Ok(cert) => {
                            // Cross-check: if SIR report failed on this DEC while VCL succeeded, divergence (exit 4)!
                            if report.finding == CheckFinding::Falsified
                                && let Some(fail) = &report.failure
                                && fail.kind == "DecisionMismatch"
                                && fail.condition == format!("decision {}", dec.name)
                            {
                                return render_divergence(
                                    format,
                                    &format!(
                                        "SIR falsified decision '{}' while VCL proved it",
                                        dec.name
                                    ),
                                );
                            }
                            kernel_certs.push(cert);
                        }
                        Err(KernelError::EvalNotEqual {
                            lhs_value,
                            rhs_value,
                            ..
                        }) => {
                            // Verify SIR also evaluated the exact same `lhs_value`!
                            let empty = std::collections::BTreeMap::new();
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
                            if let Ok((sir_val, _)) = evaluate_function(
                                &module,
                                target_fn.id,
                                &x_sir,
                                budget.fuel_per_eval,
                            ) && sir_to_vcl_val(&sir_val) != lhs_value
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
                            return render_check_output(
                                format,
                                &sm,
                                &report,
                                3,
                                &kernel_certs,
                                &rendered_vcl,
                            );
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
            }
        }

        // Also dual-evaluate every point in `input_domain` to verify SIR == VCL!
        if let Some(dom) = &input_domain {
            let (points, _) = dom.enumerate_bounded(budget.max_inputs);
            for (idx, x) in points.iter().enumerate() {
                if let Ok((sir_val, _)) =
                    evaluate_function(&module, target_fn.id, x, budget.fuel_per_eval)
                {
                    let vcl_args: Vec<VclValue> = x.iter().map(sir_to_vcl_val).collect();
                    let goal = make_closed_value_goal(
                        format!("{}::point_{idx}", target_fn.name),
                        target_fn,
                        &vcl_args,
                        sir_to_vcl_val(&sir_val),
                    );
                    match check_eval_eq(&admitted, &goal, budget.fuel_per_eval) {
                        Ok(cert) => {
                            if kernel_certs.is_empty() && idx == 0 {
                                kernel_certs.push(cert);
                            }
                        }
                        Err(KernelError::BudgetExhausted { .. }) => {
                            return render_check_output(
                                format,
                                &sm,
                                &report,
                                3,
                                &kernel_certs,
                                &rendered_vcl,
                            );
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

        let code = report.finding.exit_code();
        return render_check_output(format, &sm, &report, code, &kernel_certs, &rendered_vcl);
    }

    let report = check_candidate(&module, target_fn, input_domain.as_ref(), &[], budget);
    let code = report.finding.exit_code();
    render_check_output(format, &sm, &report, code, &kernel_certs, &rendered_vcl)
}

fn sir_to_vcl_val(v: &SirValue) -> VclValue {
    match v {
        SirValue::Bool(b) => VclValue::Bool(*b),
        SirValue::Int(n) => VclValue::Int(n.clone()),
        SirValue::U64(u) => VclValue::U64(*u),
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

fn render_check_output(
    format: OutputFormat,
    sm: &SourceMap,
    report: &CheckReport,
    exit_code: i32,
    certs: &[VclCertificate],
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
            for cert in certs {
                let _ = writeln!(
                    &mut out,
                    "  vcl certificate: {} = {} [Proved for this closed call only, vcl={}]",
                    cert.goal_id, cert.canonical_value, cert.vcl_version
                );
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

#[allow(clippy::too_many_arguments)]
fn exec_diff(
    format: OutputFormat,
    old_file: &Path,
    new_file: &Path,
    old_target: &str,
    new_target: &str,
    inline_input: Option<&str>,
    domain_file: Option<&Path>,
    decisions_path: Option<&Path>,
    budget: SearchBudget,
) -> CliOutcome {
    let mut old_paths = vec![old_file.to_path_buf()];
    let new_paths = vec![new_file.to_path_buf()];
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

    let old_ptys: Vec<_> = old_fn.params.iter().map(|p| &p.ty).collect();
    let new_ptys: Vec<_> = new_fn.params.iter().map(|p| &p.ty).collect();
    if old_ptys != new_ptys || old_fn.ret_ty != new_fn.ret_ty {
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
        match load_toml_domains(&raw, &old_fn.params, None) {
            Ok((inp, _)) => inp,
            Err(d) => return render_diagnostics(format, Some(&old_sm), &[d]),
        }
    } else {
        None
    };

    let input_domain = if let Some(raw_in) = inline_input {
        match parse_inline_input_domain(raw_in, &old_fn.params) {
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
                        "yes (contract semantics changed)"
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
            }
            CliOutcome {
                exit_code,
                stdout: out,
                stderr: String::new(),
            }
        }
    }
}

fn exec_audit(format: OutputFormat, files: &[PathBuf], show_target: &str) -> CliOutcome {
    let sources = match load_source_files(files) {
        Ok(s) => s,
        Err(d) => return render_diagnostics(format, None, &[d]),
    };
    let (sm, sir_res) = compile(&sources);
    let module = match sir_res {
        Ok(m) => m,
        Err(diags) => return render_diagnostics(format, Some(&sm), &diags),
    };

    let Some(target_fn) = resolve_target_function(&module, show_target) else {
        let d = Diagnostic::new(
            DiagCode::E0202UnknownSymbol,
            format!("unknown function or spec '{show_target}' for `audit --show`"),
            None,
        );
        return render_diagnostics(format, Some(&sm), &[d]);
    };

    let lowered = match lower_function_env(&module, &sm, target_fn.id) {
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

    let admitted = match admit_env(&lowered.env) {
        Ok(a) => a,
        Err(ke) => {
            let d = Diagnostic::new(
                DiagCode::E0301KernelAdmission,
                ke.to_string(),
                Some(target_fn.span),
            );
            return render_diagnostics(format, Some(&sm), &[d]);
        }
    };

    let defs_rendered: Vec<String> = lowered
        .env
        .defs
        .iter()
        .map(|d| format_def(d, &lowered.env))
        .collect();
    let adef = admitted.get(lowered.target_def).unwrap();

    match format {
        OutputFormat::Json => {
            let payload = serde_json::json!({
                "command": "audit",
                "target": target_fn.name,
                "vcl_version": vouch_kernel::VCL_VERSION,
                "target_digest": adef.digest,
                "env_digest": admitted.env_digest(),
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
            let _ = writeln!(
                &mut out,
                "audit {} [admitted in {}, digest={}]",
                target_fn.name,
                vouch_kernel::VCL_VERSION,
                &adef.digest[..12]
            );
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
