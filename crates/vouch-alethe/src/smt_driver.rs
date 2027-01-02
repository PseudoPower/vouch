use std::collections::{BTreeMap, BTreeSet};
use std::io::Write;
use std::process::{Command, Stdio};

use num_traits::Signed;
use vouch_kernel::{
    AdmittedEnv, DefId, ProofObligation, VarId, VclBinOp, VclContainerOp, VclProp, VclTerm,
    VclType, VclUnaryOp, VclValue,
};
use vouch_sir::SirModule;

use crate::error::AletheError;
use crate::terms::{infer_term_type, peel_obligation, smt_sort_name};

/// Export a quantifier-free QF_UF / QF_LIA `ProofObligation` into a balanced SMT-LIB2
/// refutation script (`(set-logic ...)` + sorts/decls/defs + negated goal + `(check-sat)` + `(get-proof)`).
///
/// Admitted definitions whose bodies are directly representable in QF_UF + QF_LIA (and have no
/// `requires`) are emitted via `(define-fun ...)`. Definitions with unsupported bodies (e.g.
/// `FoldUntil`, `Match`) or preconditions are soundly abstracted as uninterpreted `(declare-fun ...)`.
pub fn emit_obligation_smt2(
    module: &SirModule,
    admitted: &AdmittedEnv,
    ob: &ProofObligation,
) -> Result<String, AletheError> {
    let peeled = peel_obligation(module, ob);

    let mut emitter = Smt2Emitter {
        admitted,
        custom_sorts: BTreeSet::new(),
        checked_value_decls: BTreeMap::new(),
        container_decls: BTreeMap::new(),
        referenced_defs: BTreeSet::new(),
        needs_all_logic: false,
    };

    let mut root_scope = BTreeMap::new();
    let mut root_names = BTreeMap::new();
    for (vid, name, ty) in &peeled.forall_params {
        emitter.record_type(ty);
        root_scope.insert(*vid, ty.clone());
        root_names.insert(*vid, name.clone());
    }

    let mut ant_strs = Vec::with_capacity(peeled.antecedents.len());
    for ant in &peeled.antecedents {
        ant_strs.push(emitter.format_prop(ant, &root_scope, &root_names)?);
    }
    let concl_str = emitter.format_prop(&peeled.conclusion, &root_scope, &root_names)?;

    // Expand transitive dependencies for every referenced VclDef whose body is QF-exportable.
    let mut def_order = Vec::new();
    let mut visited = BTreeSet::new();
    let mut def_bodies: BTreeMap<DefId, Option<String>> = BTreeMap::new();
    let initial_defs: Vec<DefId> = emitter.referenced_defs.iter().copied().collect();
    for did in initial_defs {
        emitter.visit_def_topo(did, &mut visited, &mut def_order, &mut def_bodies);
    }

    let mut out = String::new();
    let logic = if emitter.needs_all_logic {
        "ALL"
    } else {
        "QF_UFLIA"
    };
    out.push_str(&format!("(set-logic {logic})\n"));

    for sort in &emitter.custom_sorts {
        out.push_str(&format!("(declare-sort {} 0)\n", smt_symbol(sort)));
    }

    for (sort, (fn_name, inner_sort)) in &emitter.checked_value_decls {
        out.push_str(&format!(
            "(declare-fun |{fn_name}| ({}) {})\n",
            smt_symbol(sort),
            smt_symbol(inner_sort)
        ));
    }

    for (fn_name, (arg_sorts, ret_sort)) in &emitter.container_decls {
        let args = arg_sorts
            .iter()
            .map(|s| smt_symbol(s))
            .collect::<Vec<_>>()
            .join(" ");
        out.push_str(&format!(
            "(declare-fun {} ({args}) {})\n",
            smt_symbol(fn_name),
            smt_symbol(ret_sort)
        ));
    }

    for did in def_order {
        let Some(adef) = admitted.get(did) else {
            continue;
        };
        let def = &adef.def;
        let ret_sort = smt_symbol(&smt_sort_name(&def.ret_ty, admitted));
        match def_bodies.get(&did).and_then(Option::as_ref) {
            Some(body_smt) => {
                let params: Vec<String> = def
                    .params
                    .iter()
                    .map(|(_, pname, pty)| {
                        format!(
                            "({} {})",
                            smt_symbol(pname),
                            smt_symbol(&smt_sort_name(pty, admitted))
                        )
                    })
                    .collect();
                out.push_str(&format!(
                    "(define-fun {} ({}) {} {})\n",
                    smt_symbol(&def.name),
                    params.join(" "),
                    ret_sort,
                    body_smt
                ));
            }
            None => {
                let arg_sorts: Vec<String> = def
                    .params
                    .iter()
                    .map(|(_, _, pty)| smt_symbol(&smt_sort_name(pty, admitted)))
                    .collect();
                out.push_str(&format!(
                    "(declare-fun {} ({}) {})\n",
                    smt_symbol(&def.name),
                    arg_sorts.join(" "),
                    ret_sort
                ));
            }
        }
    }

    for (_, name, ty) in &peeled.forall_params {
        out.push_str(&format!(
            "(declare-const {} {})\n",
            smt_symbol(name),
            smt_symbol(&smt_sort_name(ty, admitted))
        ));
    }

    for (_, name, ty) in &peeled.forall_params {
        if let VclType::Checked { pred, .. } = ty
            && let Some(adef) = admitted.get(*pred)
        {
            let sort = smt_sort_name(ty, admitted);
            out.push_str(&format!(
                "(assert ({} (|checked_value${sort}| {})))\n",
                smt_symbol(&adef.def.name),
                smt_symbol(name)
            ));
        }
    }

    for ant in ant_strs {
        out.push_str(&format!("(assert {ant})\n"));
    }
    out.push_str(&format!("(assert (not {concl_str}))\n"));
    out.push_str("(check-sat)\n");
    out.push_str("(get-proof)\n");

    Ok(out)
}

/// Optional live invocation of `cvc5` producing an Alethe 2.0 proof stream.
/// Returns `AletheError::SolverUnavailable` if the binary cannot be spawned, or
/// `AletheError::SolverFailed` if the solver fails or does not return `unsat`.
pub fn run_cvc5_alethe(
    smt2: &str,
    solver_cmd: &str,
    timeout_ms: u64,
) -> Result<String, AletheError> {
    let mut child = Command::new(solver_cmd)
        .args([
            "--dump-proofs",
            "--proof-format-mode=alethe",
            "--proof-alethe-res-pivots",
            "--tlimit",
            &timeout_ms.to_string(),
            "-",
        ])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .map_err(|e| AletheError::SolverUnavailable {
            command: solver_cmd.to_string(),
            message: e.to_string(),
        })?;

    if let Some(mut stdin) = child.stdin.take() {
        stdin
            .write_all(smt2.as_bytes())
            .map_err(|e| AletheError::SolverFailed {
                message: format!("failed to write SMT-LIB2 query to solver stdin: {e}"),
            })?;
    }

    let output = child
        .wait_with_output()
        .map_err(|e| AletheError::SolverFailed {
            message: format!("failed waiting for solver process: {e}"),
        })?;

    if !output.status.success() {
        let stderr = String::from_utf8_lossy(&output.stderr);
        return Err(AletheError::SolverFailed {
            message: format!(
                "solver exited with status {}: {}",
                output.status,
                stderr.trim()
            ),
        });
    }

    let stdout = String::from_utf8(output.stdout).map_err(|e| AletheError::SolverFailed {
        message: format!("solver output was not valid UTF-8: {e}"),
    })?;

    let first_line = stdout
        .lines()
        .map(str::trim)
        .find(|line| !line.is_empty() && !line.starts_with(';'))
        .unwrap_or("");

    if first_line != "unsat" && first_line != "(unsat)" {
        return Err(AletheError::SolverFailed {
            message: format!("solver did not report `unsat` (first response line: '{first_line}')"),
        });
    }

    Ok(stdout)
}

struct Smt2Emitter<'a> {
    admitted: &'a AdmittedEnv,
    custom_sorts: BTreeSet<String>,
    checked_value_decls: BTreeMap<String, (String, String)>,
    container_decls: BTreeMap<String, (Vec<String>, String)>,
    referenced_defs: BTreeSet<DefId>,
    needs_all_logic: bool,
}

impl<'a> Smt2Emitter<'a> {
    fn record_type(&mut self, ty: &VclType) {
        if !matches!(ty, VclType::Bool | VclType::Int) {
            self.custom_sorts.insert(smt_sort_name(ty, self.admitted));
        }
        match ty {
            VclType::Option(inner) | VclType::List(inner) => self.record_type(inner),
            VclType::Map(k, v) => {
                self.record_type(k);
                self.record_type(v);
            }
            VclType::Tuple(ts) => {
                for t in ts {
                    self.record_type(t);
                }
            }
            VclType::Step { ret_ty, state_ty } => {
                self.record_type(ret_ty);
                self.record_type(state_ty);
            }
            VclType::Checked { inner, pred } => {
                self.record_type(inner);
                let sort = smt_sort_name(ty, self.admitted);
                let inner_sort = smt_sort_name(inner, self.admitted);
                self.checked_value_decls
                    .insert(sort.clone(), (format!("checked_value${sort}"), inner_sort));
                self.referenced_defs.insert(*pred);
            }
            _ => {}
        }
    }

    fn visit_def_topo(
        &mut self,
        did: DefId,
        visited: &mut BTreeSet<DefId>,
        order: &mut Vec<DefId>,
        bodies: &mut BTreeMap<DefId, Option<String>>,
    ) {
        if !visited.insert(did) {
            return;
        }
        let Some(adef) = self.admitted.get(did) else {
            return;
        };
        let def = &adef.def;
        for (_, _, pty) in &def.params {
            self.record_type(pty);
        }
        self.record_type(&def.ret_ty);

        if def.requires.is_some() {
            bodies.insert(did, None);
            order.push(did);
            return;
        }

        let mut scope = BTreeMap::new();
        let mut names = BTreeMap::new();
        for (vid, pname, pty) in &def.params {
            scope.insert(*vid, pty.clone());
            names.insert(*vid, pname.clone());
        }

        let prev_refs = self.referenced_defs.clone();
        let prev_sorts = self.custom_sorts.clone();
        let prev_checked = self.checked_value_decls.clone();
        let prev_containers = self.container_decls.clone();
        let prev_all = self.needs_all_logic;

        match self.format_term(&def.body, &scope, &names) {
            Ok(body_smt) => {
                let newly_referenced: Vec<DefId> = self
                    .referenced_defs
                    .difference(&prev_refs)
                    .copied()
                    .collect();
                for callee in newly_referenced {
                    self.visit_def_topo(callee, visited, order, bodies);
                }
                bodies.insert(did, Some(body_smt));
            }
            Err(_) => {
                // Soundly abstract definitions with non-QF constructs (e.g. FoldUntil/Match)
                // as uninterpreted functions rather than failing the whole obligation export.
                self.referenced_defs = prev_refs;
                self.custom_sorts = prev_sorts;
                self.checked_value_decls = prev_checked;
                self.container_decls = prev_containers;
                self.needs_all_logic = prev_all;
                bodies.insert(did, None);
            }
        }
        order.push(did);
    }

    fn format_prop(
        &mut self,
        prop: &VclProp,
        scope: &BTreeMap<VarId, VclType>,
        names: &BTreeMap<VarId, String>,
    ) -> Result<String, AletheError> {
        match prop {
            VclProp::Eq(a, b) => Ok(format!(
                "(= {} {})",
                self.format_term(a, scope, names)?,
                self.format_term(b, scope, names)?
            )),
            VclProp::BoolTrue(t) => self.format_term(t, scope, names),
            VclProp::Not(p) => Ok(format!("(not {})", self.format_prop(p, scope, names)?)),
            VclProp::And(a, b) => Ok(format!(
                "(and {} {})",
                self.format_prop(a, scope, names)?,
                self.format_prop(b, scope, names)?
            )),
            VclProp::Implies(a, b) => Ok(format!(
                "(=> {} {})",
                self.format_prop(a, scope, names)?,
                self.format_prop(b, scope, names)?
            )),
            VclProp::Forall { .. } => Err(AletheError::UnsupportedObligation {
                reason:
                    "nested universal quantifiers inside obligation matrix are outside QF_UFLIA"
                        .to_string(),
            }),
        }
    }

    fn format_term(
        &mut self,
        term: &VclTerm,
        scope: &BTreeMap<VarId, VclType>,
        names: &BTreeMap<VarId, String>,
    ) -> Result<String, AletheError> {
        match term {
            VclTerm::Lit { value, .. } => self.format_value(value),
            VclTerm::Var { id, .. } => {
                let name = names
                    .get(id)
                    .cloned()
                    .unwrap_or_else(|| format!("v${}", id.0));
                Ok(smt_symbol(&name))
            }
            VclTerm::Let {
                var, ty, val, body, ..
            } => {
                self.record_type(ty);
                let val_s = self.format_term(val, scope, names)?;
                let lname = format!("v${}", var.0);
                let mut inner_scope = scope.clone();
                inner_scope.insert(*var, ty.clone());
                let mut inner_names = names.clone();
                inner_names.insert(*var, lname.clone());
                let body_s = self.format_term(body, &inner_scope, &inner_names)?;
                Ok(format!("(let (({} {val_s})) {body_s})", smt_symbol(&lname)))
            }
            VclTerm::Unary { op, expr, .. } => {
                let inner = self.format_term(expr, scope, names)?;
                match op {
                    VclUnaryOp::Neg => Ok(format!("(- {inner})")),
                    VclUnaryOp::Not => Ok(format!("(not {inner})")),
                }
            }
            VclTerm::Binary { op, lhs, rhs, .. } => {
                let l = self.format_term(lhs, scope, names)?;
                let r = self.format_term(rhs, scope, names)?;
                let op_str = match op {
                    VclBinOp::Add => "+",
                    VclBinOp::Sub => "-",
                    VclBinOp::Mul => {
                        if !is_int_lit_term(lhs) && !is_int_lit_term(rhs) {
                            self.needs_all_logic = true;
                        }
                        "*"
                    }
                    VclBinOp::Div => {
                        self.needs_all_logic = true;
                        "div"
                    }
                    VclBinOp::Mod => {
                        self.needs_all_logic = true;
                        "mod"
                    }
                    VclBinOp::Eq => "=",
                    VclBinOp::Ne => "distinct",
                    VclBinOp::Lt => "<",
                    VclBinOp::Le => "<=",
                    VclBinOp::Gt => ">",
                    VclBinOp::Ge => ">=",
                };
                Ok(format!("({op_str} {l} {r})"))
            }
            VclTerm::If {
                cond,
                then_branch,
                else_branch,
                ..
            } => Ok(format!(
                "(ite {} {} {})",
                self.format_term(cond, scope, names)?,
                self.format_term(then_branch, scope, names)?,
                self.format_term(else_branch, scope, names)?
            )),
            VclTerm::Call { callee, args, .. } => {
                let adef = self.admitted.get(*callee).ok_or_else(|| {
                    AletheError::UnsupportedObligation {
                        reason: format!("unknown callee DefId({})", callee.0),
                    }
                })?;
                self.referenced_defs.insert(*callee);
                let mut fargs = Vec::with_capacity(args.len());
                for a in args {
                    fargs.push(self.format_term(a, scope, names)?);
                }
                if fargs.is_empty() {
                    Ok(smt_symbol(&adef.def.name))
                } else {
                    Ok(format!(
                        "({} {})",
                        smt_symbol(&adef.def.name),
                        fargs.join(" ")
                    ))
                }
            }
            VclTerm::Container { op, .. } => self.format_container_op(op, scope, names),
            VclTerm::CheckedValue { expr, .. } => {
                let expr_ty = infer_term_type(expr, scope, self.admitted).ok_or_else(|| {
                    AletheError::UnsupportedObligation {
                        reason: "cannot infer Checked<T, P> operand type for CheckedValue"
                            .to_string(),
                    }
                })?;
                if !matches!(expr_ty, VclType::Checked { .. }) {
                    return Err(AletheError::UnsupportedObligation {
                        reason: format!("CheckedValue operand has non-Checked type '{expr_ty}'"),
                    });
                }
                self.record_type(&expr_ty);
                let sort = smt_sort_name(&expr_ty, self.admitted);
                let inner = self.format_term(expr, scope, names)?;
                Ok(format!("(|checked_value${sort}| {inner})"))
            }
            other => Err(AletheError::UnsupportedObligation {
                reason: format!(
                    "VCL term variant '{}' is outside the QF_UF/QF_LIA SMT-LIB2 export fragment",
                    term_variant_name(other)
                ),
            }),
        }
    }

    fn format_value(&mut self, value: &VclValue) -> Result<String, AletheError> {
        match value {
            VclValue::Bool(b) => Ok(if *b { "true" } else { "false" }.to_string()),
            VclValue::Int(n) => {
                if n.is_negative() {
                    Ok(format!("(- {})", n.abs()))
                } else {
                    Ok(n.to_string())
                }
            }
            _ => Err(AletheError::UnsupportedObligation {
                reason: format!("value literal '{value}' is outside QF_UFLIA export fragment"),
            }),
        }
    }

    fn format_container_op(
        &mut self,
        op: &VclContainerOp,
        scope: &BTreeMap<VarId, VclType>,
        names: &BTreeMap<VarId, String>,
    ) -> Result<String, AletheError> {
        let (fn_name, raw_args): (&str, Vec<&VclTerm>) = match op {
            VclContainerOp::MapKeys { map } => ("map_keys", vec![map]),
            VclContainerOp::MapValues { map } => ("map_values_list", vec![map]),
            VclContainerOp::ListSumInt { list } => ("list_sum", vec![list]),
            VclContainerOp::ListLen { list } => ("list_len", vec![list]),
            VclContainerOp::MapLen { map } => ("map_len", vec![map]),
            VclContainerOp::ListConcat { lhs, rhs } => ("list_concat", vec![lhs, rhs]),
            VclContainerOp::ListGet { list, index } => ("list_get", vec![list, index]),
            VclContainerOp::ListContains { list, elem } => ("list_contains", vec![list, elem]),
            VclContainerOp::ListPush { list, elem } => ("list_push", vec![list, elem]),
            VclContainerOp::MapContains { map, key } => ("map_contains", vec![map, key]),
            VclContainerOp::MapGet { map, key } => ("map_get", vec![map, key]),
            VclContainerOp::MapRemove { map, key } => ("map_remove", vec![map, key]),
            VclContainerOp::MapSet { map, key, val } => ("map_set", vec![map, key, val]),
            VclContainerOp::BytesLen { .. }
            | VclContainerOp::BytesIsEmpty { .. }
            | VclContainerOp::BytesGet { .. }
            | VclContainerOp::BytesSlice { .. }
            | VclContainerOp::BytesToList { .. }
            | VclContainerOp::BytesFromList { .. } => {
                return Err(AletheError::UnsupportedObligation {
                    reason:
                        "Bytes operations are outside the QF_UF/QF_LIA SMT-LIB2 export fragment"
                            .to_string(),
                });
            }
        };

        let container_term = VclTerm::Container {
            op: op.clone(),
            origin: None,
        };
        let ret_ty = infer_term_type(&container_term, scope, self.admitted).ok_or_else(|| {
            AletheError::UnsupportedObligation {
                reason: format!("cannot infer return type for container op '{fn_name}'"),
            }
        })?;
        self.record_type(&ret_ty);
        let ret_sort = smt_sort_name(&ret_ty, self.admitted);

        let mut arg_sorts = Vec::with_capacity(raw_args.len());
        let mut arg_strs = Vec::with_capacity(raw_args.len());
        for a in raw_args {
            let aty = infer_term_type(a, scope, self.admitted).ok_or_else(|| {
                AletheError::UnsupportedObligation {
                    reason: format!("cannot infer argument type for container op '{fn_name}'"),
                }
            })?;
            self.record_type(&aty);
            arg_sorts.push(smt_sort_name(&aty, self.admitted));
            arg_strs.push(self.format_term(a, scope, names)?);
        }

        if let Some((existing_args, existing_ret)) = self.container_decls.get(fn_name)
            && (existing_args != &arg_sorts || existing_ret != &ret_sort)
        {
            return Err(AletheError::UnsupportedObligation {
                reason: format!(
                    "polymorphic container op '{fn_name}' used at multiple distinct sorts in one obligation"
                ),
            });
        }
        self.container_decls
            .insert(fn_name.to_string(), (arg_sorts, ret_sort));

        Ok(format!("({} {})", smt_symbol(fn_name), arg_strs.join(" ")))
    }
}

fn is_int_lit_term(term: &VclTerm) -> bool {
    match term {
        VclTerm::Lit {
            value: VclValue::Int(_),
            ..
        } => true,
        VclTerm::Unary {
            op: VclUnaryOp::Neg,
            expr,
            ..
        } => is_int_lit_term(expr),
        _ => false,
    }
}

fn term_variant_name(term: &VclTerm) -> &'static str {
    match term {
        VclTerm::TupleLit { .. } => "TupleLit",
        VclTerm::TupleProj { .. } => "TupleProj",
        VclTerm::SomeLit { .. } => "SomeLit",
        VclTerm::NoneLit { .. } => "NoneLit",
        VclTerm::ListLit { .. } => "ListLit",
        VclTerm::ListCons { .. } => "ListCons",
        VclTerm::MapLit { .. } => "MapLit",
        VclTerm::StructLit { .. } => "StructLit",
        VclTerm::FieldProj { .. } => "FieldProj",
        VclTerm::EnumLit { .. } => "EnumLit",
        VclTerm::StepContinue { .. } => "StepContinue",
        VclTerm::StepReturn { .. } => "StepReturn",
        VclTerm::Match { .. } => "Match",
        VclTerm::FoldUntil { .. } => "FoldUntil",
        VclTerm::ListFold { .. } => "ListFold",
        VclTerm::ListMap { .. } => "ListMap",
        VclTerm::ListFilter { .. } => "ListFilter",
        VclTerm::MapMapValues { .. } => "MapMapValues",
        VclTerm::CheckedCheck { .. } => "CheckedCheck",
        VclTerm::CheckedFromProved { .. } => "CheckedFromProved",
        VclTerm::CheckedValue { .. } => "CheckedValue",
        VclTerm::IntCast { .. } => "IntCast",
        _ => "Other",
    }
}

fn smt_symbol(raw: &str) -> String {
    let simple = !raw.is_empty()
        && !raw.as_bytes()[0].is_ascii_digit()
        && raw.bytes().all(|b| {
            b.is_ascii_alphanumeric()
                || matches!(
                    b,
                    b'~' | b'!'
                        | b'@'
                        | b'$'
                        | b'%'
                        | b'^'
                        | b'&'
                        | b'*'
                        | b'_'
                        | b'-'
                        | b'+'
                        | b'='
                        | b'<'
                        | b'>'
                        | b'.'
                        | b'?'
                        | b'/'
                )
        });
    if simple {
        raw.to_string()
    } else {
        format!("|{}|", raw.replace(['|', '\\'], "_"))
    }
}
