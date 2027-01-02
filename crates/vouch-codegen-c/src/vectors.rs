//! Static `const` C11 oracle test-vector and header emitter (`Route A`).

use std::collections::BTreeMap;
use std::fmt::Write as _;

use num_traits::ToPrimitive;

use vouch_explore::SirValue;
use vouch_front::ast::ValType;
use vouch_sir::{SirModule, SirParam};

use crate::C11ExportError;
use crate::layout::{
    C11_ABI_VERSION, C11LayoutRegistry, C11Prefix, disambiguate_member_names, sanitize_slug_part,
};

/// Origin category of an exported C11 oracle test case.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum C11CaseKind {
    DecisionExact,
    DecisionWhere,
    SampledOracle,
    CorpusRegression,
}

impl C11CaseKind {
    fn c_enum_const(self, prefix_upper: &str) -> String {
        match self {
            C11CaseKind::DecisionExact => format!("{prefix_upper}_CASE_DECISION_EXACT"),
            C11CaseKind::DecisionWhere => format!("{prefix_upper}_CASE_DECISION_WHERE"),
            C11CaseKind::SampledOracle => format!("{prefix_upper}_CASE_SAMPLED_ORACLE"),
            C11CaseKind::CorpusRegression => format!("{prefix_upper}_CASE_CORPUS_REGRESSION"),
        }
    }
}

/// A single closed oracle test vector ready for static C11 serialization.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct C11OracleCase {
    pub name: String,
    pub kind: C11CaseKind,
    pub inputs: Vec<SirValue>,
    pub expected: Option<SirValue>,
}

/// Emit a complete, zero-heap ISO C11 oracle header (`-std=c11 -Wall -Wextra -Werror -Wpedantic`).
pub fn emit_c11_oracle_header(
    module: &SirModule,
    prefix: &C11Prefix,
    target_name: &str,
    sir_digest: &str,
    params: &[SirParam],
    ret_ty: &ValType,
    cases: &[C11OracleCase],
) -> Result<String, C11ExportError> {
    let target_slug = sanitize_slug_part(target_name);
    let target_upper = target_slug.to_ascii_uppercase();
    let p_lo = &prefix.lower;
    let p_up = &prefix.upper;

    let extra_reserved = vec![
        format!("{p_lo}_{target_slug}_input_t"),
        format!("{p_lo}_{target_slug}_case_t"),
        format!("{p_lo}_{target_slug}_cases"),
        format!("{p_lo}_{target_slug}_check_output"),
    ];
    let mut roots: Vec<ValType> = params.iter().map(|p| p.ty.clone()).collect();
    roots.push(ret_ty.clone());

    let layout = C11LayoutRegistry::build(module, prefix.clone(), &roots, &extra_reserved)?;
    let c_param_names = disambiguate_member_names(params.iter().map(|p| p.name.as_str()));

    let mut emitter = VectorEmitter {
        module,
        layout: &layout,
        prefix,
        target_slug: &target_slug,
        next_vec_id: 0,
        hoisted_arrays: String::new(),
    };

    let mut case_inits = Vec::with_capacity(cases.len());
    for (idx, tc) in cases.iter().enumerate() {
        let ctx = format!("case #{idx} ('{}')", tc.name);
        if tc.inputs.len() != params.len() {
            return Err(C11ExportError::TypeValueMismatch {
                expected: format!("{} argument(s)", params.len()),
                context: ctx,
            });
        }

        let input_init = if params.is_empty() {
            "{ ._empty = (uint8_t)0u }".to_string()
        } else {
            let mut fields = Vec::with_capacity(params.len());
            for ((p, c_pname), val) in params.iter().zip(&c_param_names).zip(&tc.inputs) {
                let fctx = format!("{ctx} parameter '{}'", p.name);
                let init = emitter.emit_value_init(val, &p.ty, &fctx)?;
                fields.push(format!(".{c_pname} = {init}"));
            }
            format!("{{ {} }}", fields.join(", "))
        };

        let (has_expected, expected_init) = match &tc.expected {
            Some(exp_val) => {
                let ectx = format!("{ctx} expected output");
                ("true", emitter.emit_value_init(exp_val, ret_ty, &ectx)?)
            }
            None => ("false", emitter.zero_init(ret_ty)?),
        };

        let name_lit = format_c_string_literal(&tc.name);
        let kind_const = tc.kind.c_enum_const(p_up);
        case_inits.push(format!(
            "    {{\n\
             \x20       .name = {name_lit},\n\
             \x20       .kind = {kind_const},\n\
             \x20       .input = {input_init},\n\
             \x20       .has_expected = {has_expected},\n\
             \x20       .expected = {expected_init}\n\
             \x20   }}"
        ));
    }

    let mut out = String::new();
    let header_guard = format!("{p_up}_{target_upper}_H");
    let _ = writeln!(out, "#ifndef {header_guard}");
    let _ = writeln!(out, "#define {header_guard}\n");
    let _ = writeln!(out, "#include <stdbool.h>");
    let _ = writeln!(out, "#include <stddef.h>");
    let _ = writeln!(out, "#include <stdint.h>\n");

    let _ = writeln!(out, "#ifndef VOUCH_C11_UNUSED");
    let _ = writeln!(out, "#if defined(__GNUC__) || defined(__clang__)");
    let _ = writeln!(out, "#define VOUCH_C11_UNUSED __attribute__((unused))");
    let _ = writeln!(out, "#else");
    let _ = writeln!(out, "#define VOUCH_C11_UNUSED");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "#endif\n");

    let _ = writeln!(out, "#ifndef {p_up}_ABI_VERSION");
    let _ = writeln!(
        out,
        "#define {p_up}_ABI_VERSION {}",
        format_c_string_literal(C11_ABI_VERSION)
    );
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "#ifndef {p_up}_SIR_DIGEST");
    let _ = writeln!(
        out,
        "#define {p_up}_SIR_DIGEST {}",
        format_c_string_literal(sir_digest)
    );
    let _ = writeln!(out, "#endif");
    let _ = writeln!(
        out,
        "#define {p_up}_{target_upper}_SIR_DIGEST {}",
        format_c_string_literal(sir_digest)
    );
    let _ = writeln!(
        out,
        "#define {p_up}_{target_upper}_CASE_COUNT {}u\n",
        cases.len()
    );

    layout.emit_declarations(module, &mut out);

    let _ = writeln!(out, "#ifndef {p_up}_CASE_KIND_T_DEFINED");
    let _ = writeln!(out, "#define {p_up}_CASE_KIND_T_DEFINED");
    let _ = writeln!(out, "typedef enum {{");
    let _ = writeln!(out, "    {p_up}_CASE_DECISION_EXACT = 0,");
    let _ = writeln!(out, "    {p_up}_CASE_DECISION_WHERE = 1,");
    let _ = writeln!(out, "    {p_up}_CASE_SAMPLED_ORACLE = 2,");
    let _ = writeln!(out, "    {p_up}_CASE_CORPUS_REGRESSION = 3");
    let _ = writeln!(out, "}} {p_lo}_case_kind_t;");
    let _ = writeln!(out, "#endif\n");

    let input_ty = format!("{p_lo}_{target_slug}_input_t");
    let case_ty = format!("{p_lo}_{target_slug}_case_t");
    let ret_c_ty = layout.c_type(ret_ty);

    let _ = writeln!(out, "typedef struct {{");
    if params.is_empty() {
        let _ = writeln!(out, "    uint8_t _empty;");
    } else {
        for (p, c_pname) in params.iter().zip(&c_param_names) {
            let _ = writeln!(out, "    {} {c_pname};", layout.c_type(&p.ty));
        }
    }
    let _ = writeln!(out, "}} {input_ty};\n");

    let _ = writeln!(out, "typedef struct {{");
    let _ = writeln!(out, "    const char *name;");
    let _ = writeln!(out, "    {p_lo}_case_kind_t kind;");
    let _ = writeln!(out, "    {input_ty} input;");
    let _ = writeln!(out, "    bool has_expected;");
    let _ = writeln!(out, "    {ret_c_ty} expected;");
    let _ = writeln!(out, "}} {case_ty};\n");

    if !emitter.hoisted_arrays.is_empty() {
        out.push_str(&emitter.hoisted_arrays);
    }

    if case_inits.is_empty() {
        let _ = writeln!(
            out,
            "VOUCH_C11_UNUSED static const {case_ty} *const {p_lo}_{target_slug}_cases = NULL;\n"
        );
    } else {
        let _ = writeln!(
            out,
            "VOUCH_C11_UNUSED static const {case_ty} {p_lo}_{target_slug}_cases[{}] = {{",
            case_inits.len()
        );
        out.push_str(&case_inits.join(",\n"));
        out.push_str("\n};\n\n");
    }

    let check_expr = layout.field_eq_expr(ret_ty, "_vouch_tc->expected", "*_vouch_actual");
    let _ = writeln!(
        out,
        "/* Returns true iff _vouch_tc != NULL, _vouch_actual != NULL, _vouch_tc->has_expected is true,\n\
         * and *_vouch_actual structurally matches _vouch_tc->expected. Returns false when\n\
         * !_vouch_tc->has_expected (no concrete oracle value attached). */\n\
         VOUCH_C11_UNUSED static inline bool {p_lo}_{target_slug}_check_output(\n\
         \x20   const {case_ty} *_vouch_tc,\n\
         \x20   const {ret_c_ty} *_vouch_actual)\n\
         {{\n\
         \x20   if (_vouch_tc == NULL || _vouch_actual == NULL || !_vouch_tc->has_expected) {{\n\
         \x20       return false;\n\
         \x20   }}\n\
         \x20   return {check_expr};\n\
         }}\n"
    );

    let _ = writeln!(out, "#endif /* {header_guard} */");
    Ok(out)
}

struct VectorEmitter<'a> {
    module: &'a SirModule,
    layout: &'a C11LayoutRegistry,
    prefix: &'a C11Prefix,
    target_slug: &'a str,
    next_vec_id: usize,
    hoisted_arrays: String,
}

impl VectorEmitter<'_> {
    fn alloc_vec_name(&mut self) -> String {
        let id = self.next_vec_id;
        self.next_vec_id += 1;
        format!("{}_{}_vec_{id}", self.prefix.lower, self.target_slug)
    }

    fn emit_value_init(
        &mut self,
        val: &SirValue,
        ty: &ValType,
        context: &str,
    ) -> Result<String, C11ExportError> {
        match (val, ty) {
            (SirValue::Bool(b), ValType::Bool) => Ok(if *b { "true" } else { "false" }.to_string()),
            (SirValue::U64(u), ValType::U64) => Ok(format!("{u}ULL")),
            (SirValue::Int(n), ValType::Int) => format_i64_literal(n, context),
            (SirValue::Tuple(vs), ValType::Tuple(ts)) => {
                if vs.len() != ts.len() {
                    return Err(C11ExportError::TypeValueMismatch {
                        expected: ty.to_string(),
                        context: context.to_string(),
                    });
                }
                if ts.is_empty() {
                    return Ok("{ ._unit = (uint8_t)0u }".to_string());
                }
                let mut parts = Vec::with_capacity(ts.len());
                for (idx, (v, t)) in vs.iter().zip(ts).enumerate() {
                    let sub_ctx = format!("{context}.{idx}");
                    let init = self.emit_value_init(v, t, &sub_ctx)?;
                    parts.push(format!(".f{idx} = {init}"));
                }
                Ok(format!("{{ {} }}", parts.join(", ")))
            }
            (SirValue::Option(opt), ValType::Option(inner)) => match opt {
                None => Ok(format!(
                    "{{ .is_some = false, .value = {} }}",
                    self.zero_init(inner)?
                )),
                Some(v) => {
                    let sub_ctx = format!("{context}.Some");
                    let init = self.emit_value_init(v, inner, &sub_ctx)?;
                    Ok(format!("{{ .is_some = true, .value = {init} }}"))
                }
            },
            (SirValue::List(items), ValType::List(elem_ty)) => {
                if items.is_empty() {
                    return Ok("{ .data = NULL, .len = (size_t)0u }".to_string());
                }
                let mut elem_inits = Vec::with_capacity(items.len());
                for (idx, item) in items.iter().enumerate() {
                    let sub_ctx = format!("{context}[{idx}]");
                    elem_inits.push(self.emit_value_init(item, elem_ty, &sub_ctx)?);
                }
                let vec_name = self.alloc_vec_name();
                let elem_c_ty = self.layout.c_type(elem_ty);
                let _ = writeln!(
                    self.hoisted_arrays,
                    "VOUCH_C11_UNUSED static const {elem_c_ty} {vec_name}[{}] = {{",
                    elem_inits.len()
                );
                for (idx, init) in elem_inits.iter().enumerate() {
                    let comma = if idx + 1 < elem_inits.len() { "," } else { "" };
                    let _ = writeln!(self.hoisted_arrays, "    {init}{comma}");
                }
                self.hoisted_arrays.push_str("};\n\n");
                Ok(format!(
                    "{{ .data = {vec_name}, .len = (size_t){}u }}",
                    items.len()
                ))
            }
            (SirValue::Map(entries), ValType::Map(k_ty, v_ty)) => {
                if entries.is_empty() {
                    return Ok("{ .entries = NULL, .len = (size_t)0u }".to_string());
                }
                let mut entry_inits = Vec::with_capacity(entries.len());
                for (idx, (k, v)) in entries.iter().enumerate() {
                    let k_ctx = format!("{context}.key[{idx}]");
                    let v_ctx = format!("{context}.val[{idx}]");
                    let k_init = self.emit_value_init(k, k_ty, &k_ctx)?;
                    let v_init = self.emit_value_init(v, v_ty, &v_ctx)?;
                    entry_inits.push(format!("{{ .key = {k_init}, .value = {v_init} }}"));
                }
                let vec_name = self.alloc_vec_name();
                let entry_c_ty = self.layout.entry_type(k_ty, v_ty);
                let _ = writeln!(
                    self.hoisted_arrays,
                    "VOUCH_C11_UNUSED static const {entry_c_ty} {vec_name}[{}] = {{",
                    entry_inits.len()
                );
                for (idx, init) in entry_inits.iter().enumerate() {
                    let comma = if idx + 1 < entry_inits.len() { "," } else { "" };
                    let _ = writeln!(self.hoisted_arrays, "    {init}{comma}");
                }
                self.hoisted_arrays.push_str("};\n\n");
                Ok(format!(
                    "{{ .entries = {vec_name}, .len = (size_t){}u }}",
                    entries.len()
                ))
            }
            (SirValue::Checked { value, .. }, ValType::Checked { inner, .. }) => {
                let sub_ctx = format!("{context}.value");
                let inner_init = self.emit_value_init(value, inner, &sub_ctx)?;
                Ok(format!("{{ .value = {inner_init} }}"))
            }
            (SirValue::Struct { fields, .. }, ValType::Struct(sid, sname)) => {
                let sdecl =
                    self.module
                        .struct_decl(*sid)
                        .ok_or(C11ExportError::UnknownTypeDecl {
                            kind: "struct",
                            name: sname.clone(),
                        })?;
                if sdecl.fields.is_empty() {
                    return Ok("{ ._empty = (uint8_t)0u }".to_string());
                }
                let by_name: BTreeMap<&str, &SirValue> =
                    fields.iter().map(|(n, v)| (n.as_str(), v)).collect();
                let sinfo = &self.layout.structs[sid];
                let mut parts = Vec::with_capacity(sdecl.fields.len());
                for (idx, ((fname, fty), c_fname)) in
                    sdecl.fields.iter().zip(&sinfo.c_fields).enumerate()
                {
                    let fval = by_name
                        .get(fname.as_str())
                        .copied()
                        .or_else(|| fields.get(idx).filter(|(n, _)| n == fname).map(|(_, v)| v))
                        .ok_or_else(|| C11ExportError::TypeValueMismatch {
                            expected: format!("struct {sname} field '{fname}'"),
                            context: context.to_string(),
                        })?;
                    let sub_ctx = format!("{context}.{fname}");
                    let init = self.emit_value_init(fval, fty, &sub_ctx)?;
                    parts.push(format!(".{c_fname} = {init}"));
                }
                Ok(format!("{{ {} }}", parts.join(", ")))
            }
            (
                SirValue::Enum {
                    variant_idx,
                    variant_name,
                    payload,
                    ..
                },
                ValType::Enum(eid, ename),
            ) => {
                let edecl = self
                    .module
                    .enum_decl(*eid)
                    .ok_or(C11ExportError::UnknownTypeDecl {
                        kind: "enum",
                        name: ename.clone(),
                    })?;
                let resolved_idx = if edecl
                    .variants
                    .get(*variant_idx)
                    .is_some_and(|(vn, _)| vn == variant_name)
                {
                    *variant_idx
                } else {
                    edecl
                        .variants
                        .iter()
                        .position(|(vn, _)| vn == variant_name)
                        .ok_or_else(|| C11ExportError::TypeValueMismatch {
                            expected: format!("enum {ename} variant '{variant_name}'"),
                            context: context.to_string(),
                        })?
                };
                let einfo = &self.layout.enums[eid];
                let tag_const = &einfo.tag_consts[resolved_idx];
                let (_, pty_opt) = &edecl.variants[resolved_idx];

                if !einfo.has_payload {
                    if payload.is_some() {
                        return Err(C11ExportError::TypeValueMismatch {
                            expected: format!("{ename}::{variant_name} unit variant"),
                            context: context.to_string(),
                        });
                    }
                    return Ok(format!("{{ .tag = {tag_const} }}"));
                }

                match (pty_opt, payload) {
                    (Some(pty), Some(pval)) => {
                        let mem = einfo.union_members[resolved_idx]
                            .as_deref()
                            .expect("payload variant union member");
                        let sub_ctx = format!("{context}::{variant_name}");
                        let init = self.emit_value_init(pval, pty, &sub_ctx)?;
                        Ok(format!(
                            "{{ .tag = {tag_const}, .data = {{ .{mem} = {init} }} }}"
                        ))
                    }
                    (None, None) => {
                        let (first_idx, first_pty) = edecl
                            .variants
                            .iter()
                            .enumerate()
                            .find_map(|(i, (_, p))| p.as_ref().map(|t| (i, t)))
                            .expect("has_payload guarantees at least one payload variant");
                        let first_mem = einfo.union_members[first_idx]
                            .as_deref()
                            .expect("payload variant union member");
                        let z = self.zero_init(first_pty)?;
                        Ok(format!(
                            "{{ .tag = {tag_const}, .data = {{ .{first_mem} = {z} }} }}"
                        ))
                    }
                    _ => Err(C11ExportError::TypeValueMismatch {
                        expected: format!("{ename}::{variant_name}"),
                        context: context.to_string(),
                    }),
                }
            }
            _ => Err(C11ExportError::TypeValueMismatch {
                expected: ty.to_string(),
                context: context.to_string(),
            }),
        }
    }

    fn zero_init(&self, ty: &ValType) -> Result<String, C11ExportError> {
        match ty {
            ValType::Bool => Ok("false".to_string()),
            ValType::U64 => Ok("0ULL".to_string()),
            ValType::Int => Ok("0LL".to_string()),
            ValType::Tuple(ts) => {
                if ts.is_empty() {
                    Ok("{ ._unit = (uint8_t)0u }".to_string())
                } else {
                    let mut parts = Vec::with_capacity(ts.len());
                    for (idx, t) in ts.iter().enumerate() {
                        parts.push(format!(".f{idx} = {}", self.zero_init(t)?));
                    }
                    Ok(format!("{{ {} }}", parts.join(", ")))
                }
            }
            ValType::Option(inner) => Ok(format!(
                "{{ .is_some = false, .value = {} }}",
                self.zero_init(inner)?
            )),
            ValType::List(_) => Ok("{ .data = NULL, .len = (size_t)0u }".to_string()),
            ValType::Map(_, _) => Ok("{ .entries = NULL, .len = (size_t)0u }".to_string()),
            ValType::Checked { inner, .. } => {
                Ok(format!("{{ .value = {} }}", self.zero_init(inner)?))
            }
            ValType::Struct(sid, sname) => {
                let sdecl =
                    self.module
                        .struct_decl(*sid)
                        .ok_or(C11ExportError::UnknownTypeDecl {
                            kind: "struct",
                            name: sname.clone(),
                        })?;
                if sdecl.fields.is_empty() {
                    Ok("{ ._empty = (uint8_t)0u }".to_string())
                } else {
                    let sinfo = &self.layout.structs[sid];
                    let mut parts = Vec::with_capacity(sdecl.fields.len());
                    for ((_, fty), c_fname) in sdecl.fields.iter().zip(&sinfo.c_fields) {
                        parts.push(format!(".{c_fname} = {}", self.zero_init(fty)?));
                    }
                    Ok(format!("{{ {} }}", parts.join(", ")))
                }
            }
            ValType::Enum(eid, ename) => {
                let edecl = self
                    .module
                    .enum_decl(*eid)
                    .ok_or(C11ExportError::UnknownTypeDecl {
                        kind: "enum",
                        name: ename.clone(),
                    })?;
                let einfo = &self.layout.enums[eid];
                let first_tag =
                    einfo
                        .tag_consts
                        .first()
                        .ok_or(C11ExportError::UnknownTypeDecl {
                            kind: "enum",
                            name: ename.clone(),
                        })?;
                if !einfo.has_payload {
                    return Ok(format!("{{ .tag = {first_tag} }}"));
                }
                let (first_idx, first_pty) = edecl
                    .variants
                    .iter()
                    .enumerate()
                    .find_map(|(i, (_, p))| p.as_ref().map(|t| (i, t)))
                    .expect("has_payload guarantees payload variant");
                let first_mem = einfo.union_members[first_idx]
                    .as_deref()
                    .expect("payload union member");
                Ok(format!(
                    "{{ .tag = {first_tag}, .data = {{ .{first_mem} = {} }} }}",
                    self.zero_init(first_pty)?
                ))
            }
        }
    }
}

fn format_i64_literal(n: &num_bigint::BigInt, context: &str) -> Result<String, C11ExportError> {
    let Some(v) = n.to_i64() else {
        return Err(C11ExportError::IntOutOfI64Range {
            value: n.to_string(),
            context: context.to_string(),
        });
    };
    if v == i64::MIN {
        Ok("(-9223372036854775807LL - 1LL)".to_string())
    } else {
        Ok(format!("{v}LL"))
    }
}

fn format_c_string_literal(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for b in s.bytes() {
        match b {
            b'"' => out.push_str("\\\""),
            b'\\' => out.push_str("\\\\"),
            b'\n' => out.push_str("\\n"),
            b'\r' => out.push_str("\\r"),
            b'\t' => out.push_str("\\t"),
            0x20..=0x7e => out.push(b as char),
            other => {
                let _ = write!(&mut out, "\\{other:03o}");
            }
        }
    }
    out.push('"');
    out
}
