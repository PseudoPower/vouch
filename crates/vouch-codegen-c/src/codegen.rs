//! Zero-heap ISO C11 production code generator (`Route B v0`, `vouch-c11-abi-v1`).
//!
//! Lowers a validated pure-value `VirModule` into a deterministic, self-contained
//! `static inline` ISO C11 header with:
//! - Full fail-closed pre-validation against the Route B v0 subset;
//! - 100% shared `vouch-c11-abi-v1` value layout and `_eq_` helpers with Route A;
//! - Destination-driven statement-level lowering (zero GNU `({ ... })` extensions);
//! - Portable checked `uint64_t` arithmetic with overridable `VOUCH_C11_TRAP()`;
//! - Strict `-std=c11 -Wall -Wextra -Werror -Wshadow -Wconversion -Wpedantic` hygiene.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};

use vouch_front::ast::ValType;
use vouch_vir::{
    VirBinOp, VirExpr, VirFn, VirIntRepr, VirModule, VirPassMode, VirPattern, VirStmt, VirType,
    VirUnaryOp,
};

use crate::C11ExportError;
use crate::layout::{
    C11_ABI_VERSION, C11LayoutRegistry, C11Prefix, LayoutNode, VirLayoutCatalog,
    disambiguate_member_names, sanitize_c_ident, sanitize_slug_part, validate_prefix,
};

/// Configuration options for Route B v0 ISO C11 production header generation.
#[derive(Debug, Clone, Copy)]
pub struct C11CodegenOptions<'a> {
    pub prefix: &'a str,
}

/// Output produced by Route B v0 ISO C11 production code generation.
#[derive(Debug, Clone)]
pub struct C11CodegenOutput {
    pub abi_version: &'static str,
    pub vir_version: String,
    pub vir_digest: String,
    pub prefix: String,
    /// Emitted C11 function symbol names in deterministic module order.
    pub functions: Vec<String>,
    pub header: String,
}

/// Fail-closed error returned by Route B v0 ISO C11 production codegen.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum C11CodegenError {
    InvalidPrefix {
        prefix: String,
        reason: String,
    },
    CyclicValueLayout {
        cycle: Vec<String>,
    },
    UnknownTypeDecl {
        kind: &'static str,
        name: String,
    },
    EmptyEnum {
        enum_name: String,
    },
    UnsupportedType {
        context: String,
        ty: String,
        reason: String,
    },
    UnsupportedPassMode {
        fn_name: String,
        param_name: String,
        mode: String,
    },
    UnsupportedWitnessWrapper {
        wrapper_name: String,
    },
    UnsupportedExpr {
        fn_name: String,
        kind: &'static str,
        detail: String,
    },
    UnsupportedStmt {
        fn_name: String,
        kind: &'static str,
        detail: String,
    },
    UnsupportedPattern {
        fn_name: String,
        kind: &'static str,
        detail: String,
    },
    UnknownCallee {
        caller: String,
        callee: String,
    },
    UnknownCheckedPred {
        context: String,
        pred_fn: String,
    },
    SymbolCollision {
        symbol: String,
        detail: String,
    },
    InternalInvariant {
        detail: String,
    },
}

impl fmt::Display for C11CodegenError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            C11CodegenError::InvalidPrefix { prefix, reason } => {
                write!(f, "invalid C11 prefix '{prefix}': {reason}")
            }
            C11CodegenError::CyclicValueLayout { cycle } => {
                write!(
                    f,
                    "unboxed by-value type cycle cannot be laid out in C11: {}",
                    cycle.join(" -> ")
                )
            }
            C11CodegenError::UnknownTypeDecl { kind, name } => {
                write!(f, "unknown {kind} declaration '{name}' in VIR module")
            }
            C11CodegenError::EmptyEnum { enum_name } => {
                write!(
                    f,
                    "enum '{enum_name}' has no variants and cannot be emitted in ISO C11"
                )
            }
            C11CodegenError::UnsupportedType {
                context,
                ty,
                reason,
            } => {
                write!(
                    f,
                    "unsupported Route B v0 type '{ty}' in {context}: {reason}"
                )
            }
            C11CodegenError::UnsupportedPassMode {
                fn_name,
                param_name,
                mode,
            } => {
                write!(
                    f,
                    "unsupported Route B v0 parameter passing mode '{mode}' on '{param_name}' in function '{fn_name}'"
                )
            }
            C11CodegenError::UnsupportedWitnessWrapper { wrapper_name } => {
                write!(
                    f,
                    "@verify witness wrapper '{wrapper_name}' is unsupported in Route B v0 (deferred to v2)"
                )
            }
            C11CodegenError::UnsupportedExpr {
                fn_name,
                kind,
                detail,
            } => {
                write!(
                    f,
                    "unsupported Route B v0 expression ({kind}) in function '{fn_name}': {detail}"
                )
            }
            C11CodegenError::UnsupportedStmt {
                fn_name,
                kind,
                detail,
            } => {
                write!(
                    f,
                    "unsupported Route B v0 statement ({kind}) in function '{fn_name}': {detail}"
                )
            }
            C11CodegenError::UnsupportedPattern {
                fn_name,
                kind,
                detail,
            } => {
                write!(
                    f,
                    "unsupported Route B v0 pattern ({kind}) in function '{fn_name}': {detail}"
                )
            }
            C11CodegenError::UnknownCallee { caller, callee } => {
                write!(f, "function '{caller}' calls unknown VIR callee '{callee}'")
            }
            C11CodegenError::UnknownCheckedPred { context, pred_fn } => {
                write!(
                    f,
                    "invalid or unknown Checked predicate '{pred_fn}' in {context}"
                )
            }
            C11CodegenError::SymbolCollision { symbol, detail } => {
                write!(f, "C11 symbol collision on '{symbol}': {detail}")
            }
            C11CodegenError::InternalInvariant { detail } => {
                write!(f, "C11 codegen internal invariant violated: {detail}")
            }
        }
    }
}

impl std::error::Error for C11CodegenError {}

/// Emit a deterministic, zero-heap, self-contained ISO C11 production header
/// (`Route B v0`) for a `VirModule`.
pub fn emit_c11_header(
    module: &VirModule,
    opts: &C11CodegenOptions<'_>,
) -> Result<C11CodegenOutput, C11CodegenError> {
    let prefix = validate_prefix(opts.prefix).map_err(|err| match err {
        C11ExportError::InvalidPrefix { prefix, reason } => {
            C11CodegenError::InvalidPrefix { prefix, reason }
        }
        other => C11CodegenError::InternalInvariant {
            detail: other.to_string(),
        },
    })?;

    if let Some(first_wrapper) = module.wrappers.first() {
        return Err(C11CodegenError::UnsupportedWitnessWrapper {
            wrapper_name: first_wrapper.name.clone(),
        });
    }

    // 1. Fail-closed validation & full expression-level type collection across the module.
    let validated = validate_and_collect_vir_types(module)?;

    // 2. Build shared `vouch-c11-abi-v1` layout registry (extra_reserved = &[] for Route A parity).
    let (layout, catalog) = C11LayoutRegistry::build_from_vir(
        module,
        prefix.clone(),
        &validated.all_types.iter().cloned().collect::<Vec<_>>(),
    )?;

    // 3. Reserve file-scope ordinary identifiers & assign deterministic function symbol names.
    let mut occupied = layout.occupied_ordinary_idents();
    let p_lo = &prefix.lower;
    let p_up = &prefix.upper;

    for arith_op in ["add", "sub", "mul", "div", "rem"] {
        let sym = format!("{p_lo}_u64_checked_{arith_op}");
        if !occupied.insert(sym.clone()) {
            return Err(C11CodegenError::SymbolCollision {
                symbol: sym,
                detail:
                    "built-in CheckedU64 arithmetic helper collides with an existing layout symbol"
                        .to_string(),
            });
        }
    }

    let mut checked_check_fns: BTreeMap<(VirType, String), CheckedHelperInfo> = BTreeMap::new();
    for (inner_ty, pred_fn) in &validated.used_checked {
        let checked_vir_ty = VirType::Checked {
            inner: Box::new(inner_ty.clone()),
            pred_fn: pred_fn.clone(),
        };
        let checked_val_ty = catalog.vir_type_to_val_type(&checked_vir_ty, "Checked helper")?;
        let opt_checked_vir_ty = VirType::Option(Box::new(checked_vir_ty.clone()));
        let opt_checked_val_ty =
            catalog.vir_type_to_val_type(&opt_checked_vir_ty, "Option<Checked> helper")?;
        let checked_info = &layout.types[&LayoutNode::Type(checked_val_ty.clone())];
        let check_fn_name = format!("{p_lo}_{}_check", checked_info.slug);
        if !occupied.insert(check_fn_name.clone()) {
            return Err(C11CodegenError::SymbolCollision {
                symbol: check_fn_name,
                detail: format!(
                    "Checked constructor helper for predicate '{pred_fn}' collides with an existing C11 symbol"
                ),
            });
        }
        checked_check_fns.insert(
            (inner_ty.clone(), pred_fn.clone()),
            CheckedHelperInfo {
                fn_name: check_fn_name,
                guard_macro: format!(
                    "{p_up}_{}_CHECK_DEFINED",
                    checked_info.slug.to_ascii_uppercase()
                ),
                opt_checked_c_ty: layout.c_type(&opt_checked_val_ty).to_string(),
                inner_ty: inner_ty.clone(),
                pred_fn: pred_fn.clone(),
            },
        );
    }

    let mut fn_c_names: BTreeMap<String, String> = BTreeMap::new();
    // Pass 1: public functions keep exact `<prefix>_<slug>` or fail closed on collision.
    for f in &module.functions {
        if !f.is_pub {
            continue;
        }
        let sym = format!("{p_lo}_{}", sanitize_slug_part(&f.name));
        if !occupied.insert(sym.clone()) {
            return Err(C11CodegenError::SymbolCollision {
                symbol: sym,
                detail: format!(
                    "public function '{}' collides with an existing C11 type, helper, or function symbol",
                    f.name
                ),
            });
        }
        fn_c_names.insert(f.name.clone(), sym);
    }
    // Pass 2: private functions (including `spec` synthetic `__body` helpers) deterministically
    // disambiguate with `_priv_<n>` if needed.
    for f in &module.functions {
        if f.is_pub {
            continue;
        }
        let base = format!("{p_lo}_{}", sanitize_slug_part(&f.name));
        let sym = if occupied.insert(base.clone()) {
            base
        } else {
            let mut n = 1usize;
            loop {
                let cand = format!("{base}_priv_{n}");
                if occupied.insert(cand.clone()) {
                    break cand;
                }
                n += 1;
            }
        };
        fn_c_names.insert(f.name.clone(), sym);
    }

    let fn_sigs: BTreeMap<&str, &VirFn> = module
        .functions
        .iter()
        .map(|f| (f.name.as_str(), f))
        .collect();
    let vir_digest = module.digest();

    let ctx = ModuleEmitCtx {
        module,
        prefix: &prefix,
        layout: &layout,
        catalog: &catalog,
        fn_sigs: &fn_sigs,
        fn_c_names: &fn_c_names,
        checked_check_fns: &checked_check_fns,
    };

    // 4. Emit deterministic header sections (1..=7 per design §4.6).
    let mut out = String::new();
    let guard = format!("{p_up}_VOUCH_C11_CODEGEN_H");
    let _ = writeln!(
        out,
        "/* Auto-generated by Vouch Route B v0 ({C11_ABI_VERSION}, {}). Do not edit. */",
        module.vir_version
    );
    if !checked_check_fns.is_empty() {
        let _ = writeln!(
            out,
            "/* Security boundary: C11 Checked<T, P> structs expose a readable `.value` field;"
        );
        let _ = writeln!(
            out,
            " * external C callers must construct Checked values via `{p_lo}_checked_*_check(...)`"
        );
        let _ = writeln!(
            out,
            " * rather than raw struct literals to preserve predicate invariants. */"
        );
    }
    let _ = writeln!(out, "#ifndef {guard}");
    let _ = writeln!(out, "#define {guard}\n");

    // Section 1: Standard C11 headers & overridable macros.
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

    let _ = writeln!(out, "#ifndef VOUCH_C11_NOINLINE");
    let _ = writeln!(out, "#if defined(__GNUC__) || defined(__clang__)");
    let _ = writeln!(out, "#define VOUCH_C11_NOINLINE __attribute__((noinline))");
    let _ = writeln!(out, "#else");
    let _ = writeln!(out, "#define VOUCH_C11_NOINLINE");
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "#endif\n");

    let _ = writeln!(out, "#ifndef VOUCH_C11_TRAP");
    let _ = writeln!(out, "#include <stdlib.h>");
    let _ = writeln!(out, "#define VOUCH_C11_TRAP() abort()");
    let _ = writeln!(out, "#endif\n");

    // Section 2: ABI & VIR digest metadata macros (idempotent #ifndef-guarded).
    let _ = writeln!(out, "#ifndef {p_up}_ABI_VERSION");
    let _ = writeln!(
        out,
        "#define {p_up}_ABI_VERSION {}",
        format_c_string_literal(C11_ABI_VERSION)
    );
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "#ifndef {p_up}_VIR_VERSION");
    let _ = writeln!(
        out,
        "#define {p_up}_VIR_VERSION {}",
        format_c_string_literal(&module.vir_version)
    );
    let _ = writeln!(out, "#endif");
    let _ = writeln!(out, "#ifndef {p_up}_VIR_DIGEST");
    let _ = writeln!(
        out,
        "#define {p_up}_VIR_DIGEST {}",
        format_c_string_literal(&vir_digest)
    );
    let _ = writeln!(out, "#endif\n");

    // Section 3: Shared `vouch-c11-abi-v1` type declarations & deep `_eq_` helpers.
    layout.emit_declarations_with_catalog(&catalog, &mut out);

    // Section 4: Portable CheckedU64 arithmetic helpers.
    emit_u64_checked_arith_helpers(&prefix, &mut out);

    // Section 5: Forward prototypes for all module functions.
    if !module.functions.is_empty() {
        for f in &module.functions {
            let qual = ctx.fn_storage_qualifiers(f);
            let sig = ctx.format_fn_signature(f)?;
            let _ = writeln!(out, "{qual} {sig};");
        }
        out.push('\n');
    }

    // Section 6: `Checked<T, P>` constructor helpers (`<prefix>_checked_*_check`).
    for helper in checked_check_fns.values() {
        ctx.emit_checked_check_helper(helper, &mut out)?;
    }

    // Section 7: `static inline` function definitions in deterministic module order.
    let mut emitted_functions = Vec::with_capacity(module.functions.len());
    for f in &module.functions {
        ctx.emit_fn_definition(f, &mut out)?;
        emitted_functions.push(fn_c_names[&f.name].clone());
    }

    let _ = writeln!(out, "#endif /* {guard} */");

    Ok(C11CodegenOutput {
        abi_version: C11_ABI_VERSION,
        vir_version: module.vir_version.clone(),
        vir_digest,
        prefix: prefix.lower,
        functions: emitted_functions,
        header: out,
    })
}

// ---------------------------------------------------------------------------
// Pre-validation & full expression-level type collection
// ---------------------------------------------------------------------------

struct ValidatedVirInfo {
    all_types: BTreeSet<VirType>,
    used_checked: BTreeSet<(VirType, String)>,
}

#[derive(Debug, Clone)]
struct CheckedHelperInfo {
    fn_name: String,
    guard_macro: String,
    opt_checked_c_ty: String,
    inner_ty: VirType,
    pred_fn: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
enum ExprTy {
    Known(VirType),
    Never,
}

fn normalize_vir_type(ty: &VirType) -> VirType {
    match ty {
        VirType::Unit => VirType::Unit,
        VirType::Bool => VirType::Bool,
        VirType::Int(r) => VirType::Int(*r),
        VirType::Tuple(elems) => {
            if elems.is_empty() {
                VirType::Unit
            } else {
                VirType::Tuple(elems.iter().map(normalize_vir_type).collect())
            }
        }
        VirType::Option(inner) => VirType::Option(Box::new(normalize_vir_type(inner))),
        VirType::List(inner) => VirType::List(Box::new(normalize_vir_type(inner))),
        VirType::Map(k, v) => VirType::Map(
            Box::new(normalize_vir_type(k)),
            Box::new(normalize_vir_type(v)),
        ),
        VirType::Struct(n) => VirType::Struct(n.clone()),
        VirType::Enum(n) => VirType::Enum(n.clone()),
        VirType::Checked { inner, pred_fn } => VirType::Checked {
            inner: Box::new(normalize_vir_type(inner)),
            pred_fn: pred_fn.clone(),
        },
    }
}

struct PreValidator<'a> {
    struct_map: BTreeMap<&'a str, &'a [(String, VirType)]>,
    enum_map: BTreeMap<&'a str, &'a [(String, Option<VirType>)]>,
    fn_map: BTreeMap<&'a str, &'a VirFn>,
    all_types: BTreeSet<VirType>,
    used_checked: BTreeSet<(VirType, String)>,
}

fn validate_and_collect_vir_types(module: &VirModule) -> Result<ValidatedVirInfo, C11CodegenError> {
    let mut struct_map = BTreeMap::new();
    for s in &module.structs {
        if struct_map
            .insert(s.name.as_str(), s.fields.as_slice())
            .is_some()
        {
            return Err(C11CodegenError::SymbolCollision {
                symbol: s.name.clone(),
                detail: format!("duplicate struct declaration '{}'", s.name),
            });
        }
    }

    let mut enum_map = BTreeMap::new();
    for e in &module.enums {
        if e.variants.is_empty() {
            return Err(C11CodegenError::EmptyEnum {
                enum_name: e.name.clone(),
            });
        }
        if enum_map
            .insert(e.name.as_str(), e.variants.as_slice())
            .is_some()
        {
            return Err(C11CodegenError::SymbolCollision {
                symbol: e.name.clone(),
                detail: format!("duplicate enum declaration '{}'", e.name),
            });
        }
    }

    let mut fn_map = BTreeMap::new();
    for f in &module.functions {
        if fn_map.insert(f.name.as_str(), f).is_some() {
            return Err(C11CodegenError::SymbolCollision {
                symbol: f.name.clone(),
                detail: format!("duplicate function declaration '{}'", f.name),
            });
        }
    }

    let mut v = PreValidator {
        struct_map,
        enum_map,
        fn_map,
        all_types: BTreeSet::new(),
        used_checked: BTreeSet::new(),
    };

    // Validate all struct declarations and register them as layout roots.
    for s in &module.structs {
        v.all_types.insert(VirType::Struct(s.name.clone()));
        for (fname, fty) in &s.fields {
            v.validate_type(fty, &format!("struct '{}' field '{fname}'", s.name))?;
        }
    }

    // Validate all enum declarations and register them as layout roots.
    for e in &module.enums {
        v.all_types.insert(VirType::Enum(e.name.clone()));
        for (vname, payload) in &e.variants {
            if let Some(pty) = payload {
                v.validate_type(pty, &format!("enum '{}' variant '{vname}'", e.name))?;
            }
        }
    }

    // Validate all function signatures before checking bodies.
    for f in &module.functions {
        for p in &f.params {
            if !matches!(p.mode, VirPassMode::ByVal | VirPassMode::ByRef) {
                return Err(C11CodegenError::UnsupportedPassMode {
                    fn_name: f.name.clone(),
                    param_name: p.name.clone(),
                    mode: format!("{:?}", p.mode),
                });
            }
            v.validate_type(
                &p.ty,
                &format!("function '{}' parameter '{}'", f.name, p.name),
            )?;
        }
        v.validate_type(&f.ret_ty, &format!("function '{}' return type", f.name))?;
    }

    // Validate all function bodies and collect all intermediate expression types.
    for f in &module.functions {
        let mut scopes: Vec<BTreeMap<String, (VirType, bool)>> = vec![BTreeMap::new()];
        for p in &f.params {
            scopes[0].insert(p.name.clone(), (normalize_vir_type(&p.ty), false));
        }
        let _ = v.validate_expr(&f.name, &f.body, &mut scopes)?;
    }

    Ok(ValidatedVirInfo {
        all_types: v.all_types,
        used_checked: v.used_checked,
    })
}

impl PreValidator<'_> {
    fn record_type(&mut self, ty: &VirType) {
        let norm = normalize_vir_type(ty);
        self.all_types.insert(norm);
    }

    fn validate_checked_pred(
        &self,
        inner_ty: &VirType,
        pred_fn: &str,
        context: &str,
    ) -> Result<(), C11CodegenError> {
        let Some(pfn) = self.fn_map.get(pred_fn).copied() else {
            return Err(C11CodegenError::UnknownCheckedPred {
                context: context.to_string(),
                pred_fn: pred_fn.to_string(),
            });
        };
        if pfn.params.len() != 1
            || !matches!(pfn.params[0].mode, VirPassMode::ByVal | VirPassMode::ByRef)
            || normalize_vir_type(&pfn.params[0].ty) != normalize_vir_type(inner_ty)
            || pfn.ret_ty != VirType::Bool
        {
            return Err(C11CodegenError::UnknownCheckedPred {
                context: format!(
                    "{context} (predicate '{pred_fn}' must be a 1-parameter bool function matching inner type)"
                ),
                pred_fn: pred_fn.to_string(),
            });
        }
        Ok(())
    }

    fn validate_type(&mut self, ty: &VirType, context: &str) -> Result<(), C11CodegenError> {
        match ty {
            VirType::Unit | VirType::Bool | VirType::Int(VirIntRepr::CheckedU64) => {
                self.record_type(ty);
                Ok(())
            }
            VirType::Int(VirIntRepr::BigInt) => Err(C11CodegenError::UnsupportedType {
                context: context.to_string(),
                ty: "Int (BigInt)".to_string(),
                reason: "arbitrary-precision BigInt is unsupported in Route B v0".to_string(),
            }),
            VirType::Int(VirIntRepr::CheckedI64) => Err(C11CodegenError::UnsupportedType {
                context: context.to_string(),
                ty: "i64 (CheckedI64)".to_string(),
                reason: "CheckedI64 is unsupported in Route B v0 (deferred to v1)".to_string(),
            }),
            VirType::Int(VirIntRepr::CheckedI128) => Err(C11CodegenError::UnsupportedType {
                context: context.to_string(),
                ty: "i128 (CheckedI128)".to_string(),
                reason: "CheckedI128 has no portable ISO C11 representation".to_string(),
            }),
            VirType::List(_) => Err(C11CodegenError::UnsupportedType {
                context: context.to_string(),
                ty: "List<T>".to_string(),
                reason: "List<T> is unsupported in Route B v0 (deferred to v1)".to_string(),
            }),
            VirType::Map(_, _) => Err(C11CodegenError::UnsupportedType {
                context: context.to_string(),
                ty: "Map<K, V>".to_string(),
                reason: "Map<K, V> is unsupported in Route B v0 (deferred to v2)".to_string(),
            }),
            VirType::Tuple(elems) => {
                for elem in elems {
                    self.validate_type(elem, context)?;
                }
                self.record_type(ty);
                Ok(())
            }
            VirType::Option(inner) => {
                self.validate_type(inner, context)?;
                self.record_type(ty);
                Ok(())
            }
            VirType::Struct(name) => {
                if !self.struct_map.contains_key(name.as_str()) {
                    return Err(C11CodegenError::UnknownTypeDecl {
                        kind: "struct",
                        name: name.clone(),
                    });
                }
                self.record_type(ty);
                Ok(())
            }
            VirType::Enum(name) => {
                if !self.enum_map.contains_key(name.as_str()) {
                    return Err(C11CodegenError::UnknownTypeDecl {
                        kind: "enum",
                        name: name.clone(),
                    });
                }
                self.record_type(ty);
                Ok(())
            }
            VirType::Checked { inner, pred_fn } => {
                self.validate_type(inner, context)?;
                self.validate_checked_pred(inner, pred_fn, context)?;
                let norm_inner = normalize_vir_type(inner);
                let checked_ty = VirType::Checked {
                    inner: Box::new(norm_inner.clone()),
                    pred_fn: pred_fn.clone(),
                };
                self.used_checked.insert((norm_inner, pred_fn.clone()));
                self.all_types.insert(checked_ty.clone());
                self.all_types.insert(VirType::Option(Box::new(checked_ty)));
                Ok(())
            }
        }
    }

    fn lookup_var(
        scopes: &[BTreeMap<String, (VirType, bool)>],
        name: &str,
    ) -> Option<(VirType, bool)> {
        for frame in scopes.iter().rev() {
            if let Some(entry) = frame.get(name) {
                return Some(entry.clone());
            }
        }
        None
    }

    fn validate_pattern(
        &self,
        fn_name: &str,
        pat: &VirPattern,
        scrut_ty: Option<&VirType>,
        arm_scope: &mut BTreeMap<String, (VirType, bool)>,
    ) -> Result<(), C11CodegenError> {
        match pat {
            VirPattern::Wildcard | VirPattern::BoolLit(_) | VirPattern::U64Lit(_) => Ok(()),
            VirPattern::Bind(name) => {
                if name != "_"
                    && let Some(ty) = scrut_ty
                {
                    arm_scope.insert(name.clone(), (normalize_vir_type(ty), false));
                }
                Ok(())
            }
            VirPattern::IntLit(_) => Err(C11CodegenError::UnsupportedPattern {
                fn_name: fn_name.to_string(),
                kind: "IntLit",
                detail: "BigInt literal patterns are unsupported in Route B v0".to_string(),
            }),
            VirPattern::I64Lit(_) => Err(C11CodegenError::UnsupportedPattern {
                fn_name: fn_name.to_string(),
                kind: "I64Lit",
                detail: "i64 literal patterns are unsupported in Route B v0 (deferred to v1)"
                    .to_string(),
            }),
            VirPattern::I128Lit(_) => Err(C11CodegenError::UnsupportedPattern {
                fn_name: fn_name.to_string(),
                kind: "I128Lit",
                detail: "i128 literal patterns are unsupported in Route B v0".to_string(),
            }),
            VirPattern::Tuple(pats) => {
                let elem_tys: Option<&[VirType]> = match scrut_ty {
                    Some(VirType::Tuple(ts)) => Some(ts.as_slice()),
                    Some(VirType::Unit) if pats.is_empty() => Some(&[]),
                    None => None,
                    Some(other) => {
                        return Err(C11CodegenError::InternalInvariant {
                            detail: format!(
                                "tuple pattern in '{fn_name}' matched against non-tuple type {other:?}"
                            ),
                        });
                    }
                };
                if let Some(ts) = elem_tys
                    && ts.len() != pats.len()
                {
                    return Err(C11CodegenError::InternalInvariant {
                        detail: format!(
                            "tuple pattern arity mismatch in '{fn_name}': {} vs {}",
                            pats.len(),
                            ts.len()
                        ),
                    });
                }
                for (idx, p) in pats.iter().enumerate() {
                    let sub_ty = elem_tys.and_then(|ts| ts.get(idx));
                    self.validate_pattern(fn_name, p, sub_ty, arm_scope)?;
                }
                Ok(())
            }
            VirPattern::OptionNone => match scrut_ty {
                Some(VirType::Option(_)) | None => Ok(()),
                Some(other) => Err(C11CodegenError::InternalInvariant {
                    detail: format!(
                        "OptionNone pattern in '{fn_name}' matched against non-Option type {other:?}"
                    ),
                }),
            },
            VirPattern::OptionSome(inner_pat) => {
                let inner_ty = match scrut_ty {
                    Some(VirType::Option(t)) => Some(t.as_ref()),
                    None => None,
                    Some(other) => {
                        return Err(C11CodegenError::InternalInvariant {
                            detail: format!(
                                "OptionSome pattern in '{fn_name}' matched against non-Option type {other:?}"
                            ),
                        });
                    }
                };
                self.validate_pattern(fn_name, inner_pat, inner_ty, arm_scope)
            }
            VirPattern::EnumVariant {
                enum_name,
                variant_name,
                payload,
            } => {
                let variants = self.enum_map.get(enum_name.as_str()).ok_or_else(|| {
                    C11CodegenError::UnknownTypeDecl {
                        kind: "enum",
                        name: enum_name.clone(),
                    }
                })?;
                let (_, declared_payload) = variants
                    .iter()
                    .find(|(vn, _)| vn == variant_name)
                    .ok_or_else(|| C11CodegenError::InternalInvariant {
                        detail: format!(
                            "unknown variant '{enum_name}::{variant_name}' in pattern of '{fn_name}'"
                        ),
                    })?;
                match (declared_payload, payload) {
                    (Some(pty), Some(ppat)) => {
                        self.validate_pattern(fn_name, ppat, Some(pty), arm_scope)
                    }
                    (None, None) => Ok(()),
                    _ => Err(C11CodegenError::InternalInvariant {
                        detail: format!(
                            "enum variant '{enum_name}::{variant_name}' payload mismatch in pattern of '{fn_name}'"
                        ),
                    }),
                }
            }
        }
    }

    fn validate_stmt(
        &mut self,
        fn_name: &str,
        stmt: &VirStmt,
        scopes: &mut Vec<BTreeMap<String, (VirType, bool)>>,
    ) -> Result<bool, C11CodegenError> {
        match stmt {
            VirStmt::Let {
                name,
                mutable,
                ty,
                value,
            } => {
                self.validate_type(ty, &format!("local '{name}' in '{fn_name}'"))?;
                let val_ty = self.validate_expr(fn_name, value, scopes)?;
                if name != "_" {
                    scopes
                        .last_mut()
                        .expect("scope frame")
                        .insert(name.clone(), (normalize_vir_type(ty), *mutable));
                }
                Ok(matches!(val_ty, ExprTy::Never))
            }
            VirStmt::Assign { target, value } => {
                let val_ty = self.validate_expr(fn_name, value, scopes)?;
                match Self::lookup_var(scopes, target) {
                    Some((_, true)) => Ok(matches!(val_ty, ExprTy::Never)),
                    Some((_, false)) => Err(C11CodegenError::UnsupportedStmt {
                        fn_name: fn_name.to_string(),
                        kind: "Assign",
                        detail: format!("cannot assign to immutable variable '{target}'"),
                    }),
                    None => Err(C11CodegenError::InternalInvariant {
                        detail: format!("assignment to unknown variable '{target}' in '{fn_name}'"),
                    }),
                }
            }
            VirStmt::Expr(expr) => {
                let ety = self.validate_expr(fn_name, expr, scopes)?;
                Ok(matches!(ety, ExprTy::Never))
            }
            VirStmt::MapSet { .. } => Err(C11CodegenError::UnsupportedStmt {
                fn_name: fn_name.to_string(),
                kind: "MapSet",
                detail: "MapSet is unsupported in Route B v0 (deferred to v2)".to_string(),
            }),
            VirStmt::MapRemove { .. } => Err(C11CodegenError::UnsupportedStmt {
                fn_name: fn_name.to_string(),
                kind: "MapRemove",
                detail: "MapRemove is unsupported in Route B v0 (deferred to v2)".to_string(),
            }),
            VirStmt::ListPush { .. } => Err(C11CodegenError::UnsupportedStmt {
                fn_name: fn_name.to_string(),
                kind: "ListPush",
                detail: "ListPush is unsupported in Route B v0 (deferred to v2)".to_string(),
            }),
            VirStmt::ForList { .. } => Err(C11CodegenError::UnsupportedStmt {
                fn_name: fn_name.to_string(),
                kind: "ForList",
                detail: "ForList loop is unsupported in Route B v0 (deferred to v1)".to_string(),
            }),
            VirStmt::ForMap { .. } => Err(C11CodegenError::UnsupportedStmt {
                fn_name: fn_name.to_string(),
                kind: "ForMap",
                detail: "ForMap loop is unsupported in Route B v0 (deferred to v2)".to_string(),
            }),
            VirStmt::Break => Err(C11CodegenError::UnsupportedStmt {
                fn_name: fn_name.to_string(),
                kind: "Break",
                detail: "Break is unsupported in Route B v0 (deferred to v1)".to_string(),
            }),
            VirStmt::Continue => Err(C11CodegenError::UnsupportedStmt {
                fn_name: fn_name.to_string(),
                kind: "Continue",
                detail: "Continue is unsupported in Route B v0 (deferred to v1)".to_string(),
            }),
        }
    }

    fn validate_expr(
        &mut self,
        fn_name: &str,
        expr: &VirExpr,
        scopes: &mut Vec<BTreeMap<String, (VirType, bool)>>,
    ) -> Result<ExprTy, C11CodegenError> {
        match expr {
            VirExpr::Unit => {
                self.record_type(&VirType::Unit);
                Ok(ExprTy::Known(VirType::Unit))
            }
            VirExpr::BoolLit(_) => {
                self.record_type(&VirType::Bool);
                Ok(ExprTy::Known(VirType::Bool))
            }
            VirExpr::U64Lit(_) => {
                self.record_type(&VirType::u64());
                Ok(ExprTy::Known(VirType::u64()))
            }
            VirExpr::IntLit(_) => Err(C11CodegenError::UnsupportedExpr {
                fn_name: fn_name.to_string(),
                kind: "IntLit",
                detail: "BigInt literal is unsupported in Route B v0".to_string(),
            }),
            VirExpr::I64Lit(_) => Err(C11CodegenError::UnsupportedExpr {
                fn_name: fn_name.to_string(),
                kind: "I64Lit",
                detail: "i64 literal is unsupported in Route B v0 (deferred to v1)".to_string(),
            }),
            VirExpr::I128Lit(_) => Err(C11CodegenError::UnsupportedExpr {
                fn_name: fn_name.to_string(),
                kind: "I128Lit",
                detail: "i128 literal is unsupported in Route B v0".to_string(),
            }),
            VirExpr::OldBase(_) => Err(C11CodegenError::UnsupportedExpr {
                fn_name: fn_name.to_string(),
                kind: "OldBase",
                detail:
                    "OldBase is only valid in @verify wrappers and is unsupported in Route B v0"
                        .to_string(),
            }),
            VirExpr::ListLit { .. } => Err(C11CodegenError::UnsupportedExpr {
                fn_name: fn_name.to_string(),
                kind: "ListLit",
                detail: "ListLit is unsupported in Route B v0 (deferred to v1)".to_string(),
            }),
            VirExpr::MapLit { .. } => Err(C11CodegenError::UnsupportedExpr {
                fn_name: fn_name.to_string(),
                kind: "MapLit",
                detail: "MapLit is unsupported in Route B v0 (deferred to v2)".to_string(),
            }),
            VirExpr::ContainerOp(_) => Err(C11CodegenError::UnsupportedExpr {
                fn_name: fn_name.to_string(),
                kind: "ContainerOp",
                detail: "ContainerOp is unsupported in Route B v0".to_string(),
            }),
            VirExpr::Var(name) => match Self::lookup_var(scopes, name) {
                Some((ty, _)) => Ok(ExprTy::Known(ty)),
                None => Err(C11CodegenError::InternalInvariant {
                    detail: format!("unbound variable '{name}' in function '{fn_name}'"),
                }),
            },
            VirExpr::Unary {
                op,
                operand_ty,
                expr,
            } => {
                self.validate_type(operand_ty, &format!("unary expr in '{fn_name}'"))?;
                match op {
                    VirUnaryOp::Neg => {
                        return Err(C11CodegenError::UnsupportedExpr {
                            fn_name: fn_name.to_string(),
                            kind: "Unary::Neg",
                            detail: "unary negation is unsupported in Route B v0 (no signed integer types)"
                                .to_string(),
                        });
                    }
                    VirUnaryOp::Not if *operand_ty != VirType::Bool => {
                        return Err(C11CodegenError::UnsupportedExpr {
                            fn_name: fn_name.to_string(),
                            kind: "Unary::Not",
                            detail: format!(
                                "Unary::Not requires bool operand, found {operand_ty:?}"
                            ),
                        });
                    }
                    VirUnaryOp::Not => {}
                }
                let inner_ty = self.validate_expr(fn_name, expr, scopes)?;
                if matches!(inner_ty, ExprTy::Never) {
                    Ok(ExprTy::Never)
                } else {
                    self.record_type(&VirType::Bool);
                    Ok(ExprTy::Known(VirType::Bool))
                }
            }
            VirExpr::Binary {
                op,
                operand_ty,
                lhs,
                rhs,
            } => {
                self.validate_type(operand_ty, &format!("binary expr in '{fn_name}'"))?;
                match op {
                    VirBinOp::Add
                    | VirBinOp::Sub
                    | VirBinOp::Mul
                    | VirBinOp::Div
                    | VirBinOp::Mod
                    | VirBinOp::Lt
                    | VirBinOp::Le
                    | VirBinOp::Gt
                    | VirBinOp::Ge
                        if *operand_ty != VirType::u64() =>
                    {
                        return Err(C11CodegenError::UnsupportedExpr {
                            fn_name: fn_name.to_string(),
                            kind: "Binary",
                            detail: format!(
                                "operator {op:?} only supports CheckedU64 in Route B v0, found {operand_ty:?}"
                            ),
                        });
                    }
                    VirBinOp::And | VirBinOp::Or if *operand_ty != VirType::Bool => {
                        return Err(C11CodegenError::UnsupportedExpr {
                            fn_name: fn_name.to_string(),
                            kind: "Binary",
                            detail: format!(
                                "logical operator {op:?} requires bool operands, found {operand_ty:?}"
                            ),
                        });
                    }
                    _ => {}
                }
                let lhs_ty = self.validate_expr(fn_name, lhs, scopes)?;
                let rhs_ty = self.validate_expr(fn_name, rhs, scopes)?;
                match op {
                    VirBinOp::And | VirBinOp::Or => {
                        if matches!(lhs_ty, ExprTy::Never) {
                            Ok(ExprTy::Never)
                        } else {
                            self.record_type(&VirType::Bool);
                            Ok(ExprTy::Known(VirType::Bool))
                        }
                    }
                    VirBinOp::Add
                    | VirBinOp::Sub
                    | VirBinOp::Mul
                    | VirBinOp::Div
                    | VirBinOp::Mod => {
                        if matches!(lhs_ty, ExprTy::Never) || matches!(rhs_ty, ExprTy::Never) {
                            Ok(ExprTy::Never)
                        } else {
                            self.record_type(&VirType::u64());
                            Ok(ExprTy::Known(VirType::u64()))
                        }
                    }
                    VirBinOp::Eq
                    | VirBinOp::Ne
                    | VirBinOp::Lt
                    | VirBinOp::Le
                    | VirBinOp::Gt
                    | VirBinOp::Ge => {
                        if matches!(lhs_ty, ExprTy::Never) || matches!(rhs_ty, ExprTy::Never) {
                            Ok(ExprTy::Never)
                        } else {
                            self.record_type(&VirType::Bool);
                            Ok(ExprTy::Known(VirType::Bool))
                        }
                    }
                }
            }
            VirExpr::TupleLit(items) => {
                if items.is_empty() {
                    self.record_type(&VirType::Unit);
                    return Ok(ExprTy::Known(VirType::Unit));
                }
                let mut elem_tys = Vec::with_capacity(items.len());
                let mut diverged = false;
                for item in items {
                    match self.validate_expr(fn_name, item, scopes)? {
                        ExprTy::Known(t) => elem_tys.push(t),
                        ExprTy::Never => diverged = true,
                    }
                }
                if diverged {
                    Ok(ExprTy::Never)
                } else {
                    let ty = VirType::Tuple(elem_tys);
                    self.record_type(&ty);
                    Ok(ExprTy::Known(ty))
                }
            }
            VirExpr::TupleProj { tuple, index } => {
                match self.validate_expr(fn_name, tuple, scopes)? {
                    ExprTy::Never => Ok(ExprTy::Never),
                    ExprTy::Known(VirType::Tuple(elems)) => match elems.get(*index) {
                        Some(t) => Ok(ExprTy::Known(t.clone())),
                        None => Err(C11CodegenError::InternalInvariant {
                            detail: format!(
                                "tuple projection .{index} out of bounds in '{fn_name}'"
                            ),
                        }),
                    },
                    ExprTy::Known(other) => Err(C11CodegenError::InternalInvariant {
                        detail: format!(
                            "tuple projection .{index} on non-tuple type {other:?} in '{fn_name}'"
                        ),
                    }),
                }
            }
            VirExpr::OptionSome(inner) => match self.validate_expr(fn_name, inner, scopes)? {
                ExprTy::Never => Ok(ExprTy::Never),
                ExprTy::Known(t) => {
                    let ty = VirType::Option(Box::new(t));
                    self.record_type(&ty);
                    Ok(ExprTy::Known(ty))
                }
            },
            VirExpr::OptionNone { elem_ty } => {
                self.validate_type(elem_ty, &format!("OptionNone in '{fn_name}'"))?;
                let ty = VirType::Option(Box::new(normalize_vir_type(elem_ty)));
                self.record_type(&ty);
                Ok(ExprTy::Known(ty))
            }
            VirExpr::StructLit {
                struct_name,
                fields,
            } => {
                let declared_fields =
                    self.struct_map.get(struct_name.as_str()).ok_or_else(|| {
                        C11CodegenError::UnknownTypeDecl {
                            kind: "struct",
                            name: struct_name.clone(),
                        }
                    })?;
                let declared_names: BTreeSet<&str> =
                    declared_fields.iter().map(|(n, _)| n.as_str()).collect();
                let mut seen = BTreeSet::new();
                let mut diverged = false;
                for (fname, fexpr) in fields {
                    if !declared_names.contains(fname.as_str()) {
                        return Err(C11CodegenError::InternalInvariant {
                            detail: format!(
                                "unknown field '{fname}' on struct '{struct_name}' in '{fn_name}'"
                            ),
                        });
                    }
                    seen.insert(fname.as_str());
                    if matches!(self.validate_expr(fn_name, fexpr, scopes)?, ExprTy::Never) {
                        diverged = true;
                    }
                }
                if seen.len() != declared_names.len() {
                    return Err(C11CodegenError::InternalInvariant {
                        detail: format!(
                            "incomplete struct literal for '{struct_name}' in '{fn_name}'"
                        ),
                    });
                }
                let ty = VirType::Struct(struct_name.clone());
                self.record_type(&ty);
                if diverged {
                    Ok(ExprTy::Never)
                } else {
                    Ok(ExprTy::Known(ty))
                }
            }
            VirExpr::FieldAccess { base, field } => {
                match self.validate_expr(fn_name, base, scopes)? {
                    ExprTy::Never => Ok(ExprTy::Never),
                    ExprTy::Known(VirType::Struct(sname)) => {
                        let declared_fields =
                            self.struct_map.get(sname.as_str()).ok_or_else(|| {
                                C11CodegenError::UnknownTypeDecl {
                                    kind: "struct",
                                    name: sname.clone(),
                                }
                            })?;
                        let (_, fty) = declared_fields
                            .iter()
                            .find(|(n, _)| n == field)
                            .ok_or_else(|| C11CodegenError::InternalInvariant {
                                detail: format!(
                                    "unknown field '{field}' on struct '{sname}' in '{fn_name}'"
                                ),
                            })?;
                        Ok(ExprTy::Known(normalize_vir_type(fty)))
                    }
                    ExprTy::Known(other) => Err(C11CodegenError::InternalInvariant {
                        detail: format!(
                            "field access '.{field}' on non-struct type {other:?} in '{fn_name}'"
                        ),
                    }),
                }
            }
            VirExpr::EnumVariant {
                enum_name,
                variant_name,
                payload,
            } => {
                let variants = self.enum_map.get(enum_name.as_str()).ok_or_else(|| {
                    C11CodegenError::UnknownTypeDecl {
                        kind: "enum",
                        name: enum_name.clone(),
                    }
                })?;
                let (_, declared_payload) = variants
                    .iter()
                    .find(|(vn, _)| vn == variant_name)
                    .ok_or_else(|| C11CodegenError::InternalInvariant {
                        detail: format!(
                            "unknown variant '{enum_name}::{variant_name}' in '{fn_name}'"
                        ),
                    })?;
                let diverged = match (declared_payload, payload) {
                    (Some(_), Some(pexpr)) => {
                        matches!(self.validate_expr(fn_name, pexpr, scopes)?, ExprTy::Never)
                    }
                    (None, None) => false,
                    _ => {
                        return Err(C11CodegenError::InternalInvariant {
                            detail: format!(
                                "enum variant '{enum_name}::{variant_name}' payload mismatch in '{fn_name}'"
                            ),
                        });
                    }
                };
                let ty = VirType::Enum(enum_name.clone());
                self.record_type(&ty);
                if diverged {
                    Ok(ExprTy::Never)
                } else {
                    Ok(ExprTy::Known(ty))
                }
            }
            VirExpr::Call { callee, args } => {
                let callee_fn = self.fn_map.get(callee.as_str()).copied().ok_or_else(|| {
                    C11CodegenError::UnknownCallee {
                        caller: fn_name.to_string(),
                        callee: callee.clone(),
                    }
                })?;
                if args.len() != callee_fn.params.len() {
                    return Err(C11CodegenError::InternalInvariant {
                        detail: format!(
                            "call to '{callee}' in '{fn_name}' passed {} arg(s), expected {}",
                            args.len(),
                            callee_fn.params.len()
                        ),
                    });
                }
                let mut diverged = false;
                for (arg, param) in args.iter().zip(&callee_fn.params) {
                    if arg.is_inout
                        || !matches!(arg.pass_mode, VirPassMode::ByVal | VirPassMode::ByRef)
                    {
                        return Err(C11CodegenError::UnsupportedPassMode {
                            fn_name: fn_name.to_string(),
                            param_name: param.name.clone(),
                            mode: format!("{:?}", arg.pass_mode),
                        });
                    }
                    if matches!(
                        self.validate_expr(fn_name, &arg.expr, scopes)?,
                        ExprTy::Never
                    ) {
                        diverged = true;
                    }
                }
                let ret_ty = normalize_vir_type(&callee_fn.ret_ty);
                self.record_type(&ret_ty);
                if diverged {
                    Ok(ExprTy::Never)
                } else {
                    Ok(ExprTy::Known(ret_ty))
                }
            }
            VirExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                let cond_ty = self.validate_expr(fn_name, cond, scopes)?;
                let then_ty = self.validate_expr(fn_name, then_branch, scopes)?;
                let else_ty = match else_branch {
                    Some(eb) => Some(self.validate_expr(fn_name, eb, scopes)?),
                    None => {
                        self.record_type(&VirType::Unit);
                        None
                    }
                };
                if matches!(cond_ty, ExprTy::Never) {
                    return Ok(ExprTy::Never);
                }
                match else_ty {
                    None => Ok(ExprTy::Known(VirType::Unit)),
                    Some(eb_ty) => match (then_ty, eb_ty) {
                        (ExprTy::Known(t), _) | (ExprTy::Never, ExprTy::Known(t)) => {
                            Ok(ExprTy::Known(t))
                        }
                        (ExprTy::Never, ExprTy::Never) => Ok(ExprTy::Never),
                    },
                }
            }
            VirExpr::Match { scrutinee, arms } => {
                let scrut_ty = self.validate_expr(fn_name, scrutinee, scopes)?;
                let scrut_opt = match &scrut_ty {
                    ExprTy::Known(t) => Some(t),
                    ExprTy::Never => None,
                };
                let mut result_ty: Option<VirType> = None;
                for arm in arms {
                    let mut arm_scope = BTreeMap::new();
                    self.validate_pattern(fn_name, &arm.pattern, scrut_opt, &mut arm_scope)?;
                    scopes.push(arm_scope);
                    if let Some(g) = &arm.guard {
                        let _ = self.validate_expr(fn_name, g, scopes)?;
                    }
                    let body_ty = self.validate_expr(fn_name, &arm.body, scopes)?;
                    scopes.pop();
                    if result_ty.is_none()
                        && let ExprTy::Known(t) = body_ty
                    {
                        result_ty = Some(t);
                    }
                }
                if matches!(scrut_ty, ExprTy::Never) {
                    Ok(ExprTy::Never)
                } else {
                    match result_ty {
                        Some(t) => Ok(ExprTy::Known(t)),
                        None => Ok(ExprTy::Never),
                    }
                }
            }
            VirExpr::Return(val) => {
                let _ = self.validate_expr(fn_name, val, scopes)?;
                Ok(ExprTy::Never)
            }
            VirExpr::Block { stmts, tail } => {
                scopes.push(BTreeMap::new());
                let mut diverged = false;
                for s in stmts {
                    if self.validate_stmt(fn_name, s, scopes)? {
                        diverged = true;
                    }
                }
                let tail_ty = match tail {
                    Some(t) => self.validate_expr(fn_name, t, scopes)?,
                    None => {
                        self.record_type(&VirType::Unit);
                        ExprTy::Known(VirType::Unit)
                    }
                };
                scopes.pop();
                if diverged {
                    Ok(ExprTy::Never)
                } else {
                    Ok(tail_ty)
                }
            }
            VirExpr::CheckedCheck {
                inner_ty,
                pred_fn,
                expr,
            } => {
                let checked_ty = VirType::Checked {
                    inner: Box::new(normalize_vir_type(inner_ty)),
                    pred_fn: pred_fn.clone(),
                };
                self.validate_type(&checked_ty, &format!("Checked::check in '{fn_name}'"))?;
                let inner_res = self.validate_expr(fn_name, expr, scopes)?;
                let ret_ty = VirType::Option(Box::new(checked_ty));
                self.record_type(&ret_ty);
                if matches!(inner_res, ExprTy::Never) {
                    Ok(ExprTy::Never)
                } else {
                    Ok(ExprTy::Known(ret_ty))
                }
            }
            VirExpr::CheckedFromProved {
                inner_ty,
                pred_fn,
                expr,
            } => {
                let checked_ty = VirType::Checked {
                    inner: Box::new(normalize_vir_type(inner_ty)),
                    pred_fn: pred_fn.clone(),
                };
                self.validate_type(&checked_ty, &format!("Checked::from_proved in '{fn_name}'"))?;
                let inner_res = self.validate_expr(fn_name, expr, scopes)?;
                if matches!(inner_res, ExprTy::Never) {
                    Ok(ExprTy::Never)
                } else {
                    Ok(ExprTy::Known(checked_ty))
                }
            }
            VirExpr::CheckedValue {
                inner_ty,
                pred_fn,
                expr,
            } => {
                let checked_ty = VirType::Checked {
                    inner: Box::new(normalize_vir_type(inner_ty)),
                    pred_fn: pred_fn.clone(),
                };
                self.validate_type(&checked_ty, &format!("Checked::value in '{fn_name}'"))?;
                let inner_res = self.validate_expr(fn_name, expr, scopes)?;
                let norm_inner = normalize_vir_type(inner_ty);
                self.record_type(&norm_inner);
                if matches!(inner_res, ExprTy::Never) {
                    Ok(ExprTy::Never)
                } else {
                    Ok(ExprTy::Known(norm_inner))
                }
            }
        }
    }
}

// ---------------------------------------------------------------------------
// Module-level emission context & C11 helpers
// ---------------------------------------------------------------------------

struct ModuleEmitCtx<'a> {
    module: &'a VirModule,
    prefix: &'a C11Prefix,
    layout: &'a C11LayoutRegistry,
    catalog: &'a VirLayoutCatalog,
    fn_sigs: &'a BTreeMap<&'a str, &'a VirFn>,
    fn_c_names: &'a BTreeMap<String, String>,
    checked_check_fns: &'a BTreeMap<(VirType, String), CheckedHelperInfo>,
}

impl<'a> ModuleEmitCtx<'a> {
    fn val_type(&self, ty: &VirType) -> Result<ValType, C11CodegenError> {
        self.catalog.vir_type_to_val_type(ty, "C11 emission")
    }

    fn c_type(&self, ty: &VirType) -> Result<&'a str, C11CodegenError> {
        let vt = self.val_type(ty)?;
        Ok(self.layout.c_type(&vt))
    }

    fn eq_fn(&self, ty: &VirType) -> Result<&'a str, C11CodegenError> {
        let vt = self.val_type(ty)?;
        self.layout
            .eq_fn(&vt)
            .ok_or_else(|| C11CodegenError::InternalInvariant {
                detail: format!("missing _eq_ helper for type {ty:?}"),
            })
    }

    fn zero_init_brace(&self, ty: &VirType) -> Result<String, C11CodegenError> {
        let vt = self.val_type(ty)?;
        self.layout
            .zero_init_with_catalog(self.catalog, &vt)
            .map_err(|e| C11CodegenError::InternalInvariant {
                detail: e.to_string(),
            })
    }

    fn zero_init_expr(&self, ty: &VirType) -> Result<String, C11CodegenError> {
        let norm = normalize_vir_type(ty);
        let brace = self.zero_init_brace(&norm)?;
        match norm {
            VirType::Bool | VirType::Int(VirIntRepr::CheckedU64) => Ok(brace),
            _ => {
                let c_ty = self.c_type(&norm)?;
                Ok(format!("(({c_ty}){brace})"))
            }
        }
    }

    fn unit_lit_expr(&self) -> Result<String, C11CodegenError> {
        let c_ty = self.c_type(&VirType::Unit)?;
        Ok(format!("(({c_ty}){{ ._unit = (uint8_t)0u }})"))
    }

    fn format_fn_signature(&self, f: &VirFn) -> Result<String, C11CodegenError> {
        let ret_c = self.c_type(&f.ret_ty)?;
        let c_name = &self.fn_c_names[&f.name];
        if f.params.is_empty() {
            return Ok(format!("{ret_c} {c_name}(void)"));
        }
        let disambig = disambiguate_member_names(f.params.iter().map(|p| p.name.as_str()));
        let mut params_str = Vec::with_capacity(f.params.len());
        for (p, cname_part) in f.params.iter().zip(disambig) {
            let p_c_ty = self.c_type(&p.ty)?;
            let p_ident = format!("_vouch_p_{cname_part}");
            match p.mode {
                VirPassMode::ByVal => params_str.push(format!("{p_c_ty} {p_ident}")),
                VirPassMode::ByRef => params_str.push(format!("const {p_c_ty} *{p_ident}")),
                other => {
                    return Err(C11CodegenError::UnsupportedPassMode {
                        fn_name: f.name.clone(),
                        param_name: p.name.clone(),
                        mode: format!("{other:?}"),
                    });
                }
            }
        }
        Ok(format!("{ret_c} {c_name}({})", params_str.join(", ")))
    }

    fn emit_checked_check_helper(
        &self,
        helper: &CheckedHelperInfo,
        out: &mut String,
    ) -> Result<(), C11CodegenError> {
        let inner_c_ty = self.c_type(&helper.inner_ty)?;
        let pred_fn_sig = self.fn_sigs[helper.pred_fn.as_str()];
        let pred_c_name = &self.fn_c_names[&helper.pred_fn];
        let zero_inner = self.zero_init_brace(&helper.inner_ty)?;
        let by_val = helper.inner_ty.is_copy_scalar();

        let _ = writeln!(out, "#ifndef {}", helper.guard_macro);
        let _ = writeln!(out, "#define {}", helper.guard_macro);
        if by_val {
            let _ = writeln!(
                out,
                "VOUCH_C11_UNUSED static inline {} {}({inner_c_ty} _vouch_p_val) {{",
                helper.opt_checked_c_ty, helper.fn_name
            );
            let pred_arg = match pred_fn_sig.params[0].mode {
                VirPassMode::ByVal => "_vouch_p_val",
                VirPassMode::ByRef => "&_vouch_p_val",
                _ => unreachable!("validated pass mode"),
            };
            let _ = writeln!(out, "    if ({pred_c_name}({pred_arg})) {{");
            let _ = writeln!(
                out,
                "        return (({}){{ .is_some = true, .value = {{ .value = _vouch_p_val }} }});",
                helper.opt_checked_c_ty
            );
            let _ = writeln!(out, "    }}");
            let _ = writeln!(
                out,
                "    return (({}){{ .is_some = false, .value = {{ .value = {zero_inner} }} }});",
                helper.opt_checked_c_ty
            );
            let _ = writeln!(out, "}}");
        } else {
            let _ = writeln!(
                out,
                "VOUCH_C11_UNUSED static inline {} {}(const {inner_c_ty} *_vouch_p_val) {{",
                helper.opt_checked_c_ty, helper.fn_name
            );
            let _ = writeln!(out, "    if (_vouch_p_val == NULL) {{");
            let _ = writeln!(out, "        VOUCH_C11_TRAP();");
            let _ = writeln!(
                out,
                "        return (({}){{ .is_some = false, .value = {{ .value = {zero_inner} }} }});",
                helper.opt_checked_c_ty
            );
            let _ = writeln!(out, "    }}");
            let pred_arg = match pred_fn_sig.params[0].mode {
                VirPassMode::ByVal => "(*_vouch_p_val)",
                VirPassMode::ByRef => "_vouch_p_val",
                _ => unreachable!("validated pass mode"),
            };
            let _ = writeln!(out, "    if ({pred_c_name}({pred_arg})) {{");
            let _ = writeln!(
                out,
                "        return (({}){{ .is_some = true, .value = {{ .value = (*_vouch_p_val) }} }});",
                helper.opt_checked_c_ty
            );
            let _ = writeln!(out, "    }}");
            let _ = writeln!(
                out,
                "    return (({}){{ .is_some = false, .value = {{ .value = {zero_inner} }} }});",
                helper.opt_checked_c_ty
            );
            let _ = writeln!(out, "}}");
        }
        let _ = writeln!(out, "#endif\n");
        Ok(())
    }

    /// Choose `static inline` for leaf/small helpers, and `VOUCH_C11_NOINLINE static` for
    /// non-leaf functions with composite stack-frame pressure so aggressive single-caller inlining
    /// does not fuse independent aggregate stack slots across call trees (preserving tight
    /// embedded `-Wframe-larger-than=512` stack budgets without `-Wattributes` warnings).
    fn fn_storage_qualifiers(&self, f: &VirFn) -> &'static str {
        if self.needs_frame_isolation(f) {
            "VOUCH_C11_UNUSED VOUCH_C11_NOINLINE static"
        } else {
            "VOUCH_C11_UNUSED static inline"
        }
    }

    fn needs_frame_isolation(&self, f: &VirFn) -> bool {
        let mut callees = BTreeSet::new();
        collect_expr_callees(&f.body, &mut callees);
        if callees.is_empty() {
            return false;
        }
        let composite_lets = count_composite_lets(&f.body);
        if composite_lets >= 2 {
            return true;
        }
        if !f.ret_ty.is_copy_scalar() {
            // Keep tiny composite-returning wrappers that only call leaf scalar functions
            // and declare no composite locals (e.g. `rect_union`) `static inline`.
            let only_leaf_scalar_callees = callees.iter().all(|name| {
                self.fn_sigs.get(name.as_str()).is_some_and(|callee| {
                    callee.ret_ty.is_copy_scalar() && !expr_has_any_call(&callee.body)
                })
            });
            if !(only_leaf_scalar_callees && composite_lets == 0) {
                return true;
            }
        }
        false
    }

    fn emit_fn_definition(&self, f: &VirFn, out: &mut String) -> Result<(), C11CodegenError> {
        let qual = self.fn_storage_qualifiers(f);
        let sig = self.format_fn_signature(f)?;
        let _ = writeln!(out, "{qual} {sig} {{");

        let mut emitter = FnEmitter::new(self, f);
        emitter.emit_prologue()?;

        // Lower body at top level without redundant outer braces when it is a Block.
        match &f.body {
            VirExpr::Block { stmts, tail } => {
                emitter.lower_block_contents(stmts, tail.as_deref(), &Dest::Return, 1)?;
            }
            other => {
                let _ = emitter.lower_expr_to_dest(other, &Dest::Return, 1)?;
            }
        }

        for line in &emitter.lines {
            out.push_str(line);
            out.push('\n');
        }
        let _ = writeln!(out, "}}\n");
        Ok(())
    }
}

fn emit_u64_checked_arith_helpers(prefix: &C11Prefix, out: &mut String) {
    let p_up = &prefix.upper;
    let p_lo = &prefix.lower;
    let _ = writeln!(out, "#ifndef {p_up}_U64_CHECKED_ARITH_DEFINED");
    let _ = writeln!(out, "#define {p_up}_U64_CHECKED_ARITH_DEFINED");
    let _ = writeln!(
        out,
        "VOUCH_C11_UNUSED static inline uint64_t {p_lo}_u64_checked_add(uint64_t _vouch_a, uint64_t _vouch_b) {{\n\
         \x20   if (_vouch_a > UINT64_MAX - _vouch_b) {{\n\
         \x20       VOUCH_C11_TRAP();\n\
         \x20       return UINT64_C(0);\n\
         \x20   }}\n\
         \x20   return _vouch_a + _vouch_b;\n\
         }}\n"
    );
    let _ = writeln!(
        out,
        "VOUCH_C11_UNUSED static inline uint64_t {p_lo}_u64_checked_sub(uint64_t _vouch_a, uint64_t _vouch_b) {{\n\
         \x20   if (_vouch_a < _vouch_b) {{\n\
         \x20       VOUCH_C11_TRAP();\n\
         \x20       return UINT64_C(0);\n\
         \x20   }}\n\
         \x20   return _vouch_a - _vouch_b;\n\
         }}\n"
    );
    let _ = writeln!(
        out,
        "VOUCH_C11_UNUSED static inline uint64_t {p_lo}_u64_checked_mul(uint64_t _vouch_a, uint64_t _vouch_b) {{\n\
         \x20   if (_vouch_b != UINT64_C(0) && _vouch_a > UINT64_MAX / _vouch_b) {{\n\
         \x20       VOUCH_C11_TRAP();\n\
         \x20       return UINT64_C(0);\n\
         \x20   }}\n\
         \x20   return _vouch_a * _vouch_b;\n\
         }}\n"
    );
    let _ = writeln!(
        out,
        "VOUCH_C11_UNUSED static inline uint64_t {p_lo}_u64_checked_div(uint64_t _vouch_a, uint64_t _vouch_b) {{\n\
         \x20   if (_vouch_b == UINT64_C(0)) {{\n\
         \x20       VOUCH_C11_TRAP();\n\
         \x20       return UINT64_C(0);\n\
         \x20   }}\n\
         \x20   return _vouch_a / _vouch_b;\n\
         }}\n"
    );
    let _ = writeln!(
        out,
        "VOUCH_C11_UNUSED static inline uint64_t {p_lo}_u64_checked_rem(uint64_t _vouch_a, uint64_t _vouch_b) {{\n\
         \x20   if (_vouch_b == UINT64_C(0)) {{\n\
         \x20       VOUCH_C11_TRAP();\n\
         \x20       return UINT64_C(0);\n\
         \x20   }}\n\
         \x20   return _vouch_a % _vouch_b;\n\
         }}"
    );
    let _ = writeln!(out, "#endif\n");
}

// ---------------------------------------------------------------------------
// Function-level destination-driven ISO C11 emitter
// ---------------------------------------------------------------------------

#[derive(Debug, Clone)]
enum Dest {
    Return,
    Assign(String),
    Discard,
}

#[derive(Debug, Clone)]
enum LoweredVal {
    Expr(String),
    Diverged,
}

#[derive(Debug, Clone)]
struct VarBinding {
    c_name: String,
    ty: VirType,
    is_ptr: bool,
    mutable: bool,
}

#[derive(Debug, Clone)]
struct PlaceInfo {
    val_expr: String,
    ptr_expr: String,
    is_direct_ptr: bool,
    ty: VirType,
}

#[derive(Debug, Clone)]
struct ScrutPath {
    val_expr: String,
    ptr_expr: String,
    is_direct_ptr: bool,
}

impl ScrutPath {
    fn from_ptr(ptr: &str) -> Self {
        Self {
            val_expr: format!("(*{ptr})"),
            ptr_expr: ptr.to_string(),
            is_direct_ptr: true,
        }
    }

    fn from_val(var: &str) -> Self {
        Self {
            val_expr: var.to_string(),
            ptr_expr: format!("&{var}"),
            is_direct_ptr: false,
        }
    }

    fn member(&self, field: &str) -> Self {
        let val = if self.is_direct_ptr {
            format!("{}->{field}", self.ptr_expr)
        } else {
            format!("{}.{field}", self.val_expr)
        };
        let ptr = format!("&{val}");
        Self {
            val_expr: val,
            ptr_expr: ptr,
            is_direct_ptr: false,
        }
    }
}

struct FnEmitter<'a> {
    ctx: &'a ModuleEmitCtx<'a>,
    func: &'a VirFn,
    scopes: Vec<BTreeMap<String, VarBinding>>,
    used_locals: BTreeSet<String>,
    next_tmp: usize,
    next_match: usize,
    lines: Vec<String>,
}

impl<'a> FnEmitter<'a> {
    fn new(ctx: &'a ModuleEmitCtx<'a>, func: &'a VirFn) -> Self {
        let mut root_scope = BTreeMap::new();
        let disambig = disambiguate_member_names(func.params.iter().map(|p| p.name.as_str()));
        for (p, cname_part) in func.params.iter().zip(disambig) {
            let c_name = format!("_vouch_p_{cname_part}");
            root_scope.insert(
                p.name.clone(),
                VarBinding {
                    c_name,
                    ty: normalize_vir_type(&p.ty),
                    is_ptr: p.mode == VirPassMode::ByRef,
                    mutable: false,
                },
            );
        }
        Self {
            ctx,
            func,
            scopes: vec![root_scope],
            used_locals: BTreeSet::new(),
            next_tmp: 0,
            next_match: 0,
            lines: Vec::new(),
        }
    }

    fn indent_str(indent: usize) -> String {
        "    ".repeat(indent)
    }

    fn push_line(&mut self, indent: usize, text: impl AsRef<str>) {
        self.lines
            .push(format!("{}{}", Self::indent_str(indent), text.as_ref()));
    }

    fn alloc_tmp(&mut self) -> String {
        let id = self.next_tmp;
        self.next_tmp += 1;
        format!("_vouch_t{id}")
    }

    fn alloc_match_flag(&mut self) -> String {
        let id = self.next_match;
        self.next_match += 1;
        format!("_vouch_m{id}")
    }

    fn alloc_local_name(&mut self, raw: &str) -> String {
        let base = format!("_vouch_l_{}", sanitize_c_ident(raw));
        if self.used_locals.insert(base.clone()) {
            return base;
        }
        let mut n = 2usize;
        loop {
            let cand = format!("{base}_{n}");
            if self.used_locals.insert(cand.clone()) {
                return cand;
            }
            n += 1;
        }
    }

    fn lookup_var(&self, name: &str) -> Result<VarBinding, C11CodegenError> {
        for frame in self.scopes.iter().rev() {
            if let Some(b) = frame.get(name) {
                return Ok(b.clone());
            }
        }
        Err(C11CodegenError::InternalInvariant {
            detail: format!(
                "unbound variable '{name}' during lowering of '{}'",
                self.func.name
            ),
        })
    }

    fn emit_prologue(&mut self) -> Result<(), C11CodegenError> {
        let mut ptr_checks = Vec::new();
        let mut unused_val_params = Vec::new();
        for p in &self.func.params {
            let binding = self.lookup_var(&p.name)?;
            if binding.is_ptr {
                ptr_checks.push(format!("{} == NULL", binding.c_name));
            } else if !expr_reads_var(&self.func.body, &p.name) {
                unused_val_params.push(binding.c_name);
            }
        }
        if !ptr_checks.is_empty() {
            let zero_ret = self.ctx.zero_init_expr(&self.func.ret_ty)?;
            self.push_line(1, format!("if ({}) {{", format_disjunction(&ptr_checks)));
            self.push_line(2, "VOUCH_C11_TRAP();");
            self.push_line(2, format!("return {zero_ret};"));
            self.push_line(1, "}");
        }
        for c_name in unused_val_params {
            self.push_line(1, format!("(void){c_name};"));
        }
        Ok(())
    }

    fn infer_expr_ty(&self, expr: &VirExpr) -> Result<ExprTy, C11CodegenError> {
        let mut type_scopes: Vec<BTreeMap<String, VirType>> = self
            .scopes
            .iter()
            .map(|frame| {
                frame
                    .iter()
                    .map(|(k, v)| (k.clone(), v.ty.clone()))
                    .collect()
            })
            .collect();
        self.infer_expr_ty_in(expr, &mut type_scopes)
    }

    fn infer_expr_ty_in(
        &self,
        expr: &VirExpr,
        scopes: &mut Vec<BTreeMap<String, VirType>>,
    ) -> Result<ExprTy, C11CodegenError> {
        match expr {
            VirExpr::Unit => Ok(ExprTy::Known(VirType::Unit)),
            VirExpr::BoolLit(_) => Ok(ExprTy::Known(VirType::Bool)),
            VirExpr::U64Lit(_) => Ok(ExprTy::Known(VirType::u64())),
            VirExpr::Var(name) => {
                for frame in scopes.iter().rev() {
                    if let Some(ty) = frame.get(name) {
                        return Ok(ExprTy::Known(ty.clone()));
                    }
                }
                Err(C11CodegenError::InternalInvariant {
                    detail: format!("unbound var '{name}' during type inference"),
                })
            }
            VirExpr::Unary { expr, .. } => match self.infer_expr_ty_in(expr, scopes)? {
                ExprTy::Never => Ok(ExprTy::Never),
                ExprTy::Known(_) => Ok(ExprTy::Known(VirType::Bool)),
            },
            VirExpr::Binary { op, lhs, rhs, .. } => {
                let lt = self.infer_expr_ty_in(lhs, scopes)?;
                if matches!(lt, ExprTy::Never) {
                    return Ok(ExprTy::Never);
                }
                match op {
                    VirBinOp::And | VirBinOp::Or => Ok(ExprTy::Known(VirType::Bool)),
                    VirBinOp::Add
                    | VirBinOp::Sub
                    | VirBinOp::Mul
                    | VirBinOp::Div
                    | VirBinOp::Mod => {
                        let rt = self.infer_expr_ty_in(rhs, scopes)?;
                        if matches!(rt, ExprTy::Never) {
                            Ok(ExprTy::Never)
                        } else {
                            Ok(ExprTy::Known(VirType::u64()))
                        }
                    }
                    _ => {
                        let rt = self.infer_expr_ty_in(rhs, scopes)?;
                        if matches!(rt, ExprTy::Never) {
                            Ok(ExprTy::Never)
                        } else {
                            Ok(ExprTy::Known(VirType::Bool))
                        }
                    }
                }
            }
            VirExpr::TupleLit(items) => {
                if items.is_empty() {
                    return Ok(ExprTy::Known(VirType::Unit));
                }
                let mut out = Vec::with_capacity(items.len());
                for item in items {
                    match self.infer_expr_ty_in(item, scopes)? {
                        ExprTy::Never => return Ok(ExprTy::Never),
                        ExprTy::Known(t) => out.push(t),
                    }
                }
                Ok(ExprTy::Known(VirType::Tuple(out)))
            }
            VirExpr::TupleProj { tuple, index } => match self.infer_expr_ty_in(tuple, scopes)? {
                ExprTy::Never => Ok(ExprTy::Never),
                ExprTy::Known(VirType::Tuple(ts)) => Ok(ExprTy::Known(ts[*index].clone())),
                ExprTy::Known(other) => Err(C11CodegenError::InternalInvariant {
                    detail: format!("TupleProj on non-tuple {other:?}"),
                }),
            },
            VirExpr::OptionSome(inner) => match self.infer_expr_ty_in(inner, scopes)? {
                ExprTy::Never => Ok(ExprTy::Never),
                ExprTy::Known(t) => Ok(ExprTy::Known(VirType::Option(Box::new(t)))),
            },
            VirExpr::OptionNone { elem_ty } => Ok(ExprTy::Known(VirType::Option(Box::new(
                normalize_vir_type(elem_ty),
            )))),
            VirExpr::StructLit {
                struct_name,
                fields,
            } => {
                for (_, fexpr) in fields {
                    if matches!(self.infer_expr_ty_in(fexpr, scopes)?, ExprTy::Never) {
                        return Ok(ExprTy::Never);
                    }
                }
                Ok(ExprTy::Known(VirType::Struct(struct_name.clone())))
            }
            VirExpr::FieldAccess { base, field } => match self.infer_expr_ty_in(base, scopes)? {
                ExprTy::Never => Ok(ExprTy::Never),
                ExprTy::Known(VirType::Struct(sname)) => {
                    let sdecl = self
                        .ctx
                        .module
                        .find_struct(&sname)
                        .expect("validated struct");
                    let (_, fty) = sdecl
                        .fields
                        .iter()
                        .find(|(n, _)| n == field)
                        .expect("validated field");
                    Ok(ExprTy::Known(normalize_vir_type(fty)))
                }
                ExprTy::Known(other) => Err(C11CodegenError::InternalInvariant {
                    detail: format!("FieldAccess on non-struct {other:?}"),
                }),
            },
            VirExpr::EnumVariant {
                enum_name, payload, ..
            } => {
                if let Some(p) = payload
                    && matches!(self.infer_expr_ty_in(p, scopes)?, ExprTy::Never)
                {
                    return Ok(ExprTy::Never);
                }
                Ok(ExprTy::Known(VirType::Enum(enum_name.clone())))
            }
            VirExpr::Call { callee, args } => {
                for a in args {
                    if matches!(self.infer_expr_ty_in(&a.expr, scopes)?, ExprTy::Never) {
                        return Ok(ExprTy::Never);
                    }
                }
                let cfn = self.ctx.fn_sigs[callee.as_str()];
                Ok(ExprTy::Known(normalize_vir_type(&cfn.ret_ty)))
            }
            VirExpr::If {
                cond,
                then_branch,
                else_branch,
            } => {
                if matches!(self.infer_expr_ty_in(cond, scopes)?, ExprTy::Never) {
                    return Ok(ExprTy::Never);
                }
                let tt = self.infer_expr_ty_in(then_branch, scopes)?;
                match else_branch {
                    None => Ok(ExprTy::Known(VirType::Unit)),
                    Some(eb) => {
                        let et = self.infer_expr_ty_in(eb, scopes)?;
                        match (tt, et) {
                            (ExprTy::Known(t), _) | (ExprTy::Never, ExprTy::Known(t)) => {
                                Ok(ExprTy::Known(t))
                            }
                            (ExprTy::Never, ExprTy::Never) => Ok(ExprTy::Never),
                        }
                    }
                }
            }
            VirExpr::Match { scrutinee, arms } => {
                let st = self.infer_expr_ty_in(scrutinee, scopes)?;
                let ExprTy::Known(scrut_ty) = st else {
                    return Ok(ExprTy::Never);
                };
                for arm in arms {
                    let mut arm_scope = BTreeMap::new();
                    self.collect_pattern_binding_types(&arm.pattern, &scrut_ty, &mut arm_scope);
                    scopes.push(arm_scope);
                    let bt = self.infer_expr_ty_in(&arm.body, scopes)?;
                    scopes.pop();
                    if let ExprTy::Known(t) = bt {
                        return Ok(ExprTy::Known(t));
                    }
                }
                Ok(ExprTy::Never)
            }
            VirExpr::Return(_) => Ok(ExprTy::Never),
            VirExpr::Block { stmts, tail } => {
                scopes.push(BTreeMap::new());
                let mut diverged = false;
                for s in stmts {
                    match s {
                        VirStmt::Let {
                            name, ty, value, ..
                        } => {
                            if matches!(self.infer_expr_ty_in(value, scopes)?, ExprTy::Never) {
                                diverged = true;
                                break;
                            }
                            if name != "_" {
                                scopes
                                    .last_mut()
                                    .expect("scope")
                                    .insert(name.clone(), normalize_vir_type(ty));
                            }
                        }
                        VirStmt::Assign { value, .. } | VirStmt::Expr(value) => {
                            if matches!(self.infer_expr_ty_in(value, scopes)?, ExprTy::Never) {
                                diverged = true;
                                break;
                            }
                        }
                        _ => {}
                    }
                }
                let res = if diverged {
                    ExprTy::Never
                } else if let Some(t) = tail {
                    self.infer_expr_ty_in(t, scopes)?
                } else {
                    ExprTy::Known(VirType::Unit)
                };
                scopes.pop();
                Ok(res)
            }
            VirExpr::CheckedCheck {
                inner_ty,
                pred_fn,
                expr,
            } => {
                if matches!(self.infer_expr_ty_in(expr, scopes)?, ExprTy::Never) {
                    Ok(ExprTy::Never)
                } else {
                    Ok(ExprTy::Known(VirType::Option(Box::new(VirType::Checked {
                        inner: Box::new(normalize_vir_type(inner_ty)),
                        pred_fn: pred_fn.clone(),
                    }))))
                }
            }
            VirExpr::CheckedFromProved {
                inner_ty,
                pred_fn,
                expr,
            } => {
                if matches!(self.infer_expr_ty_in(expr, scopes)?, ExprTy::Never) {
                    Ok(ExprTy::Never)
                } else {
                    Ok(ExprTy::Known(VirType::Checked {
                        inner: Box::new(normalize_vir_type(inner_ty)),
                        pred_fn: pred_fn.clone(),
                    }))
                }
            }
            VirExpr::CheckedValue { inner_ty, expr, .. } => {
                if matches!(self.infer_expr_ty_in(expr, scopes)?, ExprTy::Never) {
                    Ok(ExprTy::Never)
                } else {
                    Ok(ExprTy::Known(normalize_vir_type(inner_ty)))
                }
            }
            other => Err(C11CodegenError::InternalInvariant {
                detail: format!("unexpected unvalidated expr {other:?}"),
            }),
        }
    }

    fn collect_pattern_binding_types(
        &self,
        pat: &VirPattern,
        scrut_ty: &VirType,
        out: &mut BTreeMap<String, VirType>,
    ) {
        match pat {
            VirPattern::Bind(name) if name != "_" => {
                out.insert(name.clone(), normalize_vir_type(scrut_ty));
            }
            VirPattern::Tuple(pats) => {
                if let VirType::Tuple(ts) = scrut_ty {
                    for (p, t) in pats.iter().zip(ts) {
                        self.collect_pattern_binding_types(p, t, out);
                    }
                }
            }
            VirPattern::OptionSome(inner) => {
                if let VirType::Option(t) = scrut_ty {
                    self.collect_pattern_binding_types(inner, t, out);
                }
            }
            VirPattern::EnumVariant {
                enum_name,
                variant_name,
                payload: Some(ppat),
            } => {
                if let Some(edecl) = self.ctx.module.find_enum(enum_name)
                    && let Some((_, Some(pty))) =
                        edecl.variants.iter().find(|(vn, _)| vn == variant_name)
                {
                    self.collect_pattern_binding_types(ppat, pty, out);
                }
            }
            _ => {}
        }
    }

    fn as_borrowable_place(
        &self,
        expr: &VirExpr,
        allow_mut: bool,
    ) -> Result<Option<PlaceInfo>, C11CodegenError> {
        match expr {
            VirExpr::Var(name) => {
                let b = self.lookup_var(name)?;
                if b.mutable && !allow_mut {
                    return Ok(None);
                }
                if b.is_ptr {
                    Ok(Some(PlaceInfo {
                        val_expr: format!("(*{})", b.c_name),
                        ptr_expr: b.c_name,
                        is_direct_ptr: true,
                        ty: b.ty,
                    }))
                } else {
                    Ok(Some(PlaceInfo {
                        val_expr: b.c_name.clone(),
                        ptr_expr: format!("&{}", b.c_name),
                        is_direct_ptr: false,
                        ty: b.ty,
                    }))
                }
            }
            VirExpr::FieldAccess { base, field } => {
                let Some(base_place) = self.as_borrowable_place(base, allow_mut)? else {
                    return Ok(None);
                };
                let VirType::Struct(sname) = &base_place.ty else {
                    return Ok(None);
                };
                let (c_field, fty) = self.resolve_struct_field(sname, field)?;
                let val_expr = if base_place.is_direct_ptr {
                    format!("{}->{c_field}", base_place.ptr_expr)
                } else {
                    format!("{}.{c_field}", base_place.val_expr)
                };
                let ptr_expr = format!("&{val_expr}");
                Ok(Some(PlaceInfo {
                    val_expr,
                    ptr_expr,
                    is_direct_ptr: false,
                    ty: fty,
                }))
            }
            VirExpr::TupleProj { tuple, index } => {
                let Some(base_place) = self.as_borrowable_place(tuple, allow_mut)? else {
                    return Ok(None);
                };
                let VirType::Tuple(elems) = &base_place.ty else {
                    return Ok(None);
                };
                let elem_ty = elems[*index].clone();
                let val_expr = if base_place.is_direct_ptr {
                    format!("{}->f{index}", base_place.ptr_expr)
                } else {
                    format!("{}.f{index}", base_place.val_expr)
                };
                let ptr_expr = format!("&{val_expr}");
                Ok(Some(PlaceInfo {
                    val_expr,
                    ptr_expr,
                    is_direct_ptr: false,
                    ty: elem_ty,
                }))
            }
            VirExpr::CheckedValue { inner_ty, expr, .. } => {
                let Some(base_place) = self.as_borrowable_place(expr, allow_mut)? else {
                    return Ok(None);
                };
                let val_expr = if base_place.is_direct_ptr {
                    format!("{}->value", base_place.ptr_expr)
                } else {
                    format!("{}.value", base_place.val_expr)
                };
                let ptr_expr = format!("&{val_expr}");
                Ok(Some(PlaceInfo {
                    val_expr,
                    ptr_expr,
                    is_direct_ptr: false,
                    ty: normalize_vir_type(inner_ty),
                }))
            }
            _ => Ok(None),
        }
    }

    fn resolve_struct_field(
        &self,
        struct_name: &str,
        field_name: &str,
    ) -> Result<(String, VirType), C11CodegenError> {
        let sid = self.ctx.catalog.struct_id(struct_name).ok_or_else(|| {
            C11CodegenError::UnknownTypeDecl {
                kind: "struct",
                name: struct_name.to_string(),
            }
        })?;
        let sdecl = self
            .ctx
            .module
            .find_struct(struct_name)
            .expect("validated struct");
        let sinfo = &self.ctx.layout.structs[&sid];
        for (idx, (fname, fty)) in sdecl.fields.iter().enumerate() {
            if fname == field_name {
                return Ok((sinfo.c_fields[idx].clone(), normalize_vir_type(fty)));
            }
        }
        Err(C11CodegenError::InternalInvariant {
            detail: format!("unknown field '{field_name}' on struct '{struct_name}'"),
        })
    }

    fn expr_is_pure_immutable(&self, expr: &VirExpr) -> bool {
        match expr {
            VirExpr::Unit
            | VirExpr::BoolLit(_)
            | VirExpr::U64Lit(_)
            | VirExpr::OptionNone { .. } => true,
            VirExpr::Var(name) => self.lookup_var(name).is_ok_and(|b| !b.mutable),
            VirExpr::FieldAccess { base, .. }
            | VirExpr::TupleProj { tuple: base, .. }
            | VirExpr::OptionSome(base)
            | VirExpr::CheckedFromProved { expr: base, .. }
            | VirExpr::CheckedValue { expr: base, .. }
            | VirExpr::Unary { expr: base, .. } => self.expr_is_pure_immutable(base),
            VirExpr::TupleLit(items) => items.iter().all(|e| self.expr_is_pure_immutable(e)),
            VirExpr::StructLit { fields, .. } => {
                fields.iter().all(|(_, e)| self.expr_is_pure_immutable(e))
            }
            VirExpr::EnumVariant { payload, .. } => payload
                .as_deref()
                .is_none_or(|p| self.expr_is_pure_immutable(p)),
            _ => false,
        }
    }

    fn expr_may_emit_stmts_or_assign(&self, expr: &VirExpr) -> bool {
        match expr {
            VirExpr::If { .. }
            | VirExpr::Match { .. }
            | VirExpr::Block { .. }
            | VirExpr::Return(_) => true,
            VirExpr::Unit
            | VirExpr::BoolLit(_)
            | VirExpr::U64Lit(_)
            | VirExpr::Var(_)
            | VirExpr::OptionNone { .. } => false,
            VirExpr::Unary { expr, .. }
            | VirExpr::TupleProj { tuple: expr, .. }
            | VirExpr::OptionSome(expr)
            | VirExpr::FieldAccess { base: expr, .. }
            | VirExpr::CheckedFromProved { expr, .. }
            | VirExpr::CheckedValue { expr, .. } => self.expr_may_emit_stmts_or_assign(expr),
            VirExpr::CheckedCheck { inner_ty, expr, .. } => {
                self.expr_may_emit_stmts_or_assign(expr)
                    || (!inner_ty.is_copy_scalar()
                        && self
                            .as_borrowable_place(expr, true)
                            .ok()
                            .flatten()
                            .is_none())
            }
            VirExpr::Binary {
                op,
                operand_ty,
                lhs,
                rhs,
            } => {
                if self.expr_may_emit_stmts_or_assign(lhs)
                    || self.expr_may_emit_stmts_or_assign(rhs)
                {
                    return true;
                }
                if matches!(op, VirBinOp::Eq | VirBinOp::Ne)
                    && !matches!(
                        operand_ty,
                        VirType::Bool | VirType::Int(VirIntRepr::CheckedU64)
                    )
                {
                    let l_place = self.as_borrowable_place(lhs, true).ok().flatten().is_some();
                    let r_place = self.as_borrowable_place(rhs, true).ok().flatten().is_some();
                    return !l_place || !r_place;
                }
                false
            }
            VirExpr::TupleLit(items) => items.iter().any(|e| self.expr_may_emit_stmts_or_assign(e)),
            VirExpr::StructLit { fields, .. } => fields
                .iter()
                .any(|(_, e)| self.expr_may_emit_stmts_or_assign(e)),
            VirExpr::EnumVariant { payload, .. } => payload
                .as_deref()
                .is_some_and(|p| self.expr_may_emit_stmts_or_assign(p)),
            VirExpr::Call { args, .. } => args.iter().any(|a| {
                self.expr_may_emit_stmts_or_assign(&a.expr)
                    || (a.pass_mode == VirPassMode::ByRef
                        && self
                            .as_borrowable_place(&a.expr, true)
                            .ok()
                            .flatten()
                            .is_none())
            }),
            _ => true,
        }
    }

    /// Lower `expr` directly into `dest`. Returns `Ok(true)` iff `expr` unconditionally diverged.
    fn lower_expr_to_dest(
        &mut self,
        expr: &VirExpr,
        dest: &Dest,
        indent: usize,
    ) -> Result<bool, C11CodegenError> {
        match expr {
            VirExpr::Return(val) => {
                let _ = self.lower_expr_to_dest(val, &Dest::Return, indent)?;
                Ok(true)
            }
            VirExpr::Block { stmts, tail } => {
                self.push_line(indent, "{");
                let diverged =
                    self.lower_block_contents(stmts, tail.as_deref(), dest, indent + 1)?;
                self.push_line(indent, "}");
                Ok(diverged)
            }
            VirExpr::If {
                cond,
                then_branch,
                else_branch,
            } => self.lower_if_to_dest(cond, then_branch, else_branch.as_deref(), dest, indent),
            VirExpr::Match { scrutinee, arms } => {
                self.lower_match_to_dest(scrutinee, arms, dest, indent)
            }
            other => match self.lower_expr_to_val(other, indent)? {
                LoweredVal::Diverged => Ok(true),
                LoweredVal::Expr(val) => {
                    self.emit_dest_write(dest, &val, indent);
                    Ok(false)
                }
            },
        }
    }

    fn emit_dest_write(&mut self, dest: &Dest, val_expr: &str, indent: usize) {
        match dest {
            Dest::Return => self.push_line(indent, format!("return {val_expr};")),
            Dest::Assign(target) => self.push_line(indent, format!("{target} = {val_expr};")),
            Dest::Discard => self.push_line(indent, format!("(void)({val_expr});")),
        }
    }

    fn lower_block_contents(
        &mut self,
        stmts: &[VirStmt],
        tail: Option<&VirExpr>,
        dest: &Dest,
        indent: usize,
    ) -> Result<bool, C11CodegenError> {
        self.scopes.push(BTreeMap::new());
        let mut diverged = false;

        for (idx, stmt) in stmts.iter().enumerate() {
            let rest_stmts = &stmts[idx + 1..];
            match stmt {
                VirStmt::Let {
                    name,
                    mutable,
                    ty,
                    value,
                } => {
                    if name == "_" {
                        if self.lower_expr_to_dest(value, &Dest::Discard, indent)? {
                            diverged = true;
                            break;
                        }
                        continue;
                    }

                    let val_inferred = self.infer_expr_ty(value)?;
                    if matches!(val_inferred, ExprTy::Never) {
                        let _ = self.lower_expr_to_dest(value, &Dest::Discard, indent)?;
                        diverged = true;
                        break;
                    }

                    let norm_ty = normalize_vir_type(ty);
                    let c_ty = self.ctx.c_type(&norm_ty)?;
                    let c_name = self.alloc_local_name(name);

                    if matches!(
                        value,
                        VirExpr::If { .. } | VirExpr::Match { .. } | VirExpr::Block { .. }
                    ) {
                        if expr_is_or_has_guarded_match(value) {
                            let zero = self.ctx.zero_init_expr(&norm_ty)?;
                            self.push_line(indent, format!("{c_ty} {c_name} = {zero};"));
                        } else {
                            self.push_line(indent, format!("{c_ty} {c_name};"));
                        }
                        if self.lower_expr_to_dest(value, &Dest::Assign(c_name.clone()), indent)? {
                            diverged = true;
                            break;
                        }
                    } else {
                        match self.lower_expr_to_val(value, indent)? {
                            LoweredVal::Diverged => {
                                diverged = true;
                                break;
                            }
                            LoweredVal::Expr(val_str) => {
                                let const_kw = if *mutable { "" } else { "const " };
                                self.push_line(
                                    indent,
                                    format!("{const_kw}{c_ty} {c_name} = {val_str};"),
                                );
                            }
                        }
                    }

                    self.scopes.last_mut().expect("scope frame").insert(
                        name.clone(),
                        VarBinding {
                            c_name: c_name.clone(),
                            ty: norm_ty,
                            is_ptr: false,
                            mutable: *mutable,
                        },
                    );

                    if !stmts_and_tail_read_var(rest_stmts, tail, name) {
                        self.push_line(indent, format!("(void){c_name};"));
                    }
                }
                VirStmt::Assign { target, value } => {
                    let binding = self.lookup_var(target)?;
                    if self.lower_expr_to_dest(value, &Dest::Assign(binding.c_name), indent)? {
                        diverged = true;
                        break;
                    }
                }
                VirStmt::Expr(e) => {
                    if self.lower_expr_to_dest(e, &Dest::Discard, indent)? {
                        diverged = true;
                        break;
                    }
                }
                other => {
                    self.scopes.pop();
                    return Err(C11CodegenError::InternalInvariant {
                        detail: format!("unexpected unvalidated stmt {other:?}"),
                    });
                }
            }
        }

        if !diverged {
            if let Some(tail_expr) = tail {
                diverged = self.lower_expr_to_dest(tail_expr, dest, indent)?;
            } else {
                match dest {
                    Dest::Discard => {}
                    Dest::Return | Dest::Assign(_) => {
                        let unit = self.ctx.unit_lit_expr()?;
                        self.emit_dest_write(dest, &unit, indent);
                    }
                }
            }
        }

        self.scopes.pop();
        Ok(diverged)
    }

    fn lower_if_to_dest(
        &mut self,
        cond: &VirExpr,
        then_branch: &VirExpr,
        else_branch: Option<&VirExpr>,
        dest: &Dest,
        indent: usize,
    ) -> Result<bool, C11CodegenError> {
        let cond_val = match self.lower_expr_to_val(cond, indent)? {
            LoweredVal::Diverged => return Ok(true),
            LoweredVal::Expr(c) => c,
        };

        let Some(eb) = else_branch else {
            self.push_line(indent, format!("if ({cond_val}) {{"));
            let _ = self.lower_branch_body(then_branch, &Dest::Discard, indent + 1)?;
            self.push_line(indent, "}");
            match dest {
                Dest::Discard => {}
                Dest::Return | Dest::Assign(_) => {
                    let unit = self.ctx.unit_lit_expr()?;
                    self.emit_dest_write(dest, &unit, indent);
                }
            }
            return Ok(false);
        };

        self.push_line(indent, format!("if ({cond_val}) {{"));
        let then_div = self.lower_branch_body(then_branch, dest, indent + 1)?;
        let else_div = self.lower_else_chain(eb, dest, indent)?;
        Ok(then_div && else_div)
    }

    fn lower_else_chain(
        &mut self,
        else_expr: &VirExpr,
        dest: &Dest,
        indent: usize,
    ) -> Result<bool, C11CodegenError> {
        if let VirExpr::If {
            cond: next_cond,
            then_branch: next_then,
            else_branch: Some(next_else),
        } = else_expr
        {
            // Speculatively lower `next_cond` into a temporary buffer; flatten to `} else if (...) {`
            // ONLY when `next_cond` emits zero hoisted statements!
            let saved_lines = std::mem::take(&mut self.lines);
            let cond_res = self.lower_expr_to_val(next_cond, indent + 1)?;
            let cond_stmts = std::mem::replace(&mut self.lines, saved_lines);

            if cond_stmts.is_empty()
                && let LoweredVal::Expr(c_val) = cond_res
            {
                self.push_line(indent, format!("}} else if ({c_val}) {{"));
                let then_div = self.lower_branch_body(next_then, dest, indent + 1)?;
                let else_div = self.lower_else_chain(next_else, dest, indent)?;
                return Ok(then_div && else_div);
            }

            // `next_cond` emitted statements (or diverged): preserve evaluation inside `else { ... }`.
            self.push_line(indent, "} else {");
            self.lines.extend(cond_stmts);
            let inner_div = match cond_res {
                LoweredVal::Diverged => true,
                LoweredVal::Expr(c_val) => {
                    self.push_line(indent + 1, format!("if ({c_val}) {{"));
                    let td = self.lower_branch_body(next_then, dest, indent + 2)?;
                    let ed = self.lower_else_chain(next_else, dest, indent + 1)?;
                    td && ed
                }
            };
            self.push_line(indent, "}");
            return Ok(inner_div);
        }

        self.push_line(indent, "} else {");
        let else_div = self.lower_branch_body(else_expr, dest, indent + 1)?;
        self.push_line(indent, "}");
        Ok(else_div)
    }

    fn lower_branch_body(
        &mut self,
        branch: &VirExpr,
        dest: &Dest,
        indent: usize,
    ) -> Result<bool, C11CodegenError> {
        match branch {
            VirExpr::Block { stmts, tail } => {
                self.lower_block_contents(stmts, tail.as_deref(), dest, indent)
            }
            other => self.lower_expr_to_dest(other, dest, indent),
        }
    }

    fn lower_match_to_dest(
        &mut self,
        scrutinee: &VirExpr,
        arms: &[vouch_vir::VirMatchArm],
        dest: &Dest,
        indent: usize,
    ) -> Result<bool, C11CodegenError> {
        let scrut_inferred = self.infer_expr_ty(scrutinee)?;
        let ExprTy::Known(scrut_ty) = scrut_inferred else {
            let _ = self.lower_expr_to_dest(scrutinee, &Dest::Discard, indent)?;
            return Ok(true);
        };

        // Evaluate scrutinee once (zero-copy borrow when immutable place).
        let (scrut_path, owned_scrut_var) =
            if let Some(place) = self.as_borrowable_place(scrutinee, false)? {
                if place.is_direct_ptr {
                    (ScrutPath::from_ptr(&place.ptr_expr), None)
                } else if matches!(scrutinee, VirExpr::Var(_)) {
                    (ScrutPath::from_val(&place.val_expr), None)
                } else {
                    let c_ty = self.ctx.c_type(&scrut_ty)?;
                    let tmp = self.alloc_tmp();
                    self.push_line(indent, format!("const {c_ty} *{tmp} = {};", place.ptr_expr));
                    (ScrutPath::from_ptr(&tmp), Some(tmp))
                }
            } else {
                let val = match self.lower_expr_to_val(scrutinee, indent)? {
                    LoweredVal::Diverged => return Ok(true),
                    LoweredVal::Expr(v) => v,
                };
                if matches!(
                    scrutinee,
                    VirExpr::If { .. } | VirExpr::Match { .. } | VirExpr::Block { .. }
                ) {
                    // Already materialized into a dedicated fresh temp variable.
                    (ScrutPath::from_val(&val), Some(val))
                } else {
                    let c_ty = self.ctx.c_type(&scrut_ty)?;
                    let tmp = self.alloc_tmp();
                    self.push_line(indent, format!("const {c_ty} {tmp} = {val};"));
                    (ScrutPath::from_val(&tmp), Some(tmp))
                }
            };

        if let Some(tmp_var) = &owned_scrut_var {
            let any_arm_inspects = arms
                .iter()
                .any(|arm| pattern_inspects_scrutinee(&arm.pattern));
            if !any_arm_inspects {
                self.push_line(indent, format!("(void){tmp_var};"));
            }
        }

        let match_result_ty = self.infer_expr_ty(&VirExpr::Match {
            scrutinee: Box::new(scrutinee.clone()),
            arms: arms.to_vec(),
        })?;
        let fallback_zero_ty = match dest {
            Dest::Return => Some(self.func.ret_ty.clone()),
            Dest::Assign(_) => match match_result_ty {
                ExprTy::Known(t) => Some(t),
                ExprTy::Never => None,
            },
            Dest::Discard => None,
        };

        if arms.is_empty() {
            self.emit_trap_fallback(dest, fallback_zero_ty.as_ref(), indent)?;
            return Ok(matches!(dest, Dest::Return));
        }

        let has_guards = arms.iter().any(|a| a.guard.is_some());

        if has_guards {
            return self.lower_guarded_match(
                &scrut_path,
                &scrut_ty,
                arms,
                dest,
                fallback_zero_ty.as_ref(),
                indent,
            );
        }

        // Fast path for 2-arm exhaustive `Option<T>` (`None` + `Some(irrefutable)`).
        if matches!(scrut_ty, VirType::Option(_)) && arms.len() >= 2 {
            let none_then_some = matches!(arms[0].pattern, VirPattern::OptionNone)
                && matches!(&arms[1].pattern, VirPattern::OptionSome(inner) if pattern_is_irrefutable(inner));
            let some_then_none = matches!(&arms[0].pattern, VirPattern::OptionSome(inner) if pattern_is_irrefutable(inner))
                && matches!(arms[1].pattern, VirPattern::OptionNone);

            if none_then_some || some_then_none {
                let is_some_expr = scrut_path.member("is_some").val_expr;
                if none_then_some {
                    self.push_line(indent, format!("if (!({is_some_expr})) {{"));
                    let d0 = self.lower_match_arm_body(
                        &arms[0].pattern,
                        None,
                        &arms[0].body,
                        &scrut_path,
                        &scrut_ty,
                        dest,
                        indent + 1,
                    )?;
                    self.push_line(indent, "} else {");
                    let d1 = self.lower_match_arm_body(
                        &arms[1].pattern,
                        None,
                        &arms[1].body,
                        &scrut_path,
                        &scrut_ty,
                        dest,
                        indent + 1,
                    )?;
                    self.push_line(indent, "}");
                    return Ok(d0 && d1);
                } else {
                    self.push_line(indent, format!("if ({is_some_expr}) {{"));
                    let d0 = self.lower_match_arm_body(
                        &arms[0].pattern,
                        None,
                        &arms[0].body,
                        &scrut_path,
                        &scrut_ty,
                        dest,
                        indent + 1,
                    )?;
                    self.push_line(indent, "} else {");
                    let d1 = self.lower_match_arm_body(
                        &arms[1].pattern,
                        None,
                        &arms[1].body,
                        &scrut_path,
                        &scrut_ty,
                        dest,
                        indent + 1,
                    )?;
                    self.push_line(indent, "}");
                    return Ok(d0 && d1);
                }
            }
        }

        // General unguarded `if / else if / else` lowering.
        let mut all_diverged = true;
        let mut closed_with_irrefutable = false;
        let mut emitted_if = false;

        for arm in arms {
            let cond_parts = self.build_pattern_conds(&arm.pattern, &scrut_path, &scrut_ty)?;
            if cond_parts.is_empty() {
                // Irrefutable arm: unconditionally matches and ends the chain.
                if emitted_if {
                    self.push_line(indent, "} else {");
                } else {
                    self.push_line(indent, "{");
                }
                let d = self.lower_match_arm_body(
                    &arm.pattern,
                    None,
                    &arm.body,
                    &scrut_path,
                    &scrut_ty,
                    dest,
                    indent + 1,
                )?;
                self.push_line(indent, "}");
                all_diverged &= d;
                closed_with_irrefutable = true;
                break;
            }

            let cond_str = format_conjunction(&cond_parts);
            if !emitted_if {
                self.push_line(indent, format!("if ({cond_str}) {{"));
                emitted_if = true;
            } else {
                self.push_line(indent, format!("}} else if ({cond_str}) {{"));
            }
            let d = self.lower_match_arm_body(
                &arm.pattern,
                None,
                &arm.body,
                &scrut_path,
                &scrut_ty,
                dest,
                indent + 1,
            )?;
            all_diverged &= d;
        }

        if !closed_with_irrefutable {
            self.push_line(indent, "} else {");
            self.emit_trap_fallback(dest, fallback_zero_ty.as_ref(), indent + 1)?;
            self.push_line(indent, "}");
            if !matches!(dest, Dest::Return) {
                all_diverged = false;
            }
        }

        Ok(all_diverged)
    }

    fn lower_guarded_match(
        &mut self,
        scrut_path: &ScrutPath,
        scrut_ty: &VirType,
        arms: &[vouch_vir::VirMatchArm],
        dest: &Dest,
        fallback_zero_ty: Option<&VirType>,
        indent: usize,
    ) -> Result<bool, C11CodegenError> {
        // Under `Dest::Return`, every matching arm unconditionally executes `return`, so no
        // fallthrough flag `_vouch_mN` is needed and `-Wreturn-type` sees zero unreachable fallthrough.
        if matches!(dest, Dest::Return) {
            let mut closed_with_irrefutable = false;
            for arm in arms {
                let cond_parts = self.build_pattern_conds(&arm.pattern, scrut_path, scrut_ty)?;
                let is_unguarded_irref = cond_parts.is_empty() && arm.guard.is_none();
                if is_unguarded_irref {
                    self.push_line(indent, "{");
                    let _ = self.lower_match_arm_body(
                        &arm.pattern,
                        None,
                        &arm.body,
                        scrut_path,
                        scrut_ty,
                        dest,
                        indent + 1,
                    )?;
                    self.push_line(indent, "}");
                    closed_with_irrefutable = true;
                    break;
                }
                if cond_parts.is_empty() {
                    self.push_line(indent, "{");
                } else {
                    self.push_line(
                        indent,
                        format!("if ({}) {{", format_conjunction(&cond_parts)),
                    );
                }
                self.lower_guarded_arm_inner(
                    &arm.pattern,
                    arm.guard.as_ref(),
                    &arm.body,
                    scrut_path,
                    scrut_ty,
                    dest,
                    None,
                    indent + 1,
                )?;
                self.push_line(indent, "}");
            }
            if !closed_with_irrefutable {
                self.emit_trap_fallback(dest, fallback_zero_ty, indent)?;
            }
            return Ok(true);
        }

        // General guarded match under `Dest::Assign` / `Dest::Discard` using `bool _vouch_mN = false;`.
        if arms
            .first()
            .is_some_and(|a| a.guard.is_none() && pattern_is_irrefutable(&a.pattern))
        {
            self.push_line(indent, "{");
            let d = self.lower_match_arm_body(
                &arms[0].pattern,
                None,
                &arms[0].body,
                scrut_path,
                scrut_ty,
                dest,
                indent + 1,
            )?;
            self.push_line(indent, "}");
            return Ok(d);
        }

        let flag = self.alloc_match_flag();
        self.push_line(indent, format!("bool {flag} = false;"));
        let mut closed_with_irrefutable = false;

        for (idx, arm) in arms.iter().enumerate() {
            let cond_parts = self.build_pattern_conds(&arm.pattern, scrut_path, scrut_ty)?;
            let is_unguarded_irref = cond_parts.is_empty() && arm.guard.is_none();

            if idx > 0 {
                self.push_line(indent, format!("if (!{flag}) {{"));
            }
            let inner_indent = if idx > 0 { indent + 1 } else { indent };

            if cond_parts.is_empty() {
                if idx == 0 {
                    self.push_line(inner_indent, "{");
                }
            } else {
                self.push_line(
                    inner_indent,
                    format!("if ({}) {{", format_conjunction(&cond_parts)),
                );
            }
            let body_indent = if !cond_parts.is_empty() || idx == 0 {
                inner_indent + 1
            } else {
                inner_indent
            };

            self.lower_guarded_arm_inner(
                &arm.pattern,
                arm.guard.as_ref(),
                &arm.body,
                scrut_path,
                scrut_ty,
                dest,
                Some(&flag),
                body_indent,
            )?;

            if !cond_parts.is_empty() || idx == 0 {
                self.push_line(inner_indent, "}");
            }
            if idx > 0 {
                self.push_line(indent, "}");
            }

            if is_unguarded_irref {
                closed_with_irrefutable = true;
                break;
            }
        }

        if !closed_with_irrefutable {
            self.push_line(indent, format!("if (!{flag}) {{"));
            self.emit_trap_fallback(dest, fallback_zero_ty, indent + 1)?;
            self.push_line(indent, "}");
        }

        Ok(false)
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_guarded_arm_inner(
        &mut self,
        pat: &VirPattern,
        guard: Option<&VirExpr>,
        body: &VirExpr,
        scrut_path: &ScrutPath,
        scrut_ty: &VirType,
        dest: &Dest,
        match_flag: Option<&str>,
        indent: usize,
    ) -> Result<(), C11CodegenError> {
        self.scopes.push(BTreeMap::new());
        self.emit_pattern_bindings(pat, scrut_path, scrut_ty, guard, body, indent)?;

        if let Some(g) = guard {
            match self.lower_expr_to_val(g, indent)? {
                LoweredVal::Diverged => {}
                LoweredVal::Expr(g_val) => {
                    self.push_line(indent, format!("if ({g_val}) {{"));
                    if let Some(flag) = match_flag {
                        self.push_line(indent + 1, format!("{flag} = true;"));
                    }
                    let _ = self.lower_branch_body(body, dest, indent + 1)?;
                    self.push_line(indent, "}");
                }
            }
        } else {
            if let Some(flag) = match_flag {
                self.push_line(indent, format!("{flag} = true;"));
            }
            let _ = self.lower_branch_body(body, dest, indent)?;
        }

        self.scopes.pop();
        Ok(())
    }

    #[allow(clippy::too_many_arguments)]
    fn lower_match_arm_body(
        &mut self,
        pat: &VirPattern,
        guard: Option<&VirExpr>,
        body: &VirExpr,
        scrut_path: &ScrutPath,
        scrut_ty: &VirType,
        dest: &Dest,
        indent: usize,
    ) -> Result<bool, C11CodegenError> {
        self.scopes.push(BTreeMap::new());
        self.emit_pattern_bindings(pat, scrut_path, scrut_ty, guard, body, indent)?;
        let diverged = self.lower_branch_body(body, dest, indent)?;
        self.scopes.pop();
        Ok(diverged)
    }

    fn emit_trap_fallback(
        &mut self,
        dest: &Dest,
        zero_ty: Option<&VirType>,
        indent: usize,
    ) -> Result<(), C11CodegenError> {
        self.push_line(indent, "VOUCH_C11_TRAP();");
        match dest {
            Dest::Return => {
                let z = self
                    .ctx
                    .zero_init_expr(zero_ty.unwrap_or(&self.func.ret_ty))?;
                self.push_line(indent, format!("return {z};"));
            }
            Dest::Assign(target) => {
                if let Some(ty) = zero_ty {
                    let z = self.ctx.zero_init_expr(ty)?;
                    self.push_line(indent, format!("{target} = {z};"));
                }
            }
            Dest::Discard => {}
        }
        Ok(())
    }

    fn build_pattern_conds(
        &self,
        pat: &VirPattern,
        path: &ScrutPath,
        scrut_ty: &VirType,
    ) -> Result<Vec<String>, C11CodegenError> {
        let mut conds = Vec::new();
        self.collect_pattern_conds(pat, path, scrut_ty, &mut conds)?;
        Ok(conds)
    }

    fn collect_pattern_conds(
        &self,
        pat: &VirPattern,
        path: &ScrutPath,
        scrut_ty: &VirType,
        out: &mut Vec<String>,
    ) -> Result<(), C11CodegenError> {
        match pat {
            VirPattern::Wildcard | VirPattern::Bind(_) => Ok(()),
            VirPattern::BoolLit(b) => {
                let lit = if *b { "true" } else { "false" };
                out.push(format!("{} == {lit}", path.val_expr));
                Ok(())
            }
            VirPattern::U64Lit(u) => {
                out.push(format!("{} == UINT64_C({u})", path.val_expr));
                Ok(())
            }
            VirPattern::Tuple(pats) => {
                if pats.is_empty() {
                    return Ok(());
                }
                let VirType::Tuple(elem_tys) = scrut_ty else {
                    return Err(C11CodegenError::InternalInvariant {
                        detail: format!("tuple pattern against non-tuple {scrut_ty:?}"),
                    });
                };
                for (idx, (p, t)) in pats.iter().zip(elem_tys).enumerate() {
                    let sub = path.member(&format!("f{idx}"));
                    self.collect_pattern_conds(p, &sub, t, out)?;
                }
                Ok(())
            }
            VirPattern::OptionNone => {
                let is_some = path.member("is_some").val_expr;
                out.push(format!("!{is_some}"));
                Ok(())
            }
            VirPattern::OptionSome(inner_pat) => {
                let VirType::Option(inner_ty) = scrut_ty else {
                    return Err(C11CodegenError::InternalInvariant {
                        detail: format!("OptionSome pattern against non-Option {scrut_ty:?}"),
                    });
                };
                // Short-circuit: outer `is_some` MUST precede any inner check on `.value`.
                let is_some = path.member("is_some").val_expr;
                out.push(is_some);
                let val_path = path.member("value");
                self.collect_pattern_conds(inner_pat, &val_path, inner_ty, out)
            }
            VirPattern::EnumVariant {
                enum_name,
                variant_name,
                payload,
            } => {
                let eid = self.ctx.catalog.enum_id(enum_name).ok_or_else(|| {
                    C11CodegenError::UnknownTypeDecl {
                        kind: "enum",
                        name: enum_name.clone(),
                    }
                })?;
                let edecl = self
                    .ctx
                    .module
                    .find_enum(enum_name)
                    .expect("validated enum");
                let einfo = &self.ctx.layout.enums[&eid];
                let vidx = edecl
                    .variants
                    .iter()
                    .position(|(vn, _)| vn == variant_name)
                    .expect("validated variant");
                let tag_const = &einfo.tag_consts[vidx];
                let tag_expr = path.member("tag").val_expr;
                // Short-circuit: tag check MUST precede any union `.data.<mem>` read.
                out.push(format!("{tag_expr} == {tag_const}"));

                if let (Some(ppat), Some(pty)) = (payload, &edecl.variants[vidx].1) {
                    let mem = einfo.union_members[vidx]
                        .as_deref()
                        .expect("payload union member");
                    let payload_path = path.member("data").member(mem);
                    self.collect_pattern_conds(ppat, &payload_path, pty, out)?;
                }
                Ok(())
            }
            other => Err(C11CodegenError::InternalInvariant {
                detail: format!("unexpected unvalidated pattern {other:?}"),
            }),
        }
    }

    fn emit_pattern_bindings(
        &mut self,
        pat: &VirPattern,
        path: &ScrutPath,
        scrut_ty: &VirType,
        guard: Option<&VirExpr>,
        body: &VirExpr,
        indent: usize,
    ) -> Result<(), C11CodegenError> {
        match pat {
            VirPattern::Wildcard
            | VirPattern::BoolLit(_)
            | VirPattern::U64Lit(_)
            | VirPattern::OptionNone => Ok(()),
            VirPattern::Bind(name) => {
                if name == "_" {
                    return Ok(());
                }
                let norm_ty = normalize_vir_type(scrut_ty);
                let c_ty = self.ctx.c_type(&norm_ty)?;
                let c_local = self.alloc_local_name(name);
                let is_ptr = !norm_ty.is_copy_scalar();
                if is_ptr {
                    self.push_line(
                        indent,
                        format!("const {c_ty} *{c_local} = {};", path.ptr_expr),
                    );
                } else {
                    self.push_line(
                        indent,
                        format!("const {c_ty} {c_local} = {};", path.val_expr),
                    );
                }
                self.scopes.last_mut().expect("arm scope").insert(
                    name.clone(),
                    VarBinding {
                        c_name: c_local.clone(),
                        ty: norm_ty,
                        is_ptr,
                        mutable: false,
                    },
                );
                let used =
                    guard.is_some_and(|g| expr_reads_var(g, name)) || expr_reads_var(body, name);
                if !used {
                    self.push_line(indent, format!("(void){c_local};"));
                }
                Ok(())
            }
            VirPattern::Tuple(pats) => {
                if pats.is_empty() {
                    return Ok(());
                }
                let VirType::Tuple(elem_tys) = scrut_ty else {
                    return Err(C11CodegenError::InternalInvariant {
                        detail: format!("tuple pattern bind against {scrut_ty:?}"),
                    });
                };
                for (idx, (p, t)) in pats.iter().zip(elem_tys).enumerate() {
                    let sub = path.member(&format!("f{idx}"));
                    self.emit_pattern_bindings(p, &sub, t, guard, body, indent)?;
                }
                Ok(())
            }
            VirPattern::OptionSome(inner_pat) => {
                let VirType::Option(inner_ty) = scrut_ty else {
                    return Err(C11CodegenError::InternalInvariant {
                        detail: format!("OptionSome bind against {scrut_ty:?}"),
                    });
                };
                let val_path = path.member("value");
                self.emit_pattern_bindings(inner_pat, &val_path, inner_ty, guard, body, indent)
            }
            VirPattern::EnumVariant {
                enum_name,
                variant_name,
                payload,
            } => {
                if let Some(ppat) = payload {
                    let eid = self.ctx.catalog.enum_id(enum_name).expect("validated enum");
                    let edecl = self
                        .ctx
                        .module
                        .find_enum(enum_name)
                        .expect("validated enum");
                    let einfo = &self.ctx.layout.enums[&eid];
                    let vidx = edecl
                        .variants
                        .iter()
                        .position(|(vn, _)| vn == variant_name)
                        .expect("validated variant");
                    let pty = edecl.variants[vidx].1.as_ref().expect("payload type");
                    let mem = einfo.union_members[vidx]
                        .as_deref()
                        .expect("payload union member");
                    let payload_path = path.member("data").member(mem);
                    self.emit_pattern_bindings(ppat, &payload_path, pty, guard, body, indent)?;
                }
                Ok(())
            }
            other => Err(C11CodegenError::InternalInvariant {
                detail: format!("unexpected pattern {other:?}"),
            }),
        }
    }

    /// Lower `expr` into a pure C11 value expression, hoisting any required statements
    /// into `self.lines` at `indent`.
    fn lower_expr_to_val(
        &mut self,
        expr: &VirExpr,
        indent: usize,
    ) -> Result<LoweredVal, C11CodegenError> {
        match expr {
            VirExpr::Unit => Ok(LoweredVal::Expr(self.ctx.unit_lit_expr()?)),
            VirExpr::BoolLit(b) => Ok(LoweredVal::Expr(
                if *b { "true" } else { "false" }.to_string(),
            )),
            VirExpr::U64Lit(u) => Ok(LoweredVal::Expr(format!("UINT64_C({u})"))),
            VirExpr::Var(name) => {
                let b = self.lookup_var(name)?;
                if b.is_ptr {
                    Ok(LoweredVal::Expr(format!("(*{})", b.c_name)))
                } else {
                    Ok(LoweredVal::Expr(b.c_name))
                }
            }
            VirExpr::Unary {
                op: VirUnaryOp::Not,
                expr: inner,
                ..
            } => match self.lower_expr_to_val(inner, indent)? {
                LoweredVal::Diverged => Ok(LoweredVal::Diverged),
                LoweredVal::Expr(v) => Ok(LoweredVal::Expr(format!("(bool)(!({v}))"))),
            },
            VirExpr::Binary {
                op,
                operand_ty,
                lhs,
                rhs,
            } => self.lower_binary_to_val(*op, operand_ty, lhs, rhs, indent),
            VirExpr::TupleLit(items) => {
                if items.is_empty() {
                    return Ok(LoweredVal::Expr(self.ctx.unit_lit_expr()?));
                }
                let ExprTy::Known(tuple_ty) = self.infer_expr_ty(expr)? else {
                    for item in items {
                        if matches!(self.lower_expr_to_val(item, indent)?, LoweredVal::Diverged) {
                            return Ok(LoweredVal::Diverged);
                        }
                    }
                    return Ok(LoweredVal::Diverged);
                };
                let vals = match self.lower_ordered_expr_list(items, indent)? {
                    Some(vs) => vs,
                    None => return Ok(LoweredVal::Diverged),
                };
                let c_ty = self.ctx.c_type(&tuple_ty)?;
                let fields: Vec<String> = vals
                    .iter()
                    .enumerate()
                    .map(|(i, v)| format!(".f{i} = {v}"))
                    .collect();
                Ok(LoweredVal::Expr(format!(
                    "(({c_ty}){{ {} }})",
                    fields.join(", ")
                )))
            }
            VirExpr::TupleProj { tuple, index } => {
                if let Some(place) = self.as_borrowable_place(tuple, true)? {
                    if place.is_direct_ptr {
                        return Ok(LoweredVal::Expr(format!("{}->f{index}", place.ptr_expr)));
                    }
                    return Ok(LoweredVal::Expr(format!("{}.f{index}", place.val_expr)));
                }
                match self.lower_expr_to_val(tuple, indent)? {
                    LoweredVal::Diverged => Ok(LoweredVal::Diverged),
                    LoweredVal::Expr(v) => Ok(LoweredVal::Expr(format!("({v}).f{index}"))),
                }
            }
            VirExpr::OptionSome(inner) => {
                let inner_ty = self.infer_expr_ty(inner)?;
                let val = match self.lower_expr_to_val(inner, indent)? {
                    LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
                    LoweredVal::Expr(v) => v,
                };
                let ExprTy::Known(t) = inner_ty else {
                    return Ok(LoweredVal::Diverged);
                };
                let opt_ty = VirType::Option(Box::new(t));
                let c_ty = self.ctx.c_type(&opt_ty)?;
                Ok(LoweredVal::Expr(format!(
                    "(({c_ty}){{ .is_some = true, .value = {val} }})"
                )))
            }
            VirExpr::OptionNone { elem_ty } => {
                let norm_elem = normalize_vir_type(elem_ty);
                let opt_ty = VirType::Option(Box::new(norm_elem.clone()));
                let c_ty = self.ctx.c_type(&opt_ty)?;
                let zero = self.ctx.zero_init_brace(&norm_elem)?;
                Ok(LoweredVal::Expr(format!(
                    "(({c_ty}){{ .is_some = false, .value = {zero} }})"
                )))
            }
            VirExpr::StructLit {
                struct_name,
                fields,
            } => {
                let sid = self.ctx.catalog.struct_id(struct_name).expect("struct");
                let sdecl = self.ctx.module.find_struct(struct_name).expect("struct");
                let sinfo = &self.ctx.layout.structs[&sid];
                let c_ty = self.ctx.c_type(&VirType::Struct(struct_name.clone()))?;

                if sdecl.fields.is_empty() {
                    return Ok(LoweredVal::Expr(format!(
                        "(({c_ty}){{ ._empty = (uint8_t)0u }})"
                    )));
                }

                // Evaluate field expressions in source order with snapshot protection.
                let raw_exprs: Vec<&VirExpr> = fields.iter().map(|(_, e)| e).collect();
                let vals = match self.lower_ordered_expr_refs(&raw_exprs, indent)? {
                    Some(vs) => vs,
                    None => return Ok(LoweredVal::Diverged),
                };
                let by_name: BTreeMap<&str, &str> = fields
                    .iter()
                    .zip(&vals)
                    .map(|((n, _), v)| (n.as_str(), v.as_str()))
                    .collect();

                let mut inits = Vec::with_capacity(sdecl.fields.len());
                for ((fname, _), c_fname) in sdecl.fields.iter().zip(&sinfo.c_fields) {
                    let v = by_name[fname.as_str()];
                    inits.push(format!(".{c_fname} = {v}"));
                }
                Ok(LoweredVal::Expr(format!(
                    "(({c_ty}){{ {} }})",
                    inits.join(", ")
                )))
            }
            VirExpr::FieldAccess { base, field } => {
                if let Some(place) = self.as_borrowable_place(base, true)?
                    && let VirType::Struct(sname) = &place.ty
                {
                    let (c_field, _) = self.resolve_struct_field(sname, field)?;
                    if place.is_direct_ptr {
                        return Ok(LoweredVal::Expr(format!("{}->{c_field}", place.ptr_expr)));
                    }
                    return Ok(LoweredVal::Expr(format!("{}.{c_field}", place.val_expr)));
                }
                let base_ty = self.infer_expr_ty(base)?;
                let base_val = match self.lower_expr_to_val(base, indent)? {
                    LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
                    LoweredVal::Expr(v) => v,
                };
                let ExprTy::Known(VirType::Struct(sname)) = base_ty else {
                    return Ok(LoweredVal::Diverged);
                };
                let (c_field, _) = self.resolve_struct_field(&sname, field)?;
                Ok(LoweredVal::Expr(format!("({base_val}).{c_field}")))
            }
            VirExpr::EnumVariant {
                enum_name,
                variant_name,
                payload,
            } => {
                let eid = self.ctx.catalog.enum_id(enum_name).expect("enum");
                let edecl = self.ctx.module.find_enum(enum_name).expect("enum");
                let einfo = &self.ctx.layout.enums[&eid];
                let c_ty = self.ctx.c_type(&VirType::Enum(enum_name.clone()))?;
                let vidx = edecl
                    .variants
                    .iter()
                    .position(|(vn, _)| vn == variant_name)
                    .expect("variant");
                let tag_const = &einfo.tag_consts[vidx];

                if !einfo.has_payload {
                    return Ok(LoweredVal::Expr(format!(
                        "(({c_ty}){{ .tag = {tag_const} }})"
                    )));
                }
                match payload {
                    Some(pexpr) => {
                        let pval = match self.lower_expr_to_val(pexpr, indent)? {
                            LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
                            LoweredVal::Expr(v) => v,
                        };
                        let mem = einfo.union_members[vidx]
                            .as_deref()
                            .expect("payload union member");
                        Ok(LoweredVal::Expr(format!(
                            "(({c_ty}){{ .tag = {tag_const}, .data = {{ .{mem} = {pval} }} }})"
                        )))
                    }
                    None => {
                        let (first_idx, first_pty) = edecl
                            .variants
                            .iter()
                            .enumerate()
                            .find_map(|(i, (_, p))| p.as_ref().map(|t| (i, t)))
                            .expect("has_payload guarantees payload variant");
                        let first_mem = einfo.union_members[first_idx]
                            .as_deref()
                            .expect("payload union member");
                        let zero = self.ctx.zero_init_brace(first_pty)?;
                        Ok(LoweredVal::Expr(format!(
                            "(({c_ty}){{ .tag = {tag_const}, .data = {{ .{first_mem} = {zero} }} }})"
                        )))
                    }
                }
            }
            VirExpr::Call { callee, args } => {
                // If any argument unconditionally diverges, evaluate earlier arguments for
                // side-effects/traps with `Dest::Discard` and execute the diverging argument
                // without creating unused temporaries.
                if let Some(div_idx) = self.first_diverging_index(args.iter().map(|a| &a.expr))? {
                    for arg in &args[..=div_idx] {
                        if self.lower_expr_to_dest(&arg.expr, &Dest::Discard, indent)? {
                            break;
                        }
                    }
                    return Ok(LoweredVal::Diverged);
                }

                let callee_fn = self.ctx.fn_sigs[callee.as_str()];
                let callee_c = &self.ctx.fn_c_names[callee];
                let mut lowered_args = Vec::with_capacity(args.len());

                for (idx, (arg, param)) in args.iter().zip(&callee_fn.params).enumerate() {
                    let later_assign = args[idx + 1..]
                        .iter()
                        .any(|a| expr_contains_assign(&a.expr));
                    let later_stmts = args[idx + 1..]
                        .iter()
                        .any(|a| self.expr_may_emit_stmts_or_assign(&a.expr));

                    match param.mode {
                        VirPassMode::ByRef => {
                            let allow_mut = !later_assign;
                            if let Some(place) = self.as_borrowable_place(&arg.expr, allow_mut)? {
                                lowered_args.push(place.ptr_expr);
                            } else {
                                let val = match self.lower_expr_to_val(&arg.expr, indent)? {
                                    LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
                                    LoweredVal::Expr(v) => v,
                                };
                                let param_ty = normalize_vir_type(&param.ty);
                                let c_ty = self.ctx.c_type(&param_ty)?;
                                let tmp = self.alloc_tmp();
                                self.push_line(indent, format!("const {c_ty} {tmp} = {val};"));
                                lowered_args.push(format!("&{tmp}"));
                            }
                        }
                        VirPassMode::ByVal => {
                            let val = match self.lower_expr_to_val(&arg.expr, indent)? {
                                LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
                                LoweredVal::Expr(v) => v,
                            };
                            if (later_assign && self.expr_reads_any_mut_var(&arg.expr))
                                || (later_stmts && !self.expr_is_pure_immutable(&arg.expr))
                            {
                                let param_ty = normalize_vir_type(&param.ty);
                                let c_ty = self.ctx.c_type(&param_ty)?;
                                let tmp = self.alloc_tmp();
                                self.push_line(indent, format!("const {c_ty} {tmp} = {val};"));
                                lowered_args.push(tmp);
                            } else {
                                lowered_args.push(val);
                            }
                        }
                        _ => unreachable!("validated pass mode"),
                    }
                }

                Ok(LoweredVal::Expr(format!(
                    "{callee_c}({})",
                    lowered_args.join(", ")
                )))
            }
            VirExpr::CheckedCheck {
                inner_ty,
                pred_fn,
                expr: inner,
            } => {
                let norm_inner = normalize_vir_type(inner_ty);
                let helper = &self.ctx.checked_check_fns[&(norm_inner.clone(), pred_fn.clone())];
                let arg_str = if norm_inner.is_copy_scalar() {
                    match self.lower_expr_to_val(inner, indent)? {
                        LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
                        LoweredVal::Expr(v) => v,
                    }
                } else if let Some(place) = self.as_borrowable_place(inner, true)? {
                    place.ptr_expr
                } else {
                    let val = match self.lower_expr_to_val(inner, indent)? {
                        LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
                        LoweredVal::Expr(v) => v,
                    };
                    let c_ty = self.ctx.c_type(&norm_inner)?;
                    let tmp = self.alloc_tmp();
                    self.push_line(indent, format!("const {c_ty} {tmp} = {val};"));
                    format!("&{tmp}")
                };
                Ok(LoweredVal::Expr(format!("{}({arg_str})", helper.fn_name)))
            }
            VirExpr::CheckedFromProved {
                inner_ty,
                pred_fn,
                expr: inner,
            } => {
                let val = match self.lower_expr_to_val(inner, indent)? {
                    LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
                    LoweredVal::Expr(v) => v,
                };
                let checked_ty = VirType::Checked {
                    inner: Box::new(normalize_vir_type(inner_ty)),
                    pred_fn: pred_fn.clone(),
                };
                let c_ty = self.ctx.c_type(&checked_ty)?;
                Ok(LoweredVal::Expr(format!("(({c_ty}){{ .value = {val} }})")))
            }
            VirExpr::CheckedValue { expr: inner, .. } => {
                if let Some(place) = self.as_borrowable_place(inner, true)? {
                    if place.is_direct_ptr {
                        return Ok(LoweredVal::Expr(format!("{}->value", place.ptr_expr)));
                    }
                    return Ok(LoweredVal::Expr(format!("{}.value", place.val_expr)));
                }
                match self.lower_expr_to_val(inner, indent)? {
                    LoweredVal::Diverged => Ok(LoweredVal::Diverged),
                    LoweredVal::Expr(v) => Ok(LoweredVal::Expr(format!("({v}).value"))),
                }
            }
            VirExpr::Return(val) => {
                let _ = self.lower_expr_to_dest(val, &Dest::Return, indent)?;
                Ok(LoweredVal::Diverged)
            }
            VirExpr::If { .. } | VirExpr::Match { .. } | VirExpr::Block { .. } => {
                match self.infer_expr_ty(expr)? {
                    ExprTy::Never => {
                        let _ = self.lower_expr_to_dest(expr, &Dest::Discard, indent)?;
                        Ok(LoweredVal::Diverged)
                    }
                    ExprTy::Known(ty) => {
                        let tmp = self.alloc_tmp();
                        let c_ty = self.ctx.c_type(&ty)?;
                        if expr_is_or_has_guarded_match(expr) {
                            let zero = self.ctx.zero_init_expr(&ty)?;
                            self.push_line(indent, format!("{c_ty} {tmp} = {zero};"));
                        } else {
                            self.push_line(indent, format!("{c_ty} {tmp};"));
                        }
                        if self.lower_expr_to_dest(expr, &Dest::Assign(tmp.clone()), indent)? {
                            Ok(LoweredVal::Diverged)
                        } else {
                            Ok(LoweredVal::Expr(tmp))
                        }
                    }
                }
            }
            other => Err(C11CodegenError::InternalInvariant {
                detail: format!("unexpected unvalidated expr {other:?}"),
            }),
        }
    }

    fn lower_binary_to_val(
        &mut self,
        op: VirBinOp,
        operand_ty: &VirType,
        lhs: &VirExpr,
        rhs: &VirExpr,
        indent: usize,
    ) -> Result<LoweredVal, C11CodegenError> {
        let p_lo = &self.ctx.prefix.lower;

        // Short-circuit logical `&&` / `||`: NEVER hoist RHS statements before evaluating LHS!
        if matches!(op, VirBinOp::And | VirBinOp::Or) {
            let lhs_val = match self.lower_expr_to_val(lhs, indent)? {
                LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
                LoweredVal::Expr(v) => v,
            };

            let saved_lines = std::mem::take(&mut self.lines);
            let rhs_res = self.lower_expr_to_val(rhs, indent + 1)?;
            let rhs_stmts = std::mem::replace(&mut self.lines, saved_lines);

            if rhs_stmts.is_empty()
                && let LoweredVal::Expr(rhs_val) = rhs_res
            {
                let c_op = if op == VirBinOp::And { "&&" } else { "||" };
                return Ok(LoweredVal::Expr(format!(
                    "(bool)(({lhs_val}) {c_op} ({rhs_val}))"
                )));
            }

            let tmp = self.alloc_tmp();
            if op == VirBinOp::And {
                self.push_line(indent, format!("bool {tmp} = false;"));
                self.push_line(indent, format!("if ({lhs_val}) {{"));
            } else {
                self.push_line(indent, format!("bool {tmp} = true;"));
                self.push_line(indent, format!("if (!({lhs_val})) {{"));
            }
            self.lines.extend(rhs_stmts);
            if let LoweredVal::Expr(rhs_val) = rhs_res {
                self.push_line(indent + 1, format!("{tmp} = {rhs_val};"));
            }
            self.push_line(indent, "}");
            return Ok(LoweredVal::Expr(tmp));
        }

        // Structural equality `==` / `!=` on composite types and `Unit` (NEVER `memcmp`).
        let norm_op_ty = normalize_vir_type(operand_ty);
        if matches!(self.infer_expr_ty(lhs)?, ExprTy::Never) {
            let _ = self.lower_expr_to_dest(lhs, &Dest::Discard, indent)?;
            return Ok(LoweredVal::Diverged);
        }
        if matches!(self.infer_expr_ty(rhs)?, ExprTy::Never) {
            let _ = self.lower_expr_to_dest(lhs, &Dest::Discard, indent)?;
            let _ = self.lower_expr_to_dest(rhs, &Dest::Discard, indent)?;
            return Ok(LoweredVal::Diverged);
        }

        if matches!(op, VirBinOp::Eq | VirBinOp::Ne)
            && !matches!(
                norm_op_ty,
                VirType::Bool | VirType::Int(VirIntRepr::CheckedU64)
            )
        {
            let rhs_assign = expr_contains_assign(rhs);
            let lhs_ptr = if let Some(place) = self.as_borrowable_place(lhs, !rhs_assign)? {
                place.ptr_expr
            } else {
                let lv = match self.lower_expr_to_val(lhs, indent)? {
                    LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
                    LoweredVal::Expr(v) => v,
                };
                let c_ty = self.ctx.c_type(&norm_op_ty)?;
                let tmp = self.alloc_tmp();
                self.push_line(indent, format!("const {c_ty} {tmp} = {lv};"));
                format!("&{tmp}")
            };
            let rhs_ptr = if let Some(place) = self.as_borrowable_place(rhs, true)? {
                place.ptr_expr
            } else {
                let rv = match self.lower_expr_to_val(rhs, indent)? {
                    LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
                    LoweredVal::Expr(v) => v,
                };
                let c_ty = self.ctx.c_type(&norm_op_ty)?;
                let tmp = self.alloc_tmp();
                self.push_line(indent, format!("const {c_ty} {tmp} = {rv};"));
                format!("&{tmp}")
            };
            let eq_fn = self.ctx.eq_fn(&norm_op_ty)?;
            return if op == VirBinOp::Eq {
                Ok(LoweredVal::Expr(format!("{eq_fn}({lhs_ptr}, {rhs_ptr})")))
            } else {
                Ok(LoweredVal::Expr(format!(
                    "(bool)(!{eq_fn}({lhs_ptr}, {rhs_ptr}))"
                )))
            };
        }

        // Scalar binary operations (`CheckedU64` arithmetic/comparison, `Bool` `==`/`!=`).
        let rhs_assign = expr_contains_assign(rhs);
        let rhs_stmts = self.expr_may_emit_stmts_or_assign(rhs);
        let lhs_raw = match self.lower_expr_to_val(lhs, indent)? {
            LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
            LoweredVal::Expr(v) => v,
        };
        let lhs_val = if (rhs_assign && self.expr_reads_any_mut_var(lhs))
            || (rhs_stmts && !self.expr_is_pure_immutable(lhs))
        {
            let c_ty = self.ctx.c_type(&norm_op_ty)?;
            let tmp = self.alloc_tmp();
            self.push_line(indent, format!("const {c_ty} {tmp} = {lhs_raw};"));
            tmp
        } else {
            lhs_raw
        };
        let rhs_val = match self.lower_expr_to_val(rhs, indent)? {
            LoweredVal::Diverged => return Ok(LoweredVal::Diverged),
            LoweredVal::Expr(v) => v,
        };

        let out_expr = match op {
            VirBinOp::Add => format!("{p_lo}_u64_checked_add({lhs_val}, {rhs_val})"),
            VirBinOp::Sub => format!("{p_lo}_u64_checked_sub({lhs_val}, {rhs_val})"),
            VirBinOp::Mul => format!("{p_lo}_u64_checked_mul({lhs_val}, {rhs_val})"),
            VirBinOp::Div => format!("{p_lo}_u64_checked_div({lhs_val}, {rhs_val})"),
            VirBinOp::Mod => format!("{p_lo}_u64_checked_rem({lhs_val}, {rhs_val})"),
            VirBinOp::Eq => format!("(bool)(({lhs_val}) == ({rhs_val}))"),
            VirBinOp::Ne => format!("(bool)(({lhs_val}) != ({rhs_val}))"),
            VirBinOp::Lt => format!("(bool)(({lhs_val}) < ({rhs_val}))"),
            VirBinOp::Le => format!("(bool)(({lhs_val}) <= ({rhs_val}))"),
            VirBinOp::Gt => format!("(bool)(({lhs_val}) > ({rhs_val}))"),
            VirBinOp::Ge => format!("(bool)(({lhs_val}) >= ({rhs_val}))"),
            VirBinOp::And | VirBinOp::Or => unreachable!("handled above"),
        };
        Ok(LoweredVal::Expr(out_expr))
    }

    fn first_diverging_index<'b>(
        &self,
        exprs: impl IntoIterator<Item = &'b VirExpr>,
    ) -> Result<Option<usize>, C11CodegenError> {
        for (idx, expr) in exprs.into_iter().enumerate() {
            if matches!(self.infer_expr_ty(expr)?, ExprTy::Never) {
                return Ok(Some(idx));
            }
        }
        Ok(None)
    }

    fn lower_ordered_expr_list(
        &mut self,
        exprs: &[VirExpr],
        indent: usize,
    ) -> Result<Option<Vec<String>>, C11CodegenError> {
        let refs: Vec<&VirExpr> = exprs.iter().collect();
        self.lower_ordered_expr_refs(&refs, indent)
    }

    fn lower_ordered_expr_refs(
        &mut self,
        exprs: &[&VirExpr],
        indent: usize,
    ) -> Result<Option<Vec<String>>, C11CodegenError> {
        if let Some(div_idx) = self.first_diverging_index(exprs.iter().copied())? {
            for expr in &exprs[..=div_idx] {
                if self.lower_expr_to_dest(expr, &Dest::Discard, indent)? {
                    break;
                }
            }
            return Ok(None);
        }
        let mut out = Vec::with_capacity(exprs.len());
        for (idx, expr) in exprs.iter().enumerate() {
            let later_assign = exprs[idx + 1..].iter().any(|e| expr_contains_assign(e));
            let later_stmts = exprs[idx + 1..]
                .iter()
                .any(|e| self.expr_may_emit_stmts_or_assign(e));
            let val = match self.lower_expr_to_val(expr, indent)? {
                LoweredVal::Diverged => return Ok(None),
                LoweredVal::Expr(v) => v,
            };
            if (later_assign && self.expr_reads_any_mut_var(expr))
                || (later_stmts && !self.expr_is_pure_immutable(expr))
            {
                if let ExprTy::Known(ty) = self.infer_expr_ty(expr)? {
                    let c_ty = self.ctx.c_type(&ty)?;
                    let tmp = self.alloc_tmp();
                    self.push_line(indent, format!("const {c_ty} {tmp} = {val};"));
                    out.push(tmp);
                } else {
                    out.push(val);
                }
            } else {
                out.push(val);
            }
        }
        Ok(Some(out))
    }

    fn expr_reads_any_mut_var(&self, expr: &VirExpr) -> bool {
        let mut mut_names = BTreeSet::new();
        for frame in &self.scopes {
            for (name, binding) in frame {
                if binding.mutable {
                    mut_names.insert(name.as_str());
                } else {
                    mut_names.remove(name.as_str());
                }
            }
        }
        mut_names.iter().any(|name| expr_reads_var(expr, name))
    }
}

// ---------------------------------------------------------------------------
// Static AST predicates (unused-var suppression, pattern analysis, assign detection)
// ---------------------------------------------------------------------------

fn pattern_is_irrefutable(pat: &VirPattern) -> bool {
    match pat {
        VirPattern::Wildcard | VirPattern::Bind(_) => true,
        VirPattern::Tuple(ps) => ps.iter().all(pattern_is_irrefutable),
        VirPattern::BoolLit(_)
        | VirPattern::IntLit(_)
        | VirPattern::U64Lit(_)
        | VirPattern::I64Lit(_)
        | VirPattern::I128Lit(_)
        | VirPattern::OptionSome(_)
        | VirPattern::OptionNone
        | VirPattern::EnumVariant { .. } => false,
    }
}

fn pattern_inspects_scrutinee(pat: &VirPattern) -> bool {
    match pat {
        VirPattern::Wildcard => false,
        VirPattern::Bind(n) => n != "_",
        VirPattern::Tuple(ps) => ps.iter().any(pattern_inspects_scrutinee),
        _ => true,
    }
}

fn pattern_binds_var(pat: &VirPattern, target: &str) -> bool {
    match pat {
        VirPattern::Bind(n) => n == target,
        VirPattern::Tuple(ps) => ps.iter().any(|p| pattern_binds_var(p, target)),
        VirPattern::OptionSome(inner) => pattern_binds_var(inner, target),
        VirPattern::EnumVariant { payload, .. } => payload
            .as_deref()
            .is_some_and(|p| pattern_binds_var(p, target)),
        _ => false,
    }
}

fn stmts_and_tail_read_var(stmts: &[VirStmt], tail: Option<&VirExpr>, target: &str) -> bool {
    for stmt in stmts {
        match stmt {
            VirStmt::Let { name, value, .. } => {
                if expr_reads_var(value, target) {
                    return true;
                }
                if name == target {
                    // Shadowed in the remainder of this block.
                    return false;
                }
            }
            VirStmt::Assign { value, .. } | VirStmt::Expr(value)
                if expr_reads_var(value, target) =>
            {
                return true;
            }
            _ => {}
        }
    }
    tail.is_some_and(|t| expr_reads_var(t, target))
}

fn expr_reads_var(expr: &VirExpr, target: &str) -> bool {
    match expr {
        VirExpr::Var(name) => name == target,
        VirExpr::Unary { expr, .. }
        | VirExpr::TupleProj { tuple: expr, .. }
        | VirExpr::OptionSome(expr)
        | VirExpr::FieldAccess { base: expr, .. }
        | VirExpr::Return(expr)
        | VirExpr::CheckedCheck { expr, .. }
        | VirExpr::CheckedFromProved { expr, .. }
        | VirExpr::CheckedValue { expr, .. } => expr_reads_var(expr, target),
        VirExpr::Binary { lhs, rhs, .. } => {
            expr_reads_var(lhs, target) || expr_reads_var(rhs, target)
        }
        VirExpr::TupleLit(items) => items.iter().any(|e| expr_reads_var(e, target)),
        VirExpr::StructLit { fields, .. } => fields.iter().any(|(_, e)| expr_reads_var(e, target)),
        VirExpr::EnumVariant { payload, .. } => payload
            .as_deref()
            .is_some_and(|p| expr_reads_var(p, target)),
        VirExpr::Call { args, .. } => args.iter().any(|a| expr_reads_var(&a.expr, target)),
        VirExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_reads_var(cond, target)
                || expr_reads_var(then_branch, target)
                || else_branch
                    .as_deref()
                    .is_some_and(|eb| expr_reads_var(eb, target))
        }
        VirExpr::Match { scrutinee, arms } => {
            expr_reads_var(scrutinee, target)
                || arms.iter().any(|arm| {
                    if pattern_binds_var(&arm.pattern, target) {
                        return false;
                    }
                    arm.guard
                        .as_ref()
                        .is_some_and(|g| expr_reads_var(g, target))
                        || expr_reads_var(&arm.body, target)
                })
        }
        VirExpr::Block { stmts, tail } => stmts_and_tail_read_var(stmts, tail.as_deref(), target),
        _ => false,
    }
}

fn expr_contains_assign(expr: &VirExpr) -> bool {
    match expr {
        VirExpr::Unary { expr, .. }
        | VirExpr::TupleProj { tuple: expr, .. }
        | VirExpr::OptionSome(expr)
        | VirExpr::FieldAccess { base: expr, .. }
        | VirExpr::Return(expr)
        | VirExpr::CheckedCheck { expr, .. }
        | VirExpr::CheckedFromProved { expr, .. }
        | VirExpr::CheckedValue { expr, .. } => expr_contains_assign(expr),
        VirExpr::Binary { lhs, rhs, .. } => expr_contains_assign(lhs) || expr_contains_assign(rhs),
        VirExpr::TupleLit(items) => items.iter().any(expr_contains_assign),
        VirExpr::StructLit { fields, .. } => fields.iter().any(|(_, e)| expr_contains_assign(e)),
        VirExpr::EnumVariant { payload, .. } => {
            payload.as_deref().is_some_and(expr_contains_assign)
        }
        VirExpr::Call { args, .. } => args.iter().any(|a| expr_contains_assign(&a.expr)),
        VirExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_contains_assign(cond)
                || expr_contains_assign(then_branch)
                || else_branch.as_deref().is_some_and(expr_contains_assign)
        }
        VirExpr::Match { scrutinee, arms } => {
            expr_contains_assign(scrutinee)
                || arms.iter().any(|arm| {
                    arm.guard.as_ref().is_some_and(expr_contains_assign)
                        || expr_contains_assign(&arm.body)
                })
        }
        VirExpr::Block { stmts, tail } => {
            stmts.iter().any(|s| match s {
                VirStmt::Assign { .. } => true,
                VirStmt::Let { value, .. } | VirStmt::Expr(value) => expr_contains_assign(value),
                _ => false,
            }) || tail.as_deref().is_some_and(expr_contains_assign)
        }
        _ => false,
    }
}

fn expr_is_or_has_guarded_match(expr: &VirExpr) -> bool {
    match expr {
        VirExpr::Match { arms, .. } => {
            arms.iter().any(|a| a.guard.is_some())
                || arms.iter().any(|a| expr_is_or_has_guarded_match(&a.body))
        }
        VirExpr::If {
            then_branch,
            else_branch,
            ..
        } => {
            expr_is_or_has_guarded_match(then_branch)
                || else_branch
                    .as_deref()
                    .is_some_and(expr_is_or_has_guarded_match)
        }
        VirExpr::Block { tail, .. } => tail.as_deref().is_some_and(expr_is_or_has_guarded_match),
        _ => false,
    }
}

fn format_conjunction(parts: &[String]) -> String {
    if parts.len() == 1 {
        parts[0].clone()
    } else {
        parts
            .iter()
            .map(|p| format!("({p})"))
            .collect::<Vec<_>>()
            .join(" && ")
    }
}

fn format_disjunction(parts: &[String]) -> String {
    if parts.len() == 1 {
        parts[0].clone()
    } else {
        parts
            .iter()
            .map(|p| format!("({p})"))
            .collect::<Vec<_>>()
            .join(" || ")
    }
}

fn collect_expr_callees(expr: &VirExpr, out: &mut BTreeSet<String>) {
    match expr {
        VirExpr::Call { callee, args } => {
            out.insert(callee.clone());
            for a in args {
                collect_expr_callees(&a.expr, out);
            }
        }
        VirExpr::CheckedCheck { pred_fn, expr, .. } => {
            out.insert(pred_fn.clone());
            collect_expr_callees(expr, out);
        }
        VirExpr::Unary { expr, .. }
        | VirExpr::TupleProj { tuple: expr, .. }
        | VirExpr::OptionSome(expr)
        | VirExpr::FieldAccess { base: expr, .. }
        | VirExpr::Return(expr)
        | VirExpr::CheckedFromProved { expr, .. }
        | VirExpr::CheckedValue { expr, .. } => collect_expr_callees(expr, out),
        VirExpr::Binary { lhs, rhs, .. } => {
            collect_expr_callees(lhs, out);
            collect_expr_callees(rhs, out);
        }
        VirExpr::TupleLit(items) => {
            for e in items {
                collect_expr_callees(e, out);
            }
        }
        VirExpr::StructLit { fields, .. } => {
            for (_, e) in fields {
                collect_expr_callees(e, out);
            }
        }
        VirExpr::EnumVariant {
            payload: Some(p), ..
        } => {
            collect_expr_callees(p, out);
        }
        VirExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_expr_callees(cond, out);
            collect_expr_callees(then_branch, out);
            if let Some(eb) = else_branch {
                collect_expr_callees(eb, out);
            }
        }
        VirExpr::Match { scrutinee, arms } => {
            collect_expr_callees(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_expr_callees(g, out);
                }
                collect_expr_callees(&arm.body, out);
            }
        }
        VirExpr::Block { stmts, tail } => {
            for s in stmts {
                match s {
                    VirStmt::Let { value, .. }
                    | VirStmt::Assign { value, .. }
                    | VirStmt::Expr(value) => collect_expr_callees(value, out),
                    _ => {}
                }
            }
            if let Some(t) = tail {
                collect_expr_callees(t, out);
            }
        }
        _ => {}
    }
}

fn expr_has_any_call(expr: &VirExpr) -> bool {
    let mut callees = BTreeSet::new();
    collect_expr_callees(expr, &mut callees);
    !callees.is_empty()
}

fn count_composite_lets(expr: &VirExpr) -> usize {
    match expr {
        VirExpr::Unary { expr, .. }
        | VirExpr::TupleProj { tuple: expr, .. }
        | VirExpr::OptionSome(expr)
        | VirExpr::FieldAccess { base: expr, .. }
        | VirExpr::Return(expr)
        | VirExpr::CheckedCheck { expr, .. }
        | VirExpr::CheckedFromProved { expr, .. }
        | VirExpr::CheckedValue { expr, .. } => count_composite_lets(expr),
        VirExpr::Binary { lhs, rhs, .. } => count_composite_lets(lhs) + count_composite_lets(rhs),
        VirExpr::TupleLit(items) => items.iter().map(count_composite_lets).sum(),
        VirExpr::StructLit { fields, .. } => {
            fields.iter().map(|(_, e)| count_composite_lets(e)).sum()
        }
        VirExpr::EnumVariant { payload, .. } => payload.as_deref().map_or(0, count_composite_lets),
        VirExpr::Call { args, .. } => args.iter().map(|a| count_composite_lets(&a.expr)).sum(),
        VirExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            count_composite_lets(cond)
                + count_composite_lets(then_branch)
                + else_branch.as_deref().map_or(0, count_composite_lets)
        }
        VirExpr::Match { scrutinee, arms } => {
            count_composite_lets(scrutinee)
                + arms
                    .iter()
                    .map(|arm| {
                        arm.guard.as_ref().map_or(0, count_composite_lets)
                            + count_composite_lets(&arm.body)
                    })
                    .sum::<usize>()
        }
        VirExpr::Block { stmts, tail } => {
            let mut n = 0usize;
            for s in stmts {
                match s {
                    VirStmt::Let {
                        name, ty, value, ..
                    } => {
                        if name != "_" && !ty.is_copy_scalar() {
                            n += 1;
                        }
                        n += count_composite_lets(value);
                    }
                    VirStmt::Assign { value, .. } | VirStmt::Expr(value) => {
                        n += count_composite_lets(value);
                    }
                    _ => {}
                }
            }
            n + tail.as_deref().map_or(0, count_composite_lets)
        }
        _ => 0,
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
