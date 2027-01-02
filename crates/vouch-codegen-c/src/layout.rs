//! Deterministic, zero-heap ISO C11 type layout and stack-safe deep
//! structural equality helpers (`vouch-c11-abi-v1`).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write as _;

use vouch_front::ast::{EnumId, StructId, ValType};
use vouch_sir::SirModule;

use crate::C11ExportError;

/// Version string for the shared C11 ABI layout contract (`Route A` & `Route B`).
pub const C11_ABI_VERSION: &str = "vouch-c11-abi-v1";

const C11_KEYWORDS: &[&str] = &[
    "auto",
    "break",
    "case",
    "char",
    "const",
    "continue",
    "default",
    "do",
    "double",
    "else",
    "enum",
    "extern",
    "float",
    "for",
    "goto",
    "if",
    "inline",
    "int",
    "long",
    "register",
    "restrict",
    "return",
    "short",
    "signed",
    "sizeof",
    "static",
    "struct",
    "switch",
    "typedef",
    "union",
    "unsigned",
    "void",
    "volatile",
    "while",
    "_Alignas",
    "_Alignof",
    "_Atomic",
    "_Bool",
    "_Complex",
    "_Generic",
    "_Imaginary",
    "_Noreturn",
    "_Static_assert",
    "_Thread_local",
    "bool",
    "true",
    "false",
    "NULL",
];

/// Validated lowercase and uppercase C11 identifier prefix pair.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct C11Prefix {
    pub lower: String,
    pub upper: String,
}

/// Validate a configurable C11 symbol prefix (`[a-zA-Z_][a-zA-Z0-9_]*`).
///
/// Rejects empty strings, invalid identifier characters, C11 keywords, and
/// identifiers reserved by ISO C11 §7.1.3 (starting with `__` or `_` + uppercase).
pub fn validate_prefix(prefix: &str) -> Result<C11Prefix, C11ExportError> {
    if prefix.is_empty() {
        return Err(C11ExportError::InvalidPrefix {
            prefix: prefix.to_string(),
            reason: "prefix cannot be empty".to_string(),
        });
    }
    let mut chars = prefix.chars();
    let first = chars.next().expect("non-empty prefix");
    if !(first.is_ascii_alphabetic() || first == '_') {
        return Err(C11ExportError::InvalidPrefix {
            prefix: prefix.to_string(),
            reason: "prefix must start with an ASCII letter or '_'".to_string(),
        });
    }
    if !chars.all(|c| c.is_ascii_alphanumeric() || c == '_') {
        return Err(C11ExportError::InvalidPrefix {
            prefix: prefix.to_string(),
            reason: "prefix may only contain ASCII letters, digits, and '_'".to_string(),
        });
    }
    if prefix.starts_with("__") {
        return Err(C11ExportError::InvalidPrefix {
            prefix: prefix.to_string(),
            reason: "prefix cannot start with reserved '__'".to_string(),
        });
    }
    if prefix.starts_with('_')
        && prefix
            .chars()
            .nth(1)
            .is_some_and(|c| c.is_ascii_uppercase())
    {
        return Err(C11ExportError::InvalidPrefix {
            prefix: prefix.to_string(),
            reason: "prefix cannot start with reserved '_' followed by an uppercase letter"
                .to_string(),
        });
    }
    if is_c11_keyword(prefix) {
        return Err(C11ExportError::InvalidPrefix {
            prefix: prefix.to_string(),
            reason: "prefix cannot be a C11 keyword".to_string(),
        });
    }
    Ok(C11Prefix {
        lower: prefix.to_string(),
        upper: prefix.to_ascii_uppercase(),
    })
}

/// Returns `true` if `ident` is an ISO C11 keyword or `bool`/`true`/`false`/`NULL`.
pub fn is_c11_keyword(ident: &str) -> bool {
    C11_KEYWORDS.contains(&ident)
}

/// Sanitize a Vouch field, variant, or parameter identifier to a valid C11
/// identifier, suffixing `_` for any C11 keyword (`int` -> `int_`, etc.).
pub fn sanitize_c_ident(raw: &str) -> String {
    let mut cleaned: String = raw
        .chars()
        .map(|c| {
            if c.is_ascii_alphanumeric() || c == '_' {
                c
            } else {
                '_'
            }
        })
        .collect();
    if cleaned.is_empty() {
        cleaned.push('_');
    } else if cleaned.chars().next().is_some_and(|c| c.is_ascii_digit()) {
        cleaned.insert(0, '_');
    }
    if is_c11_keyword(&cleaned) {
        cleaned.push('_');
    }
    cleaned
}

/// Sanitize a slug fragment so combining `<prefix>_<slug>` never introduces
/// leading digits or double underscores.
pub(crate) fn sanitize_slug_part(raw: &str) -> String {
    let mut s = String::with_capacity(raw.len());
    let mut prev_underscore = false;
    for c in raw.chars() {
        let mapped = if c.is_ascii_alphanumeric() { c } else { '_' };
        if mapped == '_' {
            if !s.is_empty() && !prev_underscore {
                s.push('_');
            }
            prev_underscore = true;
        } else {
            s.push(mapped);
            prev_underscore = false;
        }
    }
    while s.ends_with('_') {
        s.pop();
    }
    if s.is_empty() { "ident".to_string() } else { s }
}

/// Disambiguate sanitized member or parameter names within a single struct/union scope.
pub fn disambiguate_member_names<'a, I>(raw_names: I) -> Vec<String>
where
    I: IntoIterator<Item = &'a str>,
{
    let mut used = BTreeSet::new();
    let mut out = Vec::new();
    for raw in raw_names {
        let base = sanitize_c_ident(raw);
        let mut cand = base.clone();
        let mut suffix = 2usize;
        while !used.insert(cand.clone()) {
            cand = format!("{base}_{suffix}");
            suffix += 1;
        }
        out.push(cand);
    }
    out
}

/// Node in the C11 layout dependency graph (`ValType` plus internal `MapEntry`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum LayoutNode {
    Type(ValType),
    MapEntry(Box<ValType>, Box<ValType>),
}

/// Resolved C11 symbol metadata for a single `LayoutNode`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeCInfo {
    pub c_type: String,
    pub struct_tag: Option<String>,
    pub eq_fn: Option<String>,
    pub slug: String,
    pub needs_fwd_decl: bool,
}

/// Resolved field names for a `ValType::Struct`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct StructLayoutInfo {
    pub c_fields: Vec<String>,
}

/// Resolved tag enum and payload union member names for a `ValType::Enum`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumLayoutInfo {
    pub tag_enum_type: String,
    pub tag_consts: Vec<String>,
    pub union_members: Vec<Option<String>>,
    pub has_payload: bool,
}

/// Complete, topologically sorted C11 layout registry for a set of root `ValType`s.
#[derive(Debug, Clone)]
pub struct C11LayoutRegistry {
    pub prefix: C11Prefix,
    pub emit_order: Vec<LayoutNode>,
    pub types: BTreeMap<LayoutNode, TypeCInfo>,
    pub structs: BTreeMap<StructId, StructLayoutInfo>,
    pub enums: BTreeMap<EnumId, EnumLayoutInfo>,
    pub uses_int_t: bool,
    pub uses_unit_t: bool,
}

impl C11LayoutRegistry {
    /// Build a collision-free, cycle-checked C11 layout registry covering all
    /// types reachable from `roots`.
    pub fn build(
        module: &SirModule,
        prefix: C11Prefix,
        roots: &[ValType],
        extra_reserved: &[String],
    ) -> Result<Self, C11ExportError> {
        let mut reachable = BTreeSet::new();
        let mut val_deps: BTreeMap<LayoutNode, Vec<LayoutNode>> = BTreeMap::new();
        let mut ptr_deps: BTreeMap<LayoutNode, Vec<LayoutNode>> = BTreeMap::new();
        let mut queue: Vec<LayoutNode> = roots.iter().cloned().map(LayoutNode::Type).collect();

        while let Some(node) = queue.pop() {
            if !reachable.insert(node.clone()) {
                continue;
            }
            let (vdeps, pdeps) = collect_node_deps(module, &node)?;
            for dep in vdeps.iter().chain(pdeps.iter()) {
                if !reachable.contains(dep) {
                    queue.push(dep.clone());
                }
            }
            val_deps.insert(node.clone(), vdeps);
            ptr_deps.insert(node, pdeps);
        }

        // Fail closed on any unboxed by-value cycle before ordering.
        detect_value_cycle(&reachable, &val_deps)?;

        // Compute SCCs on (val_deps U ptr_deps) so pointer-indirected cycles get forward decls.
        let scc_ids = compute_sccs(&reachable, &val_deps, &ptr_deps);

        let mut needs_fwd_decl = BTreeSet::new();
        for node in &reachable {
            if matches!(
                node,
                LayoutNode::Type(ValType::Struct(_, _) | ValType::Enum(_, _))
            ) {
                needs_fwd_decl.insert(node.clone());
            }
            if let Some(pdeps) = ptr_deps.get(node) {
                let u_scc = scc_ids[node];
                for target in pdeps {
                    if scc_ids[target] == u_scc {
                        needs_fwd_decl.insert(target.clone());
                    }
                }
            }
        }

        // Topologically sort all nodes along `val_deps` + cross-SCC `ptr_deps` (guaranteed DAG).
        let emit_order = topo_sort_dag(&reachable, &val_deps, &ptr_deps, &scc_ids);

        let uses_int_t = reachable
            .iter()
            .any(|n| matches!(n, LayoutNode::Type(ValType::Int)));
        let uses_unit_t = reachable
            .iter()
            .any(|n| matches!(n, LayoutNode::Type(ValType::Tuple(ts)) if ts.is_empty()));

        // Reserve built-in and caller-specified C11 identifiers.
        let mut used_idents: BTreeSet<String> = extra_reserved.iter().cloned().collect();
        for builtin in [
            format!("{}_int_t", prefix.lower),
            format!("{}_unit_t", prefix.lower),
            format!("{}_eq_unit", prefix.lower),
            format!("{}_eq_int", prefix.lower),
            format!("{}_eq_u64", prefix.lower),
            format!("{}_eq_bool", prefix.lower),
            format!("{}_case_kind_t", prefix.lower),
            format!("{}_CASE_DECISION_EXACT", prefix.upper),
            format!("{}_CASE_DECISION_WHERE", prefix.upper),
            format!("{}_CASE_SAMPLED_ORACLE", prefix.upper),
            format!("{}_CASE_CORPUS_REGRESSION", prefix.upper),
        ] {
            used_idents.insert(builtin);
        }

        let mut types: BTreeMap<LayoutNode, TypeCInfo> = BTreeMap::new();
        let mut structs: BTreeMap<StructId, StructLayoutInfo> = BTreeMap::new();
        let mut enums: BTreeMap<EnumId, EnumLayoutInfo> = BTreeMap::new();

        // Populate primitive type infos first.
        for node in &reachable {
            match node {
                LayoutNode::Type(ValType::Bool) => {
                    types.insert(
                        node.clone(),
                        TypeCInfo {
                            c_type: "bool".to_string(),
                            struct_tag: None,
                            eq_fn: Some(format!("{}_eq_bool", prefix.lower)),
                            slug: "bool".to_string(),
                            needs_fwd_decl: false,
                        },
                    );
                }
                LayoutNode::Type(ValType::U64) => {
                    types.insert(
                        node.clone(),
                        TypeCInfo {
                            c_type: "uint64_t".to_string(),
                            struct_tag: None,
                            eq_fn: Some(format!("{}_eq_u64", prefix.lower)),
                            slug: "u64".to_string(),
                            needs_fwd_decl: false,
                        },
                    );
                }
                LayoutNode::Type(ValType::Int) => {
                    types.insert(
                        node.clone(),
                        TypeCInfo {
                            c_type: format!("{}_int_t", prefix.lower),
                            struct_tag: None,
                            eq_fn: Some(format!("{}_eq_int", prefix.lower)),
                            slug: "int".to_string(),
                            needs_fwd_decl: false,
                        },
                    );
                }
                LayoutNode::Type(ValType::Tuple(ts)) if ts.is_empty() => {
                    types.insert(
                        node.clone(),
                        TypeCInfo {
                            c_type: format!("{}_unit_t", prefix.lower),
                            struct_tag: None,
                            eq_fn: Some(format!("{}_eq_unit", prefix.lower)),
                            slug: "unit".to_string(),
                            needs_fwd_decl: false,
                        },
                    );
                }
                _ => {}
            }
        }

        // Assign Struct and Enum names first so named user types keep canonical readable names.
        for node in &reachable {
            match node {
                LayoutNode::Type(ValType::Struct(sid, name)) => {
                    let sdecl =
                        module
                            .struct_decl(*sid)
                            .ok_or(C11ExportError::UnknownTypeDecl {
                                kind: "struct",
                                name: name.clone(),
                            })?;
                    let base_slug = sanitize_slug_part(name);
                    let canon = canonical_node_repr(module, node);
                    let (slug, c_type, struct_tag, eq_fn) = alloc_unique_type_names(
                        &prefix,
                        &base_slug,
                        &canon,
                        false,
                        &mut used_idents,
                    );
                    let c_fields =
                        disambiguate_member_names(sdecl.fields.iter().map(|(f, _)| f.as_str()));
                    structs.insert(*sid, StructLayoutInfo { c_fields });
                    types.insert(
                        node.clone(),
                        TypeCInfo {
                            c_type,
                            struct_tag: Some(struct_tag),
                            eq_fn: Some(eq_fn),
                            slug,
                            needs_fwd_decl: needs_fwd_decl.contains(node),
                        },
                    );
                }
                LayoutNode::Type(ValType::Enum(eid, name)) => {
                    let edecl = module
                        .enum_decl(*eid)
                        .ok_or(C11ExportError::UnknownTypeDecl {
                            kind: "enum",
                            name: name.clone(),
                        })?;
                    let base_slug = sanitize_slug_part(name);
                    let canon = canonical_node_repr(module, node);
                    let (slug, c_type, struct_tag, eq_fn) = alloc_unique_type_names(
                        &prefix,
                        &base_slug,
                        &canon,
                        true,
                        &mut used_idents,
                    );
                    let tag_enum_type = format!("{}_{}_tag_t", prefix.lower, slug);
                    let enum_upper = slug.to_ascii_uppercase();
                    let mut tag_consts = Vec::with_capacity(edecl.variants.len());
                    for (vname, _) in &edecl.variants {
                        let v_upper = sanitize_slug_part(vname).to_ascii_uppercase();
                        let base_tag = format!("{}_{}_{}", prefix.upper, enum_upper, v_upper);
                        let mut tag_cand = base_tag.clone();
                        let mut suffix = 2usize;
                        while !used_idents.insert(tag_cand.clone()) {
                            tag_cand = format!("{base_tag}_{suffix}");
                            suffix += 1;
                        }
                        tag_consts.push(tag_cand);
                    }
                    let has_payload = edecl.variants.iter().any(|(_, p)| p.is_some());
                    let payload_raw: Vec<&str> = edecl
                        .variants
                        .iter()
                        .filter_map(|(v, p)| p.as_ref().map(|_| v.as_str()))
                        .collect();
                    let disambiguated_payloads = disambiguate_member_names(payload_raw);
                    let mut payload_iter = disambiguated_payloads.into_iter();
                    let union_members = edecl
                        .variants
                        .iter()
                        .map(|(_, p)| {
                            if p.is_some() {
                                payload_iter.next()
                            } else {
                                None
                            }
                        })
                        .collect();

                    enums.insert(
                        *eid,
                        EnumLayoutInfo {
                            tag_enum_type,
                            tag_consts,
                            union_members,
                            has_payload,
                        },
                    );
                    types.insert(
                        node.clone(),
                        TypeCInfo {
                            c_type,
                            struct_tag: Some(struct_tag),
                            eq_fn: Some(eq_fn),
                            slug,
                            needs_fwd_decl: needs_fwd_decl.contains(node),
                        },
                    );
                }
                _ => {}
            }
        }

        // Assign names for remaining compound types in deterministic dependency order (bottom-up).
        let mut remaining: Vec<LayoutNode> = emit_order
            .iter()
            .filter(|n| !types.contains_key(*n))
            .cloned()
            .collect();
        // Ensure deterministic naming regardless of graph shape by sorting by depth then repr.
        remaining.sort_by_key(|n| (node_depth(n), canonical_node_repr(module, n)));

        for node in remaining {
            assign_compound_node_names(
                module,
                &prefix,
                &node,
                needs_fwd_decl.contains(&node),
                &mut used_idents,
                &mut types,
            );
        }

        Ok(Self {
            prefix,
            emit_order,
            types,
            structs,
            enums,
            uses_int_t,
            uses_unit_t,
        })
    }

    pub fn c_type(&self, ty: &ValType) -> &str {
        &self.types[&LayoutNode::Type(ty.clone())].c_type
    }

    pub fn eq_fn(&self, ty: &ValType) -> Option<&str> {
        self.types
            .get(&LayoutNode::Type(ty.clone()))
            .and_then(|info| info.eq_fn.as_deref())
    }

    pub fn entry_type(&self, k: &ValType, v: &ValType) -> &str {
        &self.types[&LayoutNode::MapEntry(Box::new(k.clone()), Box::new(v.clone()))].c_type
    }

    /// Emit all type definitions, forward declarations, and stack-safe `_eq_` helpers.
    pub fn emit_declarations(&self, module: &SirModule, out: &mut String) {
        let p_up = &self.prefix.upper;
        let p_lo = &self.prefix.lower;

        if self.uses_int_t {
            let _ = writeln!(out, "#ifndef {p_up}_INT_T_DEFINED");
            let _ = writeln!(out, "#define {p_up}_INT_T_DEFINED");
            let _ = writeln!(out, "typedef int64_t {p_lo}_int_t;");
            let _ = writeln!(out, "#endif\n");
        }

        if self.uses_unit_t {
            let _ = writeln!(out, "#ifndef {p_up}_UNIT_T_DEFINED");
            let _ = writeln!(out, "#define {p_up}_UNIT_T_DEFINED");
            let _ = writeln!(out, "typedef struct {{ uint8_t _unit; }} {p_lo}_unit_t;");
            let _ = writeln!(
                out,
                "VOUCH_C11_UNUSED static inline bool {p_lo}_eq_unit(const {p_lo}_unit_t *_vouch_a, const {p_lo}_unit_t *_vouch_b) {{"
            );
            let _ = writeln!(out, "    if (_vouch_a == _vouch_b) {{ return true; }}");
            let _ = writeln!(
                out,
                "    if (_vouch_a == NULL || _vouch_b == NULL) {{ return false; }}"
            );
            let _ = writeln!(out, "    return true;");
            let _ = writeln!(out, "}}");
            let _ = writeln!(out, "#endif\n");
        }

        // 1. Forward declarations (enums + tag enums, structs, and any pointer-indirected SCC targets).
        for node in &self.emit_order {
            let info = &self.types[node];
            if !info.needs_fwd_decl {
                continue;
            }
            let guard = info.c_type.to_ascii_uppercase();
            if let LayoutNode::Type(ValType::Enum(eid, _)) = node {
                let edecl = &module.enum_decl(*eid).expect("validated enum");
                let einfo = &self.enums[eid];
                let _ = writeln!(out, "#ifndef {p_up}_TAG_{guard}_DEFINED");
                let _ = writeln!(out, "#define {p_up}_TAG_{guard}_DEFINED");
                let _ = writeln!(out, "typedef enum {{");
                for (idx, (_, _)) in edecl.variants.iter().enumerate() {
                    let comma = if idx + 1 < edecl.variants.len() {
                        ","
                    } else {
                        ""
                    };
                    let _ = writeln!(out, "    {} = {idx}{comma}", einfo.tag_consts[idx]);
                }
                let _ = writeln!(out, "}} {};", einfo.tag_enum_type);
                let _ = writeln!(out, "#endif\n");
            }
            if let Some(tag) = &info.struct_tag {
                let _ = writeln!(out, "#ifndef {p_up}_FWD_{guard}_DEFINED");
                let _ = writeln!(out, "#define {p_up}_FWD_{guard}_DEFINED");
                let _ = writeln!(out, "typedef struct {tag} {};", info.c_type);
                let _ = writeln!(out, "#endif\n");
            }
        }

        // 2. Complete struct/union type definitions in topological dependency order.
        for node in &self.emit_order {
            if is_primitive_node(node) {
                continue;
            }
            let info = &self.types[node];
            let guard = info.c_type.to_ascii_uppercase();
            let _ = writeln!(out, "#ifndef {p_up}_TY_{guard}_DEFINED");
            let _ = writeln!(out, "#define {p_up}_TY_{guard}_DEFINED");
            self.emit_type_body(module, node, info, out);
            let _ = writeln!(out, "#endif\n");
        }

        // 3. Forward prototypes for all compound `_eq_` helpers (supports recursive List<Node> / Map<K, Node>).
        for node in &self.emit_order {
            if is_primitive_node(node) {
                continue;
            }
            let info = &self.types[node];
            if let Some(eq_name) = &info.eq_fn {
                let guard = eq_name.to_ascii_uppercase();
                let _ = writeln!(out, "#ifndef {p_up}_EQ_FWD_{guard}_DEFINED");
                let _ = writeln!(out, "#define {p_up}_EQ_FWD_{guard}_DEFINED");
                let _ = writeln!(
                    out,
                    "VOUCH_C11_UNUSED static inline bool {eq_name}(const {c_ty} *_vouch_a, const {c_ty} *_vouch_b);",
                    c_ty = info.c_type
                );
                let _ = writeln!(out, "#endif");
            }
        }
        out.push('\n');

        // 4. Definitions for all compound `_eq_` helpers.
        for node in &self.emit_order {
            if is_primitive_node(node) {
                continue;
            }
            let info = &self.types[node];
            if let Some(eq_name) = &info.eq_fn {
                let guard = eq_name.to_ascii_uppercase();
                let _ = writeln!(out, "#ifndef {p_up}_EQ_{guard}_DEFINED");
                let _ = writeln!(out, "#define {p_up}_EQ_{guard}_DEFINED");
                self.emit_eq_fn_body(module, node, info, eq_name, out);
                let _ = writeln!(out, "#endif\n");
            }
        }
    }

    fn emit_type_body(
        &self,
        module: &SirModule,
        node: &LayoutNode,
        info: &TypeCInfo,
        out: &mut String,
    ) {
        let open = if info.needs_fwd_decl {
            let tag = info.struct_tag.as_deref().expect("forward-declared tag");
            format!("struct {tag} {{")
        } else if let Some(tag) = &info.struct_tag {
            format!("typedef struct {tag} {{")
        } else {
            "typedef struct {".to_string()
        };
        let close = if info.needs_fwd_decl {
            "};".to_string()
        } else {
            format!("}} {};", info.c_type)
        };

        match node {
            LayoutNode::Type(ValType::Tuple(ts)) => {
                let _ = writeln!(out, "{open}");
                for (idx, t) in ts.iter().enumerate() {
                    let _ = writeln!(out, "    {} f{idx};", self.c_type(t));
                }
                let _ = writeln!(out, "{close}");
            }
            LayoutNode::Type(ValType::Option(inner)) => {
                let _ = writeln!(out, "{open}");
                let _ = writeln!(out, "    bool is_some;");
                let _ = writeln!(out, "    {} value;", self.c_type(inner));
                let _ = writeln!(out, "{close}");
            }
            LayoutNode::Type(ValType::List(elem)) => {
                let _ = writeln!(out, "{open}");
                let _ = writeln!(out, "    const {} *data;", self.c_type(elem));
                let _ = writeln!(out, "    size_t len;");
                let _ = writeln!(out, "{close}");
            }
            LayoutNode::MapEntry(k, v) => {
                let _ = writeln!(out, "{open}");
                let _ = writeln!(out, "    {} key;", self.c_type(k));
                let _ = writeln!(out, "    {} value;", self.c_type(v));
                let _ = writeln!(out, "{close}");
            }
            LayoutNode::Type(ValType::Map(k, v)) => {
                let _ = writeln!(out, "{open}");
                let _ = writeln!(out, "    const {} *entries;", self.entry_type(k, v));
                let _ = writeln!(out, "    size_t len;");
                let _ = writeln!(out, "{close}");
            }
            LayoutNode::Type(ValType::Checked { inner, .. }) => {
                let _ = writeln!(out, "{open}");
                let _ = writeln!(out, "    {} value;", self.c_type(inner));
                let _ = writeln!(out, "{close}");
            }
            LayoutNode::Type(ValType::Struct(sid, _)) => {
                let sdecl = module.struct_decl(*sid).expect("validated struct");
                let sinfo = &self.structs[sid];
                let _ = writeln!(out, "{open}");
                if sdecl.fields.is_empty() {
                    let _ = writeln!(out, "    uint8_t _empty;");
                } else {
                    for ((_, fty), c_fname) in sdecl.fields.iter().zip(&sinfo.c_fields) {
                        let _ = writeln!(out, "    {} {c_fname};", self.c_type(fty));
                    }
                }
                let _ = writeln!(out, "{close}");
            }
            LayoutNode::Type(ValType::Enum(eid, _)) => {
                let edecl = module.enum_decl(*eid).expect("validated enum");
                let einfo = &self.enums[eid];
                if !info.needs_fwd_decl {
                    let _ = writeln!(out, "typedef enum {{");
                    for (idx, (_, _)) in edecl.variants.iter().enumerate() {
                        let comma = if idx + 1 < edecl.variants.len() {
                            ","
                        } else {
                            ""
                        };
                        let _ = writeln!(out, "    {} = {idx}{comma}", einfo.tag_consts[idx]);
                    }
                    let _ = writeln!(out, "}} {};\n", einfo.tag_enum_type);
                }
                let tag = info.struct_tag.as_deref().expect("enum struct tag");
                if info.needs_fwd_decl {
                    let _ = writeln!(out, "struct {tag} {{");
                } else {
                    let _ = writeln!(out, "typedef struct {tag} {{");
                }
                let _ = writeln!(out, "    {} tag;", einfo.tag_enum_type);
                if einfo.has_payload {
                    let _ = writeln!(out, "    union {{");
                    for ((_, pty_opt), mem_opt) in edecl.variants.iter().zip(&einfo.union_members) {
                        if let (Some(pty), Some(mem)) = (pty_opt, mem_opt) {
                            let _ = writeln!(out, "        {} {mem};", self.c_type(pty));
                        }
                    }
                    let _ = writeln!(out, "    }} data;");
                }
                let _ = writeln!(out, "{close}");
            }
            LayoutNode::Type(ValType::Bool | ValType::Int | ValType::U64) => {}
        }
    }

    fn emit_eq_fn_body(
        &self,
        module: &SirModule,
        node: &LayoutNode,
        info: &TypeCInfo,
        eq_name: &str,
        out: &mut String,
    ) {
        let _ = writeln!(
            out,
            "VOUCH_C11_UNUSED static inline bool {eq_name}(const {c_ty} *_vouch_a, const {c_ty} *_vouch_b) {{",
            c_ty = info.c_type
        );
        let _ = writeln!(out, "    if (_vouch_a == _vouch_b) {{ return true; }}");
        let _ = writeln!(
            out,
            "    if (_vouch_a == NULL || _vouch_b == NULL) {{ return false; }}"
        );

        match node {
            LayoutNode::Type(ValType::Tuple(ts)) => {
                for (idx, t) in ts.iter().enumerate() {
                    let cmp = self.field_eq_expr(
                        t,
                        &format!("_vouch_a->f{idx}"),
                        &format!("_vouch_b->f{idx}"),
                    );
                    let _ = writeln!(out, "    if (!({cmp})) {{ return false; }}");
                }
                let _ = writeln!(out, "    return true;");
            }
            LayoutNode::Type(ValType::Option(inner)) => {
                let _ = writeln!(
                    out,
                    "    if (_vouch_a->is_some != _vouch_b->is_some) {{ return false; }}"
                );
                let _ = writeln!(out, "    if (!_vouch_a->is_some) {{ return true; }}");
                let cmp = self.field_eq_expr(inner, "_vouch_a->value", "_vouch_b->value");
                let _ = writeln!(out, "    return {cmp};");
            }
            LayoutNode::Type(ValType::List(elem)) => {
                let _ = writeln!(
                    out,
                    "    if (_vouch_a->len != _vouch_b->len) {{ return false; }}"
                );
                let _ = writeln!(
                    out,
                    "    for (size_t _vouch_i = (size_t)0u; _vouch_i < _vouch_a->len; ++_vouch_i) {{"
                );
                let cmp = self.field_eq_expr(
                    elem,
                    "_vouch_a->data[_vouch_i]",
                    "_vouch_b->data[_vouch_i]",
                );
                let _ = writeln!(out, "        if (!({cmp})) {{ return false; }}");
                let _ = writeln!(out, "    }}");
                let _ = writeln!(out, "    return true;");
            }
            LayoutNode::MapEntry(k, v) => {
                let kcmp = self.field_eq_expr(k, "_vouch_a->key", "_vouch_b->key");
                let vcmp = self.field_eq_expr(v, "_vouch_a->value", "_vouch_b->value");
                let _ = writeln!(out, "    return (bool)(({kcmp}) && ({vcmp}));");
            }
            LayoutNode::Type(ValType::Map(k, v)) => {
                let entry_eq = self.types[&LayoutNode::MapEntry(k.clone(), v.clone())]
                    .eq_fn
                    .as_deref()
                    .expect("entry eq fn");
                let _ = writeln!(
                    out,
                    "    if (_vouch_a->len != _vouch_b->len) {{ return false; }}"
                );
                let _ = writeln!(
                    out,
                    "    for (size_t _vouch_i = (size_t)0u; _vouch_i < _vouch_a->len; ++_vouch_i) {{"
                );
                let _ = writeln!(
                    out,
                    "        if (!{entry_eq}(&_vouch_a->entries[_vouch_i], &_vouch_b->entries[_vouch_i])) {{ return false; }}"
                );
                let _ = writeln!(out, "    }}");
                let _ = writeln!(out, "    return true;");
            }
            LayoutNode::Type(ValType::Checked { inner, .. }) => {
                let cmp = self.field_eq_expr(inner, "_vouch_a->value", "_vouch_b->value");
                let _ = writeln!(out, "    return {cmp};");
            }
            LayoutNode::Type(ValType::Struct(sid, _)) => {
                let sdecl = module.struct_decl(*sid).expect("validated struct");
                let sinfo = &self.structs[sid];
                if !sdecl.fields.is_empty() {
                    for ((_, fty), c_fname) in sdecl.fields.iter().zip(&sinfo.c_fields) {
                        let cmp = self.field_eq_expr(
                            fty,
                            &format!("_vouch_a->{c_fname}"),
                            &format!("_vouch_b->{c_fname}"),
                        );
                        let _ = writeln!(out, "    if (!({cmp})) {{ return false; }}");
                    }
                }
                let _ = writeln!(out, "    return true;");
            }
            LayoutNode::Type(ValType::Enum(eid, _)) => {
                let edecl = module.enum_decl(*eid).expect("validated enum");
                let einfo = &self.enums[eid];
                let _ = writeln!(
                    out,
                    "    if (_vouch_a->tag != _vouch_b->tag) {{ return false; }}"
                );
                if !einfo.has_payload {
                    let _ = writeln!(out, "    return true;");
                } else {
                    let _ = writeln!(out, "    switch (_vouch_a->tag) {{");
                    for (idx, (_, pty_opt)) in edecl.variants.iter().enumerate() {
                        let tag_const = &einfo.tag_consts[idx];
                        if let (Some(pty), Some(mem)) = (pty_opt, &einfo.union_members[idx]) {
                            let cmp = self.field_eq_expr(
                                pty,
                                &format!("_vouch_a->data.{mem}"),
                                &format!("_vouch_b->data.{mem}"),
                            );
                            let _ = writeln!(out, "    case {tag_const}: return {cmp};");
                        } else {
                            let _ = writeln!(out, "    case {tag_const}: return true;");
                        }
                    }
                    let _ = writeln!(out, "    default: return false;");
                    let _ = writeln!(out, "    }}");
                }
            }
            LayoutNode::Type(ValType::Bool | ValType::Int | ValType::U64) => {
                let _ = writeln!(out, "    return (bool)(*_vouch_a == *_vouch_b);");
            }
        }
        let _ = writeln!(out, "}}");
    }

    pub fn field_eq_expr(&self, ty: &ValType, lhs_lval: &str, rhs_lval: &str) -> String {
        match ty {
            ValType::Bool | ValType::Int | ValType::U64 => {
                format!("(bool)(({lhs_lval}) == ({rhs_lval}))")
            }
            _ => {
                let eq = self.eq_fn(ty).expect("compound eq helper");
                format!("{eq}(&({lhs_lval}), &({rhs_lval}))")
            }
        }
    }
}

fn is_primitive_node(node: &LayoutNode) -> bool {
    matches!(
        node,
        LayoutNode::Type(ValType::Bool | ValType::Int | ValType::U64)
    ) || matches!(node, LayoutNode::Type(ValType::Tuple(ts)) if ts.is_empty())
}

fn collect_node_deps(
    module: &SirModule,
    node: &LayoutNode,
) -> Result<(Vec<LayoutNode>, Vec<LayoutNode>), C11ExportError> {
    match node {
        LayoutNode::Type(ty) => match ty {
            ValType::Bool | ValType::Int | ValType::U64 => Ok((vec![], vec![])),
            ValType::Tuple(ts) => Ok((ts.iter().cloned().map(LayoutNode::Type).collect(), vec![])),
            ValType::Option(inner) | ValType::Checked { inner, .. } => {
                Ok((vec![LayoutNode::Type((**inner).clone())], vec![]))
            }
            ValType::List(elem) => Ok((vec![], vec![LayoutNode::Type((**elem).clone())])),
            ValType::Map(k, v) => Ok((vec![], vec![LayoutNode::MapEntry(k.clone(), v.clone())])),
            ValType::Struct(sid, name) => {
                let sdecl = module
                    .struct_decl(*sid)
                    .ok_or(C11ExportError::UnknownTypeDecl {
                        kind: "struct",
                        name: name.clone(),
                    })?;
                Ok((
                    sdecl
                        .fields
                        .iter()
                        .map(|(_, fty)| LayoutNode::Type(fty.clone()))
                        .collect(),
                    vec![],
                ))
            }
            ValType::Enum(eid, name) => {
                let edecl = module
                    .enum_decl(*eid)
                    .ok_or(C11ExportError::UnknownTypeDecl {
                        kind: "enum",
                        name: name.clone(),
                    })?;
                Ok((
                    edecl
                        .variants
                        .iter()
                        .filter_map(|(_, p)| p.as_ref().map(|t| LayoutNode::Type(t.clone())))
                        .collect(),
                    vec![],
                ))
            }
        },
        LayoutNode::MapEntry(k, v) => Ok((
            vec![
                LayoutNode::Type((**k).clone()),
                LayoutNode::Type((**v).clone()),
            ],
            vec![],
        )),
    }
}

fn node_label(node: &LayoutNode) -> String {
    match node {
        LayoutNode::Type(ty) => ty.to_string(),
        LayoutNode::MapEntry(k, v) => format!("MapEntry<{k}, {v}>"),
    }
}

fn detect_value_cycle(
    reachable: &BTreeSet<LayoutNode>,
    val_deps: &BTreeMap<LayoutNode, Vec<LayoutNode>>,
) -> Result<(), C11ExportError> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Color {
        Unvisited,
        Visiting,
        Visited,
    }

    fn dfs(
        u: &LayoutNode,
        val_deps: &BTreeMap<LayoutNode, Vec<LayoutNode>>,
        colors: &mut BTreeMap<LayoutNode, Color>,
        stack: &mut Vec<LayoutNode>,
    ) -> Result<(), C11ExportError> {
        colors.insert(u.clone(), Color::Visiting);
        stack.push(u.clone());
        if let Some(deps) = val_deps.get(u) {
            for v in deps {
                match colors.get(v).copied().unwrap_or(Color::Unvisited) {
                    Color::Visiting => {
                        let start = stack.iter().position(|n| n == v).unwrap_or(0);
                        let mut cycle: Vec<String> =
                            stack[start..].iter().map(node_label).collect();
                        cycle.push(node_label(v));
                        return Err(C11ExportError::CyclicValueLayout { cycle });
                    }
                    Color::Unvisited => dfs(v, val_deps, colors, stack)?,
                    Color::Visited => {}
                }
            }
        }
        stack.pop();
        colors.insert(u.clone(), Color::Visited);
        Ok(())
    }

    let mut colors = BTreeMap::new();
    let mut stack = Vec::new();
    for node in reachable {
        if colors.get(node).copied().unwrap_or(Color::Unvisited) == Color::Unvisited {
            dfs(node, val_deps, &mut colors, &mut stack)?;
        }
    }
    Ok(())
}

fn compute_sccs(
    reachable: &BTreeSet<LayoutNode>,
    val_deps: &BTreeMap<LayoutNode, Vec<LayoutNode>>,
    ptr_deps: &BTreeMap<LayoutNode, Vec<LayoutNode>>,
) -> BTreeMap<LayoutNode, usize> {
    struct Tarjan<'a> {
        val_deps: &'a BTreeMap<LayoutNode, Vec<LayoutNode>>,
        ptr_deps: &'a BTreeMap<LayoutNode, Vec<LayoutNode>>,
        index: usize,
        indices: BTreeMap<LayoutNode, usize>,
        lowlink: BTreeMap<LayoutNode, usize>,
        on_stack: BTreeSet<LayoutNode>,
        stack: Vec<LayoutNode>,
        scc_id: BTreeMap<LayoutNode, usize>,
        next_scc: usize,
    }

    impl<'a> Tarjan<'a> {
        fn strongconnect(&mut self, v: &LayoutNode) {
            let v_idx = self.index;
            self.indices.insert(v.clone(), v_idx);
            self.lowlink.insert(v.clone(), v_idx);
            self.index += 1;
            self.stack.push(v.clone());
            self.on_stack.insert(v.clone());

            let v_edges = self.val_deps.get(v).into_iter().flatten();
            let p_edges = self.ptr_deps.get(v).into_iter().flatten();
            for w in v_edges.chain(p_edges) {
                if !self.indices.contains_key(w) {
                    self.strongconnect(w);
                    let w_low = self.lowlink[w];
                    let v_low = self.lowlink[v];
                    if w_low < v_low {
                        self.lowlink.insert(v.clone(), w_low);
                    }
                } else if self.on_stack.contains(w) {
                    let w_idx = self.indices[w];
                    let v_low = self.lowlink[v];
                    if w_idx < v_low {
                        self.lowlink.insert(v.clone(), w_idx);
                    }
                }
            }

            if self.lowlink[v] == v_idx {
                let scc = self.next_scc;
                self.next_scc += 1;
                while let Some(w) = self.stack.pop() {
                    self.on_stack.remove(&w);
                    self.scc_id.insert(w.clone(), scc);
                    if &w == v {
                        break;
                    }
                }
            }
        }
    }

    let mut t = Tarjan {
        val_deps,
        ptr_deps,
        index: 0,
        indices: BTreeMap::new(),
        lowlink: BTreeMap::new(),
        on_stack: BTreeSet::new(),
        stack: Vec::new(),
        scc_id: BTreeMap::new(),
        next_scc: 0,
    };
    for node in reachable {
        if !t.indices.contains_key(node) {
            t.strongconnect(node);
        }
    }
    t.scc_id
}

fn topo_sort_dag(
    reachable: &BTreeSet<LayoutNode>,
    val_deps: &BTreeMap<LayoutNode, Vec<LayoutNode>>,
    ptr_deps: &BTreeMap<LayoutNode, Vec<LayoutNode>>,
    scc_ids: &BTreeMap<LayoutNode, usize>,
) -> Vec<LayoutNode> {
    fn visit(
        u: &LayoutNode,
        val_deps: &BTreeMap<LayoutNode, Vec<LayoutNode>>,
        ptr_deps: &BTreeMap<LayoutNode, Vec<LayoutNode>>,
        scc_ids: &BTreeMap<LayoutNode, usize>,
        visited: &mut BTreeSet<LayoutNode>,
        order: &mut Vec<LayoutNode>,
    ) {
        if !visited.insert(u.clone()) {
            return;
        }
        if let Some(vdeps) = val_deps.get(u) {
            for v in vdeps {
                visit(v, val_deps, ptr_deps, scc_ids, visited, order);
            }
        }
        if let Some(pdeps) = ptr_deps.get(u) {
            let u_scc = scc_ids[u];
            for v in pdeps {
                if scc_ids[v] != u_scc {
                    visit(v, val_deps, ptr_deps, scc_ids, visited, order);
                }
            }
        }
        order.push(u.clone());
    }

    let mut visited = BTreeSet::new();
    let mut order = Vec::with_capacity(reachable.len());
    for node in reachable {
        visit(node, val_deps, ptr_deps, scc_ids, &mut visited, &mut order);
    }
    order
}

fn node_depth(node: &LayoutNode) -> usize {
    match node {
        LayoutNode::Type(ty) => val_type_depth(ty),
        LayoutNode::MapEntry(k, v) => 1 + val_type_depth(k).max(val_type_depth(v)),
    }
}

fn val_type_depth(ty: &ValType) -> usize {
    match ty {
        ValType::Bool
        | ValType::Int
        | ValType::U64
        | ValType::Struct(_, _)
        | ValType::Enum(_, _) => 0,
        ValType::Tuple(ts) => 1 + ts.iter().map(val_type_depth).max().unwrap_or(0),
        ValType::Option(inner) | ValType::List(inner) | ValType::Checked { inner, .. } => {
            1 + val_type_depth(inner)
        }
        ValType::Map(k, v) => 2 + val_type_depth(k).max(val_type_depth(v)),
    }
}

fn canonical_node_repr(module: &SirModule, node: &LayoutNode) -> String {
    match node {
        LayoutNode::MapEntry(k, v) => format!(
            "MapEntry({}, {})",
            canonical_val_type(module, k),
            canonical_val_type(module, v)
        ),
        LayoutNode::Type(ty) => canonical_val_type(module, ty),
    }
}

fn canonical_val_type(module: &SirModule, ty: &ValType) -> String {
    match ty {
        ValType::Bool => "Bool".to_string(),
        ValType::Int => "Int".to_string(),
        ValType::U64 => "u64".to_string(),
        ValType::Tuple(ts) => {
            let parts: Vec<String> = ts.iter().map(|t| canonical_val_type(module, t)).collect();
            format!("Tuple({})", parts.join(","))
        }
        ValType::Option(inner) => format!("Option({})", canonical_val_type(module, inner)),
        ValType::List(elem) => format!("List({})", canonical_val_type(module, elem)),
        ValType::Map(k, v) => format!(
            "Map({},{})",
            canonical_val_type(module, k),
            canonical_val_type(module, v)
        ),
        ValType::Struct(sid, name) => {
            let fields = module
                .struct_decl(*sid)
                .map(|s| {
                    s.fields
                        .iter()
                        .map(|(f, _)| f.as_str())
                        .collect::<Vec<_>>()
                        .join(",")
                })
                .unwrap_or_default();
            format!("Struct({name}[{fields}])")
        }
        ValType::Enum(eid, name) => {
            let variants = module
                .enum_decl(*eid)
                .map(|e| {
                    e.variants
                        .iter()
                        .map(|(v, _)| v.as_str())
                        .collect::<Vec<_>>()
                        .join(",")
                })
                .unwrap_or_default();
            format!("Enum({name}[{variants}])")
        }
        ValType::Checked {
            inner, pred_name, ..
        } => {
            format!("Checked({},{pred_name})", canonical_val_type(module, inner))
        }
    }
}

fn fnv1a_32_hex(input: &str) -> String {
    let mut hash: u32 = 0x811c_9dc5;
    for b in input.as_bytes() {
        hash ^= u32::from(*b);
        hash = hash.wrapping_mul(0x0100_0193);
    }
    format!("{hash:08x}")
}

fn alloc_unique_type_names(
    prefix: &C11Prefix,
    base_slug: &str,
    canon_repr: &str,
    is_enum: bool,
    used_idents: &mut BTreeSet<String>,
) -> (String, String, String, String) {
    let mut slug = base_slug.to_string();
    let hash_suffix = fnv1a_32_hex(canon_repr);
    let mut attempt = 0usize;
    loop {
        let c_type = format!("{}_{}_t", prefix.lower, slug);
        let struct_tag = format!("{}_{}", prefix.lower, slug);
        let eq_fn = format!("{}_eq_{}", prefix.lower, slug);
        let tag_enum = is_enum.then(|| format!("{}_{}_tag_t", prefix.lower, slug));

        let mut collision = used_idents.contains(&c_type)
            || used_idents.contains(&struct_tag)
            || used_idents.contains(&eq_fn);
        if let Some(te) = &tag_enum
            && used_idents.contains(te)
        {
            collision = true;
        }
        if !collision {
            used_idents.insert(c_type.clone());
            used_idents.insert(struct_tag.clone());
            used_idents.insert(eq_fn.clone());
            if let Some(te) = tag_enum {
                used_idents.insert(te);
            }
            return (slug, c_type, struct_tag, eq_fn);
        }
        attempt += 1;
        slug = if attempt == 1 {
            format!("{base_slug}_{hash_suffix}")
        } else {
            format!("{base_slug}_{hash_suffix}_{attempt}")
        };
    }
}

fn assign_compound_node_names(
    module: &SirModule,
    prefix: &C11Prefix,
    node: &LayoutNode,
    needs_fwd: bool,
    used_idents: &mut BTreeSet<String>,
    types: &mut BTreeMap<LayoutNode, TypeCInfo>,
) {
    let base_slug = match node {
        LayoutNode::Type(ValType::Tuple(ts)) => {
            let parts: Vec<String> = ts
                .iter()
                .map(|t| types[&LayoutNode::Type(t.clone())].slug.clone())
                .collect();
            format!("tuple_{}", parts.join("_"))
        }
        LayoutNode::Type(ValType::Option(inner)) => {
            let islug = &types[&LayoutNode::Type((**inner).clone())].slug;
            format!("opt_{islug}")
        }
        LayoutNode::Type(ValType::List(elem)) => {
            let eslug = &types[&LayoutNode::Type((**elem).clone())].slug;
            format!("slice_{eslug}")
        }
        LayoutNode::MapEntry(k, v) => {
            let kslug = &types[&LayoutNode::Type((**k).clone())].slug;
            let vslug = &types[&LayoutNode::Type((**v).clone())].slug;
            format!("entry_{kslug}_{vslug}")
        }
        LayoutNode::Type(ValType::Map(k, v)) => {
            let kslug = &types[&LayoutNode::Type((**k).clone())].slug;
            let vslug = &types[&LayoutNode::Type((**v).clone())].slug;
            format!("map_{kslug}_{vslug}")
        }
        LayoutNode::Type(ValType::Checked {
            inner, pred_name, ..
        }) => {
            let pslug = sanitize_slug_part(pred_name);
            let islug = &types[&LayoutNode::Type((**inner).clone())].slug;
            format!("checked_{pslug}_{islug}")
        }
        _ => return,
    };

    let canon = canonical_node_repr(module, node);
    let (slug, c_type, struct_tag, eq_fn) =
        alloc_unique_type_names(prefix, &base_slug, &canon, false, used_idents);
    types.insert(
        node.clone(),
        TypeCInfo {
            c_type,
            struct_tag: needs_fwd.then_some(struct_tag),
            eq_fn: Some(eq_fn),
            slug,
            needs_fwd_decl: needs_fwd,
        },
    );
}
