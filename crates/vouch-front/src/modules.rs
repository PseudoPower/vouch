//! Module hierarchy construction and out-of-line `mod <name>;` file mounting.

use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};

use crate::ast::{FileAst, ItemAst, ModDeclAst, Visibility};
use crate::span::{DiagCode, Diagnostic, FileId, SourceMap, Span};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) struct ModId(pub u32);

impl ModId {
    pub const ROOT: ModId = ModId(0);
}

#[derive(Debug, Clone)]
pub(crate) struct ModItem<'a> {
    pub mod_id: ModId,
    pub item: &'a ItemAst,
}

#[derive(Debug, Clone)]
pub(crate) struct ModuleNode {
    pub id: ModId,
    pub parent: Option<ModId>,
    pub path: Vec<String>,
    /// Direct child `mod` declarations keyed by child module name.
    pub children: BTreeMap<String, (ModId, Visibility, Span)>,
}

#[derive(Debug)]
pub(crate) struct ModuleTree<'a> {
    pub modules: Vec<ModuleNode>,
    pub items: Vec<ModItem<'a>>,
}

pub(crate) fn canon_symbol_name(mod_path: &[String], raw_name: &str) -> String {
    if mod_path.is_empty() {
        raw_name.to_string()
    } else {
        format!("{}__{raw_name}", mod_path.join("__"))
    }
}

/// Normalize a path lexically (collapsing `.` and redundant `..`, dropping leading `./`)
/// so virtual and disk paths compare consistently.
fn normalize_lexical(path: &Path) -> PathBuf {
    let mut out = PathBuf::new();
    for comp in path.components() {
        match comp {
            Component::CurDir => {}
            Component::ParentDir => {
                if !out.pop() {
                    out.push(Component::ParentDir);
                }
            }
            other => out.push(other),
        }
    }
    out
}

fn dir_key(dir: &Path) -> PathBuf {
    normalize_lexical(dir)
}

fn file_match_keys(name: &str) -> Vec<PathBuf> {
    let p = Path::new(name);
    let mut keys = vec![normalize_lexical(p)];
    if let Ok(canon) = std::fs::canonicalize(p) {
        let norm_canon = normalize_lexical(&canon);
        if !keys.contains(&norm_canon) {
            keys.push(norm_canon);
        }
    }
    keys
}

fn lookup_file_idx(
    path_to_file_idxs: &BTreeMap<PathBuf, Vec<usize>>,
    cand: &Path,
) -> Option<usize> {
    if let Some(&idx) = path_to_file_idxs.get(cand).and_then(|v| v.first()) {
        return Some(idx);
    }
    if let Ok(canon) = std::fs::canonicalize(cand) {
        let norm = normalize_lexical(&canon);
        if let Some(&idx) = path_to_file_idxs.get(&norm).and_then(|v| v.first()) {
            return Some(idx);
        }
    }
    None
}

fn candidate_paths_for_mod(
    search_dirs: &[PathBuf],
    mod_name: &str,
) -> (Vec<PathBuf>, Vec<PathBuf>) {
    let mut file_candidates = Vec::new();
    let mut dir_mod_candidates = Vec::new();
    for dir in search_dirs {
        let f_cand = if dir.as_os_str().is_empty() {
            PathBuf::from(format!("{mod_name}.vch"))
        } else {
            dir.join(format!("{mod_name}.vch"))
        };
        let d_cand = if dir.as_os_str().is_empty() {
            PathBuf::from(mod_name).join("mod.vch")
        } else {
            dir.join(mod_name).join("mod.vch")
        };
        file_candidates.push(normalize_lexical(&f_cand));
        dir_mod_candidates.push(normalize_lexical(&d_cand));
    }
    (file_candidates, dir_mod_candidates)
}

fn source_dir_for_file(file_name: &str, is_mod_rs_style: bool) -> Vec<PathBuf> {
    let p = Path::new(file_name);
    let mut dirs = Vec::new();
    let parent = p.parent().unwrap_or_else(|| Path::new(""));
    let base = if is_mod_rs_style {
        dir_key(parent)
    } else {
        let stem = p
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("")
            .to_string();
        if parent.as_os_str().is_empty() {
            PathBuf::from(stem)
        } else {
            dir_key(&parent.join(stem))
        }
    };
    dirs.push(base.clone());
    if let Ok(canon_parent) = std::fs::canonicalize(if parent.as_os_str().is_empty() {
        Path::new(".")
    } else {
        parent
    }) {
        let extra = if is_mod_rs_style {
            normalize_lexical(&canon_parent)
        } else {
            let stem = p.file_stem().and_then(|s| s.to_str()).unwrap_or("");
            normalize_lexical(&canon_parent.join(stem))
        };
        if !dirs.contains(&extra) {
            dirs.push(extra);
        }
    }
    dirs
}

fn root_search_dirs_for_file(file_name: &str) -> Vec<PathBuf> {
    let p = Path::new(file_name);
    let parent = p.parent().unwrap_or_else(|| Path::new(""));
    let mut dirs = vec![dir_key(parent)];
    if let Ok(canon_parent) = std::fs::canonicalize(if parent.as_os_str().is_empty() {
        Path::new(".")
    } else {
        parent
    }) {
        let norm = normalize_lexical(&canon_parent);
        if !dirs.contains(&norm) {
            dirs.push(norm);
        }
    }
    dirs
}

pub(crate) fn build_module_tree<'a>(
    files: &'a [FileAst],
    sources: Option<&SourceMap>,
    diags: &mut Vec<Diagnostic>,
) -> ModuleTree<'a> {
    let mut modules = vec![ModuleNode {
        id: ModId::ROOT,
        parent: None,
        path: Vec::new(),
        children: BTreeMap::new(),
    }];

    // Pre-index source files by normalized lexical + canonical paths.
    let mut path_to_file_idxs: BTreeMap<PathBuf, Vec<usize>> = BTreeMap::new();
    if let Some(sm) = sources {
        for idx in 0..files.len() {
            if let Some(sf) = sm.file(FileId(idx as u32)) {
                for key in file_match_keys(&sf.name) {
                    path_to_file_idxs.entry(key).or_default().push(idx);
                }
            }
        }
    }

    // Track files already mounted by an out-of-line `mod <name>;` so we avoid double mounting
    // and know which files remain at root.
    let mut claimed_files: BTreeMap<usize, (ModId, Span)> = BTreeMap::new();
    let mut active_file_stack: Vec<usize> = Vec::new();
    let mut collected_items: Vec<ModItem<'a>> = Vec::new();

    // Pre-scan root files first to discover which files are mounted as out-of-line modules.
    // Note: if file A mounts file B and file B also appears in `files`, B is claimed and
    // excluded from root. To handle arbitrary ordering in `files` (e.g. directory listing
    // putting `b.vch` before `main.vch`), we recursively discover all mounted file indices first.
    let mut discovered_mounts: BTreeSet<usize> = BTreeSet::new();
    if let Some(sm) = sources {
        discover_mounted_files(
            files,
            sm,
            &path_to_file_idxs,
            &mut discovered_mounts,
            &mut BTreeSet::new(),
        );
    }

    struct Ctx<'s, 'a> {
        files: &'a [FileAst],
        sources: Option<&'s SourceMap>,
        path_to_file_idxs: &'s BTreeMap<PathBuf, Vec<usize>>,
        modules: &'s mut Vec<ModuleNode>,
        claimed_files: &'s mut BTreeMap<usize, (ModId, Span)>,
        active_file_stack: &'s mut Vec<usize>,
        items: &'s mut Vec<ModItem<'a>>,
        diags: &'s mut Vec<Diagnostic>,
    }

    fn process_items<'s, 'a>(
        ctx: &mut Ctx<'s, 'a>,
        mod_id: ModId,
        file_id: FileId,
        search_dirs: &[PathBuf],
        ast_items: &'a [ItemAst],
    ) {
        for item in ast_items {
            match item {
                ItemAst::Mod(m) => {
                    process_mod_decl(ctx, mod_id, file_id, search_dirs, m);
                }
                other => {
                    ctx.items.push(ModItem {
                        mod_id,
                        item: other,
                    });
                }
            }
        }
    }

    fn process_mod_decl<'s, 'a>(
        ctx: &mut Ctx<'s, 'a>,
        parent_mod: ModId,
        decl_file_id: FileId,
        parent_search_dirs: &[PathBuf],
        m: &'a ModDeclAst,
    ) {
        if matches!(m.name.as_str(), "self" | "super" | "crate") {
            ctx.diags.push(Diagnostic::new(
                DiagCode::E0102ParseError,
                format!("module name '{}' is reserved", m.name),
                Some(m.name_span),
            ));
            return;
        }
        if let Some((_, _, prev_span)) = ctx.modules[parent_mod.0 as usize].children.get(&m.name) {
            let _ = prev_span;
            ctx.diags.push(Diagnostic::new(
                DiagCode::E0201DuplicateSymbol,
                format!("duplicate module declaration '{}'", m.name),
                Some(m.name_span),
            ));
            return;
        }

        let child_id = ModId(ctx.modules.len() as u32);
        let mut child_path = ctx.modules[parent_mod.0 as usize].path.clone();
        child_path.push(m.name.clone());
        ctx.modules.push(ModuleNode {
            id: child_id,
            parent: Some(parent_mod),
            path: child_path,
            children: BTreeMap::new(),
        });
        ctx.modules[parent_mod.0 as usize]
            .children
            .insert(m.name.clone(), (child_id, m.vis, m.name_span));

        match &m.items {
            Some(inline_items) => {
                let child_dirs: Vec<PathBuf> = parent_search_dirs
                    .iter()
                    .map(|d| {
                        if d.as_os_str().is_empty() {
                            PathBuf::from(&m.name)
                        } else {
                            normalize_lexical(&d.join(&m.name))
                        }
                    })
                    .collect();
                process_items(ctx, child_id, decl_file_id, &child_dirs, inline_items);
            }
            None => {
                let Some(sm) = ctx.sources else {
                    ctx.diags.push(Diagnostic::new(
                        DiagCode::E0202UnknownSymbol,
                        format!(
                            "cannot resolve out-of-line `mod {};` without named source files",
                            m.name
                        ),
                        Some(m.span),
                    ));
                    return;
                };
                let (file_cands, dir_cands) = candidate_paths_for_mod(parent_search_dirs, &m.name);
                let mut matched_file: Option<(usize, bool)> = None;
                let mut matched_dir_mod: Option<usize> = None;

                for cand in &file_cands {
                    if let Some(i) = lookup_file_idx(ctx.path_to_file_idxs, cand) {
                        matched_file = Some((i, false));
                        break;
                    }
                }
                for cand in &dir_cands {
                    if let Some(i) = lookup_file_idx(ctx.path_to_file_idxs, cand) {
                        matched_dir_mod = Some(i);
                        break;
                    }
                }

                let (target_idx, is_mod_rs) = match (matched_file, matched_dir_mod) {
                    (Some((f1, _)), Some(f2)) if f1 != f2 => {
                        ctx.diags.push(Diagnostic::new(
                            DiagCode::E0201DuplicateSymbol,
                            format!(
                                "ambiguous out-of-line module `mod {};`: found both `{}.vch` and `{}/mod.vch`",
                                m.name, m.name, m.name
                            ),
                            Some(m.span),
                        ));
                        return;
                    }
                    (Some((f1, is_m)), _) => (f1, is_m),
                    (None, Some(f2)) => (f2, true),
                    (None, None) => {
                        ctx.diags.push(Diagnostic::new(
                            DiagCode::E0202UnknownSymbol,
                            format!(
                                "file not found for out-of-line module `mod {};` (expected `{}` or `{}`)",
                                m.name,
                                file_cands
                                    .first()
                                    .map(|p| p.display().to_string())
                                    .unwrap_or_else(|| format!("{}.vch", m.name)),
                                dir_cands
                                    .first()
                                    .map(|p| p.display().to_string())
                                    .unwrap_or_else(|| format!("{}/mod.vch", m.name)),
                            ),
                            Some(m.span),
                        ));
                        return;
                    }
                };

                if ctx.active_file_stack.contains(&target_idx) {
                    ctx.diags.push(Diagnostic::new(
                        DiagCode::E0219ModuleCycle,
                        format!("cyclic out-of-line `mod {};` inclusion", m.name),
                        Some(m.span),
                    ));
                    return;
                }
                if let Some((_, prev_span)) = ctx.claimed_files.get(&target_idx) {
                    let _ = prev_span;
                    let target_name = sm
                        .file(FileId(target_idx as u32))
                        .map(|f| f.name.as_str())
                        .unwrap_or("<file>");
                    ctx.diags.push(Diagnostic::new(
                        DiagCode::E0201DuplicateSymbol,
                        format!(
                            "file '{target_name}' is already mounted by another `mod` declaration"
                        ),
                        Some(m.span),
                    ));
                    return;
                }

                ctx.claimed_files.insert(target_idx, (child_id, m.span));
                ctx.active_file_stack.push(target_idx);
                let target_file_id = FileId(target_idx as u32);
                let target_name = sm
                    .file(target_file_id)
                    .map(|f| f.name.as_str())
                    .unwrap_or("");
                let child_dirs = source_dir_for_file(target_name, is_mod_rs);
                process_items(
                    ctx,
                    child_id,
                    target_file_id,
                    &child_dirs,
                    &ctx.files[target_idx].items,
                );
                ctx.active_file_stack.pop();
            }
        }
    }

    let mut ctx = Ctx {
        files,
        sources,
        path_to_file_idxs: &path_to_file_idxs,
        modules: &mut modules,
        claimed_files: &mut claimed_files,
        active_file_stack: &mut active_file_stack,
        items: &mut collected_items,
        diags,
    };

    let mut processed_roots: BTreeSet<usize> = BTreeSet::new();
    for (idx, file) in files.iter().enumerate() {
        if discovered_mounts.contains(&idx) || ctx.claimed_files.contains_key(&idx) {
            continue;
        }
        processed_roots.insert(idx);
        let fid = FileId(idx as u32);
        let search_dirs = sources
            .and_then(|sm| sm.file(fid))
            .map(|sf| root_search_dirs_for_file(&sf.name))
            .unwrap_or_else(|| vec![PathBuf::new()]);
        ctx.active_file_stack.push(idx);
        process_items(&mut ctx, ModId::ROOT, fid, &search_dirs, &file.items);
        ctx.active_file_stack.pop();
    }

    for (idx, file) in files.iter().enumerate() {
        if processed_roots.contains(&idx) || ctx.claimed_files.contains_key(&idx) {
            continue;
        }
        let fid = FileId(idx as u32);
        let search_dirs = sources
            .and_then(|sm| sm.file(fid))
            .map(|sf| root_search_dirs_for_file(&sf.name))
            .unwrap_or_else(|| vec![PathBuf::new()]);
        ctx.active_file_stack.push(idx);
        process_items(&mut ctx, ModId::ROOT, fid, &search_dirs, &file.items);
        ctx.active_file_stack.pop();
    }

    ModuleTree {
        modules,
        items: collected_items,
    }
}

fn discover_mounted_files(
    files: &[FileAst],
    sm: &SourceMap,
    path_to_file_idxs: &BTreeMap<PathBuf, Vec<usize>>,
    mounted: &mut BTreeSet<usize>,
    visited_scans: &mut BTreeSet<(usize, bool)>,
) {
    struct DiscoverCtx<'a> {
        files: &'a [FileAst],
        sm: &'a SourceMap,
        path_to_file_idxs: &'a BTreeMap<PathBuf, Vec<usize>>,
        mounted: &'a mut BTreeSet<usize>,
        visited_scans: &'a mut BTreeSet<(usize, bool)>,
        active_stack: Vec<usize>,
    }

    fn scan_items(ctx: &mut DiscoverCtx<'_>, search_dirs: &[PathBuf], items: &[ItemAst]) {
        for item in items {
            let ItemAst::Mod(m) = item else {
                continue;
            };
            match &m.items {
                Some(inner) => {
                    let child_dirs: Vec<PathBuf> = search_dirs
                        .iter()
                        .map(|d| {
                            if d.as_os_str().is_empty() {
                                PathBuf::from(&m.name)
                            } else {
                                normalize_lexical(&d.join(&m.name))
                            }
                        })
                        .collect();
                    scan_items(ctx, &child_dirs, inner);
                }
                None => {
                    let (file_cands, dir_cands) = candidate_paths_for_mod(search_dirs, &m.name);
                    let mut target: Option<(usize, bool)> = None;
                    for cand in &file_cands {
                        if let Some(i) = lookup_file_idx(ctx.path_to_file_idxs, cand) {
                            target = Some((i, false));
                            break;
                        }
                    }
                    if target.is_none() {
                        for cand in &dir_cands {
                            if let Some(i) = lookup_file_idx(ctx.path_to_file_idxs, cand) {
                                target = Some((i, true));
                                break;
                            }
                        }
                    }
                    if let Some((idx, is_mod_rs)) = target {
                        if ctx.active_stack.contains(&idx) {
                            continue;
                        }
                        ctx.mounted.insert(idx);
                        let is_mounted_non_mod_rs = !is_mod_rs;
                        if ctx.visited_scans.insert((idx, is_mounted_non_mod_rs)) {
                            ctx.active_stack.push(idx);
                            let fname = ctx
                                .sm
                                .file(FileId(idx as u32))
                                .map(|f| f.name.as_str())
                                .unwrap_or("");
                            let child_dirs = source_dir_for_file(fname, is_mod_rs);
                            scan_items(ctx, &child_dirs, &ctx.files[idx].items);
                            ctx.active_stack.pop();
                        }
                    }
                }
            }
        }
    }

    let mut dctx = DiscoverCtx {
        files,
        sm,
        path_to_file_idxs,
        mounted,
        visited_scans,
        active_stack: Vec::new(),
    };

    for (idx, file) in files.iter().enumerate() {
        if dctx.mounted.contains(&idx) || !dctx.visited_scans.insert((idx, false)) {
            continue;
        }
        dctx.active_stack.push(idx);
        let fname = sm
            .file(FileId(idx as u32))
            .map(|f| f.name.as_str())
            .unwrap_or("");
        let search_dirs = root_search_dirs_for_file(fname);
        scan_items(&mut dctx, &search_dirs, &file.items);
        dctx.active_stack.pop();
    }
}
