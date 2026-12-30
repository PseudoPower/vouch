#![forbid(unsafe_code)]

//! Safe Rust code generator from Verified Execution IR (`vouch-vir`).
//!
//! This crate depends exclusively on `vouch-vir` (no dependency on `vouch-sir`,
//! `vouch-front`, or `vouch-kernel`). Generated Rust code always carries
//! `#![forbid(unsafe_code)]`, uses `vouch_rt` for arbitrary-precision `Int`
//! and checked fixed-width arithmetic, uses `BTreeMap` exclusively for
//! deterministic map iteration, and faithfully reproduces the candidate's own
//! control flow (never injecting silent rollback wrappers for `inout` params).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt::{self, Write as _};
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vouch_vir::{
    VirBinOp, VirCallArg, VirContainerOp, VirEnumDecl, VirExpr, VirFn, VirIntRepr, VirModule,
    VirPassMode, VirPattern, VirStmt, VirStructDecl, VirType, VirUnaryOp,
};

/// Emit standalone, `#![forbid(unsafe_code)]` Rust source code for `module`.
pub fn emit_rust(module: &VirModule) -> String {
    let mut emitter = RustEmitter::new(module);
    emitter.emit_module();
    emitter.out
}

/// Captured result of running a compiled generated-Rust test harness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct RustRunOutput {
    pub stdout: String,
    pub stderr: String,
    pub exit_code: i32,
}

/// Failure modes for compiling or executing generated Rust code via `rustc`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum RustCompileError {
    VouchRtNotFound {
        searched: Vec<PathBuf>,
    },
    Io(String),
    CompileFailed {
        stage: String,
        stderr: String,
        exit_code: Option<i32>,
    },
}

impl fmt::Display for RustCompileError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            RustCompileError::VouchRtNotFound { searched } => {
                write!(f, "could not locate compiled libvouch_rt.rlib; searched: ")?;
                for (idx, p) in searched.iter().enumerate() {
                    if idx > 0 {
                        write!(f, ", ")?;
                    }
                    write!(f, "{}", p.display())?;
                }
                Ok(())
            }
            RustCompileError::Io(msg) => write!(f, "I/O error: {msg}"),
            RustCompileError::CompileFailed {
                stage,
                stderr,
                exit_code,
            } => write!(
                f,
                "rustc failed during {stage} (exit {:?}):\n{stderr}",
                exit_code
            ),
        }
    }
}

impl std::error::Error for RustCompileError {}

/// Resolved `libvouch_rt.rlib` path plus `-L dependency=` search directories.
struct VouchRtLinkInfo {
    rlib_path: PathBuf,
    dep_dirs: Vec<PathBuf>,
}

/// Compile `generated_source` as a standalone `--crate-type lib` crate (`vouch_gen`)
/// using `rustc --edition 2024 -D warnings`, linking against `vouch_rt`.
///
/// Returns the `deps` directory (or profile `build` directory) used so callers
/// can link downstream binaries.
pub fn compile_rust_lib(
    generated_source: &str,
    out_rlib: &Path,
    deps_dir: Option<&Path>,
) -> Result<PathBuf, RustCompileError> {
    let link_info = find_vouch_rt_link_info(deps_dir)?;
    compile_rust_lib_with_link_info(generated_source, out_rlib, &link_info)?;
    Ok(link_info
        .rlib_path
        .parent()
        .unwrap_or_else(|| Path::new("."))
        .to_path_buf())
}

fn compile_rust_lib_with_link_info(
    generated_source: &str,
    out_rlib: &Path,
    link_info: &VouchRtLinkInfo,
) -> Result<(), RustCompileError> {
    let src_path = out_rlib.with_extension("rs");
    std::fs::write(&src_path, generated_source)
        .map_err(|e| RustCompileError::Io(format!("writing {}: {e}", src_path.display())))?;

    let mut cmd = Command::new("rustc");
    cmd.arg("--edition")
        .arg("2024")
        .arg("--crate-type")
        .arg("lib")
        .arg("--crate-name")
        .arg("vouch_gen")
        .arg("-D")
        .arg("warnings")
        .arg("--extern")
        .arg(format!("vouch_rt={}", link_info.rlib_path.display()));
    for dir in &link_info.dep_dirs {
        cmd.arg("-L").arg(format!("dependency={}", dir.display()));
    }
    let output = cmd
        .arg(&src_path)
        .arg("-o")
        .arg(out_rlib)
        .output()
        .map_err(|e| RustCompileError::Io(format!("spawning rustc: {e}")))?;

    if !output.status.success() {
        return Err(RustCompileError::CompileFailed {
            stage: "generated library compilation".to_string(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
            exit_code: output.status.code(),
        });
    }

    Ok(())
}

/// Compile `generated_source` standalone as `vouch_gen` (`rustc --edition 2024 -D warnings`),
/// then compile and execute `harness_source` linked against `vouch_gen` and `vouch_rt`.
///
/// `harness_source` can import generated items via `use vouch_gen::*;` and runtime helpers
/// via `use vouch_rt::*;`.
pub fn compile_and_run_rust_harness(
    generated_source: &str,
    harness_source: &str,
) -> Result<RustRunOutput, RustCompileError> {
    compile_and_run_rust_harness_with_deps(generated_source, harness_source, None)
}

/// Like [`compile_and_run_rust_harness`], with an optional explicit `deps` or profile
/// directory containing compiled `vouch_rt` artifacts.
pub fn compile_and_run_rust_harness_with_deps(
    generated_source: &str,
    harness_source: &str,
    deps_dir: Option<&Path>,
) -> Result<RustRunOutput, RustCompileError> {
    let temp_dir = TempDirGuard::new("vouch_codegen_rust")?;
    let gen_rlib = temp_dir.path().join("libvouch_gen.rlib");
    let link_info = find_vouch_rt_link_info(deps_dir)?;
    compile_rust_lib_with_link_info(generated_source, &gen_rlib, &link_info)?;

    let harness_rs = temp_dir.path().join("harness.rs");
    let harness_bin = temp_dir.path().join("harness_bin");
    std::fs::write(&harness_rs, harness_source)
        .map_err(|e| RustCompileError::Io(format!("writing {}: {e}", harness_rs.display())))?;

    let mut cmd = Command::new("rustc");
    cmd.arg("--edition")
        .arg("2024")
        .arg("-D")
        .arg("warnings")
        .arg("--extern")
        .arg(format!("vouch_gen={}", gen_rlib.display()))
        .arg("--extern")
        .arg(format!("vouch_rt={}", link_info.rlib_path.display()));
    for dir in &link_info.dep_dirs {
        cmd.arg("-L").arg(format!("dependency={}", dir.display()));
    }
    let compile_out = cmd
        .arg(&harness_rs)
        .arg("-o")
        .arg(&harness_bin)
        .output()
        .map_err(|e| RustCompileError::Io(format!("spawning rustc for harness: {e}")))?;

    if !compile_out.status.success() {
        return Err(RustCompileError::CompileFailed {
            stage: "harness compilation".to_string(),
            stderr: String::from_utf8_lossy(&compile_out.stderr).into_owned(),
            exit_code: compile_out.status.code(),
        });
    }

    let run_out = Command::new(&harness_bin)
        .output()
        .map_err(|e| RustCompileError::Io(format!("running compiled harness: {e}")))?;

    Ok(RustRunOutput {
        stdout: String::from_utf8_lossy(&run_out.stdout).into_owned(),
        stderr: String::from_utf8_lossy(&run_out.stderr).into_owned(),
        exit_code: run_out.status.code().unwrap_or(-1),
    })
}

fn find_vouch_rt_link_info(
    explicit_dir: Option<&Path>,
) -> Result<VouchRtLinkInfo, RustCompileError> {
    let mut profile_dirs: Vec<PathBuf> = Vec::new();
    let mut flat_deps_dirs: Vec<PathBuf> = Vec::new();

    let mut push_profile = |p: PathBuf| {
        if !profile_dirs.contains(&p) {
            profile_dirs.push(p);
        }
    };
    let mut push_flat = |p: PathBuf| {
        if !flat_deps_dirs.contains(&p) {
            flat_deps_dirs.push(p);
        }
    };

    if let Some(dir) = explicit_dir {
        push_flat(dir.to_path_buf());
        push_profile(dir.to_path_buf());
        if let Some(parent) = dir.parent() {
            push_profile(parent.to_path_buf());
        }
    }

    if let Ok(exe) = std::env::current_exe() {
        // Classic layout: `<target>/<profile>/deps/<bin>` or `<target>/<profile>/<bin>`
        // Cargo 1.100+ layout: `<target>/<profile>/build/<pkg>/<hash>/out/<bin>`
        if let Some(exe_dir) = exe.parent() {
            if exe_dir.file_name().is_some_and(|n| n == "deps") {
                push_flat(exe_dir.to_path_buf());
                if let Some(prof) = exe_dir.parent() {
                    push_profile(prof.to_path_buf());
                }
            } else {
                push_flat(exe_dir.join("deps"));
                push_profile(exe_dir.to_path_buf());
            }
        }
        for anc in exe.ancestors() {
            if anc.file_name().is_some_and(|n| n == "build")
                && let Some(prof) = anc.parent()
            {
                push_profile(prof.to_path_buf());
                break;
            }
        }
    }

    if let Ok(target_dir) = std::env::var("CARGO_TARGET_DIR") {
        let td = PathBuf::from(target_dir);
        for prof in ["debug", "release"] {
            let pd = td.join(prof);
            push_flat(pd.join("deps"));
            push_profile(pd);
        }
    }

    for root in [
        option_env!("CARGO_MANIFEST_DIR").map(PathBuf::from),
        std::env::current_dir().ok(),
    ]
    .into_iter()
    .flatten()
    {
        for anc in root.ancestors() {
            for prof in ["debug", "release"] {
                let pd = anc.join("target").join(prof);
                if pd.is_dir() {
                    push_flat(pd.join("deps"));
                    push_profile(pd);
                }
            }
        }
    }

    // 1. Check classic flat `deps/` directories first.
    for dir in &flat_deps_dirs {
        if let Some(rlib) = find_newest_vouch_rt_in_dir(dir) {
            return Ok(VouchRtLinkInfo {
                rlib_path: rlib,
                dep_dirs: vec![dir.clone()],
            });
        }
    }

    // 2. Check Cargo fine-grained `build/<pkg>/<hash>/out/` directories.
    for prof_dir in &profile_dirs {
        let build_dir = prof_dir.join("build");
        if let Some(info) = find_vouch_rt_in_build_dir(&build_dir) {
            return Ok(info);
        }
    }

    let mut searched = flat_deps_dirs;
    for pd in profile_dirs {
        let bd = pd.join("build");
        if !searched.contains(&bd) {
            searched.push(bd);
        }
    }
    Err(RustCompileError::VouchRtNotFound { searched })
}

fn find_vouch_rt_in_build_dir(build_dir: &Path) -> Option<VouchRtLinkInfo> {
    let rt_pkg_dir = build_dir.join("vouch-rt");
    if !rt_pkg_dir.is_dir() {
        return None;
    }

    let mut candidates: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
    for unit_entry in std::fs::read_dir(&rt_pkg_dir).ok()?.flatten() {
        let out_dir = unit_entry.path().join("out");
        if let Some(rlib) = find_newest_vouch_rt_in_dir(&out_dir) {
            let mtime = std::fs::metadata(&rlib)
                .and_then(|m| m.modified())
                .unwrap_or(std::time::UNIX_EPOCH);
            candidates.push((mtime, rlib));
        }
    }
    candidates.sort_by_key(|a| std::cmp::Reverse(a.0));
    let rlib_path = candidates.into_iter().next().map(|(_, p)| p)?;

    // Collect every `<build>/<pkg>/<hash>/out` directory containing compiled library artifacts.
    let mut dep_dirs = Vec::new();
    if let Ok(pkgs) = std::fs::read_dir(build_dir) {
        for pkg in pkgs.flatten() {
            let pkg_path = pkg.path();
            if !pkg_path.is_dir() {
                continue;
            }
            if let Ok(units) = std::fs::read_dir(&pkg_path) {
                for unit in units.flatten() {
                    let out_dir = unit.path().join("out");
                    if dir_has_compiled_lib(&out_dir) {
                        dep_dirs.push(out_dir);
                    }
                }
            }
        }
    }
    dep_dirs.sort();
    Some(VouchRtLinkInfo {
        rlib_path,
        dep_dirs,
    })
}

fn dir_has_compiled_lib(dir: &Path) -> bool {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return false;
    };
    for entry in entries.flatten() {
        if let Some(name) = entry.file_name().to_str()
            && name.starts_with("lib")
            && (name.ends_with(".rlib")
                || name.ends_with(".dylib")
                || name.ends_with(".so")
                || name.ends_with(".dll"))
        {
            return true;
        }
    }
    false
}

fn find_newest_vouch_rt_in_dir(dir: &Path) -> Option<PathBuf> {
    let entries = std::fs::read_dir(dir).ok()?;
    let mut matches: Vec<(std::time::SystemTime, PathBuf)> = Vec::new();
    for entry in entries.flatten() {
        let path = entry.path();
        if let Some(name) = path.file_name().and_then(|n| n.to_str())
            && (name == "libvouch_rt.rlib"
                || (name.starts_with("libvouch_rt-") && name.ends_with(".rlib")))
        {
            let mtime = entry
                .metadata()
                .and_then(|m| m.modified())
                .unwrap_or(std::time::UNIX_EPOCH);
            matches.push((mtime, path));
        }
    }
    matches.sort_by_key(|a| std::cmp::Reverse(a.0));
    matches.into_iter().next().map(|(_, p)| p)
}

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Result<Self, RustCompileError> {
        static COUNTER: AtomicU64 = AtomicU64::new(0);
        let id = COUNTER.fetch_add(1, Ordering::Relaxed);
        let pid = std::process::id();
        let path = std::env::temp_dir().join(format!("{prefix}_{pid}_{id}"));
        std::fs::create_dir_all(&path)
            .map_err(|e| RustCompileError::Io(format!("creating {}: {e}", path.display())))?;
        Ok(Self { path })
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_dir_all(&self.path);
    }
}

// ---------------------------------------------------------------------------
// Rust emitter implementation
// ---------------------------------------------------------------------------

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum VarBindingKind {
    Owned,
    SharedRef,
    MutRef,
}

#[derive(Debug, Clone)]
struct VarInfo {
    kind: VarBindingKind,
    ty: Option<VirType>,
}

struct RustEmitter<'a> {
    module: &'a VirModule,
    out: String,
    scopes: Vec<BTreeMap<String, VarInfo>>,
    fresh_counter: usize,
}

impl<'a> RustEmitter<'a> {
    fn new(module: &'a VirModule) -> Self {
        Self {
            module,
            out: String::new(),
            scopes: Vec::new(),
            fresh_counter: 0,
        }
    }

    fn fresh_name(&mut self, prefix: &str) -> String {
        let id = self.fresh_counter;
        self.fresh_counter += 1;
        format!("__{prefix}_{id}")
    }

    fn push_scope(&mut self) {
        self.scopes.push(BTreeMap::new());
    }

    fn pop_scope(&mut self) {
        self.scopes.pop();
    }

    fn bind_var(&mut self, name: &str, kind: VarBindingKind, ty: Option<VirType>) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(name.to_string(), VarInfo { kind, ty });
        }
    }

    fn lookup_var(&self, name: &str) -> Option<&VarInfo> {
        for scope in self.scopes.iter().rev() {
            if let Some(info) = scope.get(name) {
                return Some(info);
            }
        }
        None
    }

    fn emit_module(&mut self) {
        self.out.push_str("#![forbid(unsafe_code)]\n");
        self.out.push_str(
            "#![allow(unused_imports, unused_variables, unused_mut, unused_parens, dead_code, unreachable_code)]\n\n",
        );
        self.out.push_str("use vouch_rt::*;\n");

        for s in &self.module.structs {
            self.out.push('\n');
            self.emit_struct(s);
        }

        for e in &self.module.enums {
            self.out.push('\n');
            self.emit_enum(e);
        }

        for f in &self.module.functions {
            self.out.push('\n');
            self.emit_fn(f);
        }
    }

    fn emit_struct(&mut self, s: &VirStructDecl) {
        self.out
            .push_str("#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]\n");
        let vis = if s.is_pub { "pub " } else { "" };
        let _ = writeln!(self.out, "{vis}struct {} {{", rust_ident(&s.name));
        for (fname, fty) in &s.fields {
            let _ = writeln!(
                self.out,
                "    {vis}{}: {},",
                rust_ident(fname),
                format_type(fty)
            );
        }
        self.out.push_str("}\n");
    }

    fn emit_enum(&mut self, e: &VirEnumDecl) {
        self.out
            .push_str("#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]\n");
        let vis = if e.is_pub { "pub " } else { "" };
        let _ = writeln!(self.out, "{vis}enum {} {{", rust_ident(&e.name));
        for (vname, payload) in &e.variants {
            match payload {
                Some(ty) => {
                    let _ = writeln!(self.out, "    {}({}),", rust_ident(vname), format_type(ty));
                }
                None => {
                    let _ = writeln!(self.out, "    {},", rust_ident(vname));
                }
            }
        }
        self.out.push_str("}\n");
    }

    fn emit_fn(&mut self, f: &VirFn) {
        self.fresh_counter = 0;
        let mut mutated_vars = BTreeSet::new();
        collect_mutated_vars_expr(&f.body, &mut mutated_vars);

        let vis = if f.is_pub { "pub " } else { "" };
        let _ = write!(self.out, "{vis}fn {}(", rust_ident(&f.name));
        for (idx, p) in f.params.iter().enumerate() {
            if idx > 0 {
                self.out.push_str(", ");
            }
            let pname = rust_ident(&p.name);
            let pty = format_type(&p.ty);
            match p.mode {
                VirPassMode::ByVal => {
                    let mut_kw = if mutated_vars.contains(&p.name) {
                        "mut "
                    } else {
                        ""
                    };
                    let _ = write!(self.out, "{mut_kw}{pname}: {pty}");
                }
                VirPassMode::ByRef => {
                    let _ = write!(self.out, "{pname}: &{pty}");
                }
                VirPassMode::InOutMut => {
                    let _ = write!(self.out, "{pname}: &mut {pty}");
                }
            }
        }
        if f.ret_ty == VirType::Unit {
            self.out.push_str(") {\n");
        } else {
            let _ = writeln!(self.out, ") -> {} {{", format_type(&f.ret_ty));
        }

        self.push_scope();
        for p in &f.params {
            let kind = match p.mode {
                VirPassMode::ByVal => VarBindingKind::Owned,
                VirPassMode::ByRef => VarBindingKind::SharedRef,
                VirPassMode::InOutMut => VarBindingKind::MutRef,
            };
            self.bind_var(&p.name, kind, Some(p.ty.clone()));
        }

        let body_str = match &f.body {
            VirExpr::Block { stmts, tail } => self.emit_block_contents(stmts, tail.as_deref(), 1),
            VirExpr::Unit if f.ret_ty == VirType::Unit => String::new(),
            other => {
                let expr_code = self.emit_expr_owned(other, 1);
                format!("    {expr_code}\n")
            }
        };
        self.out.push_str(&body_str);

        self.pop_scope();
        self.out.push_str("}\n");
    }

    fn emit_block_contents(
        &mut self,
        stmts: &[VirStmt],
        tail: Option<&VirExpr>,
        indent: usize,
    ) -> String {
        let mut buf = String::new();
        self.push_scope();
        for stmt in stmts {
            let s = self.emit_stmt(stmt, indent);
            buf.push_str(&s);
        }
        if let Some(t) = tail {
            let pad = indent_str(indent);
            let expr_code = self.emit_expr_owned(t, indent);
            let _ = writeln!(buf, "{pad}{expr_code}");
        }
        self.pop_scope();
        buf
    }

    fn emit_stmt(&mut self, stmt: &VirStmt, indent: usize) -> String {
        let pad = indent_str(indent);
        match stmt {
            VirStmt::Let {
                name,
                mutable,
                ty,
                value,
            } => {
                let val_code = self.emit_expr_owned(value, indent);
                self.bind_var(name, VarBindingKind::Owned, Some(ty.clone()));
                let mut_kw = if *mutable { "mut " } else { "" };
                format!(
                    "{pad}let {mut_kw}{}: {} = {val_code};\n",
                    rust_ident(name),
                    format_type(ty)
                )
            }
            VirStmt::Assign { target, value } => {
                let is_mut_ref = self
                    .lookup_var(target)
                    .is_some_and(|v| v.kind == VarBindingKind::MutRef);
                let val_code = self.emit_expr_owned(value, indent);
                let tname = rust_ident(target);
                if is_mut_ref {
                    if expr_mentions_var(value, target) {
                        let tmp = self.fresh_name("val");
                        format!(
                            "{pad}{{\n{pad}    let {tmp} = {val_code};\n{pad}    *{tname} = {tmp};\n{pad}}}\n"
                        )
                    } else {
                        format!("{pad}*{tname} = {val_code};\n")
                    }
                } else {
                    format!("{pad}{tname} = {val_code};\n")
                }
            }
            VirStmt::MapSet { target, key, val } => {
                let tname = rust_ident(target);
                let key_code = self.emit_expr_owned(key, indent);
                let val_code = self.emit_expr_owned(val, indent);
                if expr_mentions_var(key, target) || expr_mentions_var(val, target) {
                    let tk = self.fresh_name("key");
                    let tv = self.fresh_name("val");
                    format!(
                        "{pad}{{\n{pad}    let {tk} = {key_code};\n{pad}    let {tv} = {val_code};\n{pad}    {tname}.insert({tk}, {tv});\n{pad}}}\n"
                    )
                } else {
                    format!("{pad}{tname}.insert({key_code}, {val_code});\n")
                }
            }
            VirStmt::MapRemove { target, key } => {
                let tname = rust_ident(target);
                if expr_mentions_var(key, target) {
                    let key_code = self.emit_expr_owned(key, indent);
                    let tk = self.fresh_name("key");
                    format!(
                        "{pad}{{\n{pad}    let {tk} = {key_code};\n{pad}    {tname}.remove(&{tk});\n{pad}}}\n"
                    )
                } else {
                    let key_ref = self.emit_expr_ref(key, indent);
                    format!("{pad}{tname}.remove({key_ref});\n")
                }
            }
            VirStmt::ListPush { target, elem } => {
                let tname = rust_ident(target);
                let elem_code = self.emit_expr_owned(elem, indent);
                if expr_mentions_var(elem, target) {
                    let te = self.fresh_name("elem");
                    format!(
                        "{pad}{{\n{pad}    let {te} = {elem_code};\n{pad}    {tname}.push({te});\n{pad}}}\n"
                    )
                } else {
                    format!("{pad}{tname}.push({elem_code});\n")
                }
            }
            VirStmt::ForList {
                elem_pat,
                list,
                body,
            } => {
                let list_ty = self.infer_expr_ty(list);
                let elem_ty = match list_ty {
                    Some(VirType::List(inner)) => Some(*inner),
                    _ => None,
                };
                // Snapshot by cloning into owned Vec before iterating so nested loops
                // or mutations of other/same containers never conflict with borrows.
                let iter_code = self.emit_expr_owned(list, indent);
                self.push_scope();
                let mut extra_guards = Vec::new();
                let pat_code = self.emit_pattern(elem_pat, elem_ty.as_ref(), &mut extra_guards);
                let mut buf = String::new();
                let _ = writeln!(buf, "{pad}for {pat_code} in ({iter_code}).into_iter() {{");
                for s in body {
                    let stmt_code = self.emit_stmt(s, indent + 1);
                    buf.push_str(&stmt_code);
                }
                let _ = writeln!(buf, "{pad}}}");
                self.pop_scope();
                buf
            }
            VirStmt::ForMap {
                key_pat,
                val_pat,
                map,
                body,
            } => {
                let map_ty = self.infer_expr_ty(map);
                let (key_ty, val_ty) = match map_ty {
                    Some(VirType::Map(k, v)) => (Some(*k), Some(*v)),
                    _ => (None, None),
                };
                // Snapshot by cloning into owned BTreeMap before iterating (canonical key order).
                let iter_code = self.emit_expr_owned(map, indent);
                self.push_scope();
                let mut extra_guards = Vec::new();
                let kpat = self.emit_pattern(key_pat, key_ty.as_ref(), &mut extra_guards);
                let vpat = self.emit_pattern(val_pat, val_ty.as_ref(), &mut extra_guards);
                let mut buf = String::new();
                let _ = writeln!(
                    buf,
                    "{pad}for ({kpat}, {vpat}) in ({iter_code}).into_iter() {{"
                );
                for s in body {
                    let stmt_code = self.emit_stmt(s, indent + 1);
                    buf.push_str(&stmt_code);
                }
                let _ = writeln!(buf, "{pad}}}");
                self.pop_scope();
                buf
            }
            VirStmt::Break => format!("{pad}break;\n"),
            VirStmt::Continue => format!("{pad}continue;\n"),
            VirStmt::Expr(expr) => match expr {
                VirExpr::Return(val) => {
                    let v = self.emit_expr_owned(val, indent);
                    format!("{pad}return {v};\n")
                }
                VirExpr::Unit => format!("{pad}();\n"),
                VirExpr::If { .. } | VirExpr::Match { .. } | VirExpr::Block { .. } => {
                    let code = self.emit_expr_owned(expr, indent);
                    if matches!(self.infer_expr_ty(expr), Some(VirType::Option(_))) {
                        format!("{pad}let _ = {code};\n")
                    } else {
                        format!("{pad}{code};\n")
                    }
                }
                _ => {
                    let code = self.emit_expr_owned(expr, indent);
                    if matches!(self.infer_expr_ty(expr), Some(VirType::Unit)) {
                        format!("{pad}{code};\n")
                    } else {
                        format!("{pad}let _ = {code};\n")
                    }
                }
            },
        }
    }

    /// Emit `expr` producing an owned Rust value of its `VirType`.
    fn emit_expr_owned(&mut self, expr: &VirExpr, indent: usize) -> String {
        match expr {
            VirExpr::Unit => "()".to_string(),
            VirExpr::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
            VirExpr::IntLit(s) => emit_bigint_literal(s),
            VirExpr::U64Lit(n) => format!("{n}u64"),
            VirExpr::I64Lit(n) => {
                if *n == i64::MIN {
                    "i64::MIN".to_string()
                } else {
                    format!("{n}i64")
                }
            }
            VirExpr::I128Lit(n) => {
                if *n == i128::MIN {
                    "i128::MIN".to_string()
                } else {
                    format!("{n}i128")
                }
            }
            VirExpr::Var(name) => {
                let rname = rust_ident(name);
                match self.lookup_var(name) {
                    Some(info) => {
                        let is_copy = info.ty.as_ref().is_some_and(VirType::is_copy_scalar);
                        match (info.kind, is_copy) {
                            (VarBindingKind::Owned, true) => rname,
                            (VarBindingKind::Owned, false) => format!("{rname}.clone()"),
                            (VarBindingKind::SharedRef | VarBindingKind::MutRef, true) => {
                                format!("(*{rname})")
                            }
                            (VarBindingKind::SharedRef | VarBindingKind::MutRef, false) => {
                                format!("(*{rname}).clone()")
                            }
                        }
                    }
                    None => format!("{rname}.clone()"),
                }
            }
            VirExpr::Unary {
                op,
                operand_ty,
                expr: inner,
            } => match op {
                VirUnaryOp::Not => {
                    let e = self.emit_expr_owned(inner, indent);
                    format!("(!({e}))")
                }
                VirUnaryOp::Neg => match operand_ty {
                    VirType::Int(VirIntRepr::BigInt) => {
                        let e = self.emit_expr_ref(inner, indent);
                        format!("(-({e}))")
                    }
                    VirType::Int(VirIntRepr::CheckedI64) => {
                        let e = self.emit_expr_owned(inner, indent);
                        format!("vouch_rt::i64_checked_neg({e})")
                    }
                    VirType::Int(VirIntRepr::CheckedI128) => {
                        let e = self.emit_expr_owned(inner, indent);
                        format!("vouch_rt::i128_checked_neg({e})")
                    }
                    _ => {
                        let e = self.emit_expr_owned(inner, indent);
                        format!("(-({e}))")
                    }
                },
            },
            VirExpr::Binary {
                op,
                operand_ty,
                lhs,
                rhs,
            } => self.emit_binary(*op, operand_ty, lhs, rhs, indent),
            VirExpr::TupleLit(items) => {
                if items.is_empty() {
                    "()".to_string()
                } else if items.len() == 1 {
                    format!("({},)", self.emit_expr_owned(&items[0], indent))
                } else {
                    let parts: Vec<String> = items
                        .iter()
                        .map(|it| self.emit_expr_owned(it, indent))
                        .collect();
                    format!("({})", parts.join(", "))
                }
            }
            VirExpr::TupleProj { tuple, index } => {
                let proj_ty = self.infer_expr_ty(expr);
                let place = self.emit_place_expr(tuple, indent);
                let access = format!("({place}).{index}");
                if proj_ty.as_ref().is_some_and(VirType::is_copy_scalar) {
                    access
                } else {
                    format!("({access}).clone()")
                }
            }
            VirExpr::OptionSome(inner) => {
                format!("Some({})", self.emit_expr_owned(inner, indent))
            }
            VirExpr::OptionNone { elem_ty } => {
                format!("Option::<{}>::None", format_type(elem_ty))
            }
            VirExpr::ListLit { elem_ty, items } => {
                if items.is_empty() {
                    format!("Vec::<{}>::new()", format_type(elem_ty))
                } else {
                    let parts: Vec<String> = items
                        .iter()
                        .map(|it| self.emit_expr_owned(it, indent))
                        .collect();
                    format!("vec![{}]", parts.join(", "))
                }
            }
            VirExpr::MapLit {
                key_ty,
                val_ty,
                entries,
            } => {
                let kt = format_type(key_ty);
                let vt = format_type(val_ty);
                if entries.is_empty() {
                    format!("BTreeMap::<{kt}, {vt}>::new()")
                } else {
                    let tmp = self.fresh_name("map");
                    let pad = indent_str(indent);
                    let inner_pad = indent_str(indent + 1);
                    let mut buf = String::new();
                    buf.push_str("{\n");
                    let _ = writeln!(
                        buf,
                        "{inner_pad}let mut {tmp}: BTreeMap<{kt}, {vt}> = BTreeMap::new();"
                    );
                    for (k, v) in entries {
                        let kc = self.emit_expr_owned(k, indent + 1);
                        let vc = self.emit_expr_owned(v, indent + 1);
                        let _ = writeln!(buf, "{inner_pad}{tmp}.insert({kc}, {vc});");
                    }
                    let _ = writeln!(buf, "{inner_pad}{tmp}");
                    let _ = write!(buf, "{pad}}}");
                    buf
                }
            }
            VirExpr::StructLit {
                struct_name,
                fields,
            } => {
                let sname = rust_ident(struct_name);
                if fields.is_empty() {
                    format!("{sname} {{}}")
                } else {
                    let parts: Vec<String> = fields
                        .iter()
                        .map(|(fname, fexpr)| {
                            let val = self.emit_expr_owned(fexpr, indent);
                            format!("{}: {val}", rust_ident(fname))
                        })
                        .collect();
                    format!("{sname} {{ {} }}", parts.join(", "))
                }
            }
            VirExpr::FieldAccess { base, field } => {
                let field_ty = self.infer_expr_ty(expr);
                let place = self.emit_place_expr(base, indent);
                let access = format!("{place}.{}", rust_ident(field));
                if field_ty.as_ref().is_some_and(VirType::is_copy_scalar) {
                    access
                } else {
                    format!("({access}).clone()")
                }
            }
            VirExpr::EnumVariant {
                enum_name,
                variant_name,
                payload,
            } => {
                let ename = rust_ident(enum_name);
                let vname = rust_ident(variant_name);
                match payload {
                    Some(p) => format!("{ename}::{vname}({})", self.emit_expr_owned(p, indent)),
                    None => format!("{ename}::{vname}"),
                }
            }
            VirExpr::Call { callee, args } => self.emit_call(callee, args, indent),
            VirExpr::If {
                cond,
                then_branch,
                else_branch,
            } => self.emit_if(cond, then_branch, else_branch.as_deref(), indent),
            VirExpr::Match { scrutinee, arms } => self.emit_match(scrutinee, arms, indent),
            VirExpr::Return(val) => format!("return {}", self.emit_expr_owned(val, indent)),
            VirExpr::Block { stmts, tail } => {
                let pad = indent_str(indent);
                let inner = self.emit_block_contents(stmts, tail.as_deref(), indent + 1);
                format!("{{\n{inner}{pad}}}")
            }
            VirExpr::ContainerOp(op) => self.emit_container_op(op, indent),
        }
    }

    /// Emit `expr` producing a shared reference `&T` without unnecessary cloning.
    fn emit_expr_ref(&mut self, expr: &VirExpr, indent: usize) -> String {
        match expr {
            VirExpr::Var(name) => {
                let rname = rust_ident(name);
                match self.lookup_var(name).map(|v| v.kind) {
                    Some(VarBindingKind::SharedRef) => rname,
                    Some(VarBindingKind::MutRef) => format!("&*{rname}"),
                    Some(VarBindingKind::Owned) | None => format!("&{rname}"),
                }
            }
            VirExpr::FieldAccess { base, field } => {
                let place = self.emit_place_expr(base, indent);
                format!("&{place}.{}", rust_ident(field))
            }
            VirExpr::TupleProj { tuple, index } => {
                let place = self.emit_place_expr(tuple, indent);
                format!("&({place}).{index}")
            }
            VirExpr::IntLit(_)
            | VirExpr::U64Lit(_)
            | VirExpr::I64Lit(_)
            | VirExpr::I128Lit(_)
            | VirExpr::BoolLit(_)
            | VirExpr::Unit
            | VirExpr::Call { .. }
            | VirExpr::ContainerOp(_) => {
                let owned = self.emit_expr_owned(expr, indent);
                format!("&{owned}")
            }
            _ => {
                let owned = self.emit_expr_owned(expr, indent);
                format!("&({owned})")
            }
        }
    }

    /// Emit a `List<T>` expression as a slice reference `&[T]` for `vouch_rt::list_*`.
    fn emit_slice_ref(&mut self, expr: &VirExpr, indent: usize) -> String {
        match expr {
            VirExpr::Var(name) => {
                let rname = rust_ident(name);
                match self.lookup_var(name).map(|v| v.kind) {
                    Some(VarBindingKind::SharedRef) | Some(VarBindingKind::Owned) | None => {
                        format!("{rname}.as_slice()")
                    }
                    Some(VarBindingKind::MutRef) => format!("(&*{rname}).as_slice()"),
                }
            }
            _ => {
                let owned = self.emit_expr_owned(expr, indent);
                format!("({owned}).as_slice()")
            }
        }
    }

    /// Emit a place expression suitable for `.field` or `.index` access without cloning the base.
    fn emit_place_expr(&mut self, expr: &VirExpr, indent: usize) -> String {
        match expr {
            VirExpr::Var(name) => rust_ident(name),
            VirExpr::FieldAccess { base, field } => {
                let inner = self.emit_place_expr(base, indent);
                format!("{inner}.{}", rust_ident(field))
            }
            VirExpr::TupleProj { tuple, index } => {
                let inner = self.emit_place_expr(tuple, indent);
                format!("({inner}).{index}")
            }
            _ => format!("({})", self.emit_expr_owned(expr, indent)),
        }
    }

    fn emit_binary(
        &mut self,
        op: VirBinOp,
        operand_ty: &VirType,
        lhs: &VirExpr,
        rhs: &VirExpr,
        indent: usize,
    ) -> String {
        match op {
            VirBinOp::And => {
                let l = self.emit_expr_owned(lhs, indent);
                let r = self.emit_expr_owned(rhs, indent);
                format!("({l} && {r})")
            }
            VirBinOp::Or => {
                let l = self.emit_expr_owned(lhs, indent);
                let r = self.emit_expr_owned(rhs, indent);
                format!("({l} || {r})")
            }
            VirBinOp::Eq
            | VirBinOp::Ne
            | VirBinOp::Lt
            | VirBinOp::Le
            | VirBinOp::Gt
            | VirBinOp::Ge => {
                let sym = match op {
                    VirBinOp::Eq => "==",
                    VirBinOp::Ne => "!=",
                    VirBinOp::Lt => "<",
                    VirBinOp::Le => "<=",
                    VirBinOp::Gt => ">",
                    VirBinOp::Ge => ">=",
                    _ => unreachable!(),
                };
                if operand_ty.is_copy_scalar() {
                    let l = self.emit_expr_owned(lhs, indent);
                    let r = self.emit_expr_owned(rhs, indent);
                    format!("({l} {sym} {r})")
                } else {
                    let l = self.emit_expr_ref(lhs, indent);
                    let r = self.emit_expr_ref(rhs, indent);
                    format!("({l} {sym} {r})")
                }
            }
            VirBinOp::Add | VirBinOp::Sub | VirBinOp::Mul | VirBinOp::Div | VirBinOp::Mod => {
                match operand_ty {
                    VirType::Int(VirIntRepr::BigInt) => {
                        let l = self.emit_expr_ref(lhs, indent);
                        let r = self.emit_expr_ref(rhs, indent);
                        match op {
                            VirBinOp::Add => format!("({l} + {r})"),
                            VirBinOp::Sub => format!("({l} - {r})"),
                            VirBinOp::Mul => format!("({l} * {r})"),
                            VirBinOp::Div => format!("vouch_rt::int_div({l}, {r})"),
                            VirBinOp::Mod => format!("vouch_rt::int_rem({l}, {r})"),
                            _ => unreachable!(),
                        }
                    }
                    VirType::Int(VirIntRepr::CheckedU64) => {
                        let l = self.emit_expr_owned(lhs, indent);
                        let r = self.emit_expr_owned(rhs, indent);
                        let helper = match op {
                            VirBinOp::Add => "u64_checked_add",
                            VirBinOp::Sub => "u64_checked_sub",
                            VirBinOp::Mul => "u64_checked_mul",
                            VirBinOp::Div => "u64_checked_div",
                            VirBinOp::Mod => "u64_checked_rem",
                            _ => unreachable!(),
                        };
                        format!("vouch_rt::{helper}({l}, {r})")
                    }
                    VirType::Int(VirIntRepr::CheckedI64) => {
                        let l = self.emit_expr_owned(lhs, indent);
                        let r = self.emit_expr_owned(rhs, indent);
                        let helper = match op {
                            VirBinOp::Add => "i64_checked_add",
                            VirBinOp::Sub => "i64_checked_sub",
                            VirBinOp::Mul => "i64_checked_mul",
                            VirBinOp::Div => "i64_checked_div",
                            VirBinOp::Mod => "i64_checked_rem",
                            _ => unreachable!(),
                        };
                        format!("vouch_rt::{helper}({l}, {r})")
                    }
                    VirType::Int(VirIntRepr::CheckedI128) => {
                        let l = self.emit_expr_owned(lhs, indent);
                        let r = self.emit_expr_owned(rhs, indent);
                        let helper = match op {
                            VirBinOp::Add => "i128_checked_add",
                            VirBinOp::Sub => "i128_checked_sub",
                            VirBinOp::Mul => "i128_checked_mul",
                            VirBinOp::Div => "i128_checked_div",
                            VirBinOp::Mod => "i128_checked_rem",
                            _ => unreachable!(),
                        };
                        format!("vouch_rt::{helper}({l}, {r})")
                    }
                    _ => {
                        // Defensive fallback for unexpected non-integer arithmetic annotation.
                        let l = self.emit_expr_ref(lhs, indent);
                        let r = self.emit_expr_ref(rhs, indent);
                        match op {
                            VirBinOp::Add => format!("({l} + {r})"),
                            VirBinOp::Sub => format!("({l} - {r})"),
                            VirBinOp::Mul => format!("({l} * {r})"),
                            VirBinOp::Div => format!("vouch_rt::int_div({l}, {r})"),
                            VirBinOp::Mod => format!("vouch_rt::int_rem({l}, {r})"),
                            _ => unreachable!(),
                        }
                    }
                }
            }
        }
    }

    fn emit_call(&mut self, callee: &str, args: &[VirCallArg], indent: usize) -> String {
        let cname = rust_ident(callee);
        let has_inout = args
            .iter()
            .any(|a| a.is_inout || a.pass_mode == VirPassMode::InOutMut);

        if !has_inout {
            let rendered: Vec<String> = args
                .iter()
                .map(|arg| match arg.pass_mode {
                    VirPassMode::ByVal => self.emit_expr_owned(&arg.expr, indent),
                    VirPassMode::ByRef => self.emit_expr_ref(&arg.expr, indent),
                    VirPassMode::InOutMut => unreachable!(),
                })
                .collect();
            return format!("{cname}({})", rendered.join(", "));
        }

        // Hoist all non-inout arguments into owned temporary bindings BEFORE taking
        // any `&mut` borrow for `inout` arguments, preventing Rust borrow error E0502.
        let pad = indent_str(indent);
        let inner_pad = indent_str(indent + 1);
        let mut prelude = String::new();
        let mut call_args = Vec::with_capacity(args.len());

        for arg in args {
            if arg.is_inout || arg.pass_mode == VirPassMode::InOutMut {
                match &arg.expr {
                    VirExpr::Var(name) => {
                        let rname = rust_ident(name);
                        let is_mut_ref = self
                            .lookup_var(name)
                            .is_some_and(|v| v.kind == VarBindingKind::MutRef);
                        if is_mut_ref {
                            call_args.push(format!("&mut *{rname}"));
                        } else {
                            call_args.push(format!("&mut {rname}"));
                        }
                    }
                    other => {
                        let tmp = self.fresh_name("inout");
                        let val = self.emit_expr_owned(other, indent + 1);
                        let _ = writeln!(prelude, "{inner_pad}let mut {tmp} = {val};");
                        call_args.push(format!("&mut {tmp}"));
                    }
                }
            } else {
                let tmp = self.fresh_name("arg");
                let val = self.emit_expr_owned(&arg.expr, indent + 1);
                let _ = writeln!(prelude, "{inner_pad}let {tmp} = {val};");
                match arg.pass_mode {
                    VirPassMode::ByVal => call_args.push(tmp),
                    VirPassMode::ByRef => call_args.push(format!("&{tmp}")),
                    VirPassMode::InOutMut => unreachable!(),
                }
            }
        }

        if prelude.is_empty() {
            format!("{cname}({})", call_args.join(", "))
        } else {
            format!(
                "{{\n{prelude}{inner_pad}{cname}({})\n{pad}}}",
                call_args.join(", ")
            )
        }
    }

    fn emit_if(
        &mut self,
        cond: &VirExpr,
        then_branch: &VirExpr,
        else_branch: Option<&VirExpr>,
        indent: usize,
    ) -> String {
        let pad = indent_str(indent);
        let cond_code = self.emit_expr_owned(cond, indent);
        let then_inner = self.emit_branch_body(then_branch, indent + 1);
        match else_branch {
            Some(eb) => {
                let else_inner = self.emit_branch_body(eb, indent + 1);
                format!("if {cond_code} {{\n{then_inner}{pad}}} else {{\n{else_inner}{pad}}}")
            }
            None => format!("if {cond_code} {{\n{then_inner}{pad}}}"),
        }
    }

    fn emit_branch_body(&mut self, expr: &VirExpr, indent: usize) -> String {
        match expr {
            VirExpr::Block { stmts, tail } => {
                self.emit_block_contents(stmts, tail.as_deref(), indent)
            }
            _ => {
                let pad = indent_str(indent);
                let code = self.emit_expr_owned(expr, indent);
                format!("{pad}{code}\n")
            }
        }
    }

    fn emit_match(
        &mut self,
        scrutinee: &VirExpr,
        arms: &[vouch_vir::VirMatchArm],
        indent: usize,
    ) -> String {
        let pad = indent_str(indent);
        let arm_pad = indent_str(indent + 1);
        let scrut_ty = self.infer_expr_ty(scrutinee);
        let scrut_code = self.emit_expr_owned(scrutinee, indent);

        let mut buf = String::new();
        let _ = writeln!(buf, "match {scrut_code} {{");
        for arm in arms {
            self.push_scope();
            let mut extra_guards = Vec::new();
            let pat_code = self.emit_pattern(&arm.pattern, scrut_ty.as_ref(), &mut extra_guards);

            let mut guard_parts = extra_guards;
            if let Some(g) = &arm.guard {
                let gcode = self.emit_expr_owned(g, indent + 1);
                guard_parts.push(format!("({gcode})"));
            }

            let guard_clause = if guard_parts.is_empty() {
                String::new()
            } else {
                format!(" if {}", guard_parts.join(" && "))
            };

            let body_code = self.emit_expr_owned(&arm.body, indent + 1);
            let _ = writeln!(buf, "{arm_pad}{pat_code}{guard_clause} => {body_code},");
            self.pop_scope();
        }
        let _ = write!(buf, "{pad}}}");
        buf
    }

    fn emit_pattern(
        &mut self,
        pat: &VirPattern,
        expected_ty: Option<&VirType>,
        extra_guards: &mut Vec<String>,
    ) -> String {
        match pat {
            VirPattern::Wildcard => "_".to_string(),
            VirPattern::Bind(name) => {
                if name == "_" {
                    "_".to_string()
                } else {
                    self.bind_var(name, VarBindingKind::Owned, expected_ty.cloned());
                    rust_ident(name)
                }
            }
            VirPattern::BoolLit(b) => if *b { "true" } else { "false" }.to_string(),
            VirPattern::IntLit(s) => {
                // `BigInt` cannot be used directly as a Rust match constant pattern;
                // bind a synthetic variable and emit an equality guard instead.
                let tmp = self.fresh_name("pat");
                let lit = emit_bigint_literal(s);
                extra_guards.push(format!("(&{tmp} == &{lit})"));
                tmp
            }
            VirPattern::U64Lit(n) => format!("{n}u64"),
            VirPattern::I64Lit(n) => {
                if *n == i64::MIN {
                    "i64::MIN".to_string()
                } else {
                    format!("{n}i64")
                }
            }
            VirPattern::I128Lit(n) => {
                if *n == i128::MIN {
                    "i128::MIN".to_string()
                } else {
                    format!("{n}i128")
                }
            }
            VirPattern::Tuple(pats) => {
                let elem_tys = match expected_ty {
                    Some(VirType::Tuple(ts)) => Some(ts.as_slice()),
                    _ => None,
                };
                if pats.is_empty() {
                    "()".to_string()
                } else if pats.len() == 1 {
                    let sub_ty = elem_tys.and_then(|ts| ts.first());
                    let p0 = self.emit_pattern(&pats[0], sub_ty, extra_guards);
                    format!("({p0},)")
                } else {
                    let parts: Vec<String> = pats
                        .iter()
                        .enumerate()
                        .map(|(i, p)| {
                            let sub_ty = elem_tys.and_then(|ts| ts.get(i));
                            self.emit_pattern(p, sub_ty, extra_guards)
                        })
                        .collect();
                    format!("({})", parts.join(", "))
                }
            }
            VirPattern::OptionSome(inner) => {
                let inner_ty = match expected_ty {
                    Some(VirType::Option(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let p = self.emit_pattern(inner, inner_ty, extra_guards);
                format!("Some({p})")
            }
            VirPattern::OptionNone => "None".to_string(),
            VirPattern::EnumVariant {
                enum_name,
                variant_name,
                payload,
            } => {
                let ename = rust_ident(enum_name);
                let vname = rust_ident(variant_name);
                match payload {
                    Some(inner) => {
                        let payload_ty = self.module.find_enum(enum_name).and_then(|e| {
                            e.variants
                                .iter()
                                .find(|(vn, _)| vn == variant_name)
                                .and_then(|(_, pt)| pt.as_ref())
                        });
                        let p = self.emit_pattern(inner, payload_ty, extra_guards);
                        format!("{ename}::{vname}({p})")
                    }
                    None => format!("{ename}::{vname}"),
                }
            }
        }
    }

    fn emit_container_op(&mut self, op: &VirContainerOp, indent: usize) -> String {
        match op {
            VirContainerOp::ListConcat { lhs, rhs } => {
                let a = self.emit_slice_ref(lhs, indent);
                let b = self.emit_slice_ref(rhs, indent);
                format!("vouch_rt::list_concat({a}, {b})")
            }
            VirContainerOp::ListLen(list) => {
                let xs = self.emit_slice_ref(list, indent);
                format!("vouch_rt::list_len({xs})")
            }
            VirContainerOp::ListIsEmpty(list) => {
                let xs = self.emit_slice_ref(list, indent);
                format!("vouch_rt::list_is_empty({xs})")
            }
            VirContainerOp::ListGet { list, index } => {
                let xs = self.emit_slice_ref(list, indent);
                let idx = self.emit_expr_ref(index, indent);
                format!("vouch_rt::list_get({xs}, {idx})")
            }
            VirContainerOp::ListContains { list, elem } => {
                let xs = self.emit_slice_ref(list, indent);
                let e = self.emit_expr_ref(elem, indent);
                format!("vouch_rt::list_contains({xs}, {e})")
            }
            VirContainerOp::ListSumInt(list) => {
                let xs = self.emit_slice_ref(list, indent);
                format!("vouch_rt::list_sum_int({xs})")
            }
            VirContainerOp::ListPush { list, elem } => {
                let xs = self.emit_slice_ref(list, indent);
                let e = self.emit_expr_owned(elem, indent);
                format!("vouch_rt::list_push({xs}, {e})")
            }
            VirContainerOp::ListMap {
                list,
                param_name,
                param_ty,
                body,
            } => {
                let xs = self.emit_slice_ref(list, indent);
                let pname = rust_ident(param_name);
                let pty = format_type(param_ty);
                self.push_scope();
                self.bind_var(
                    param_name,
                    VarBindingKind::SharedRef,
                    Some(param_ty.clone()),
                );
                let body_code = self.emit_expr_owned(body, indent);
                self.pop_scope();
                format!("vouch_rt::list_map({xs}, |{pname}: &{pty}| {body_code})")
            }
            VirContainerOp::ListFilter {
                list,
                param_name,
                param_ty,
                body,
            } => {
                let xs = self.emit_slice_ref(list, indent);
                let pname = rust_ident(param_name);
                let pty = format_type(param_ty);
                self.push_scope();
                self.bind_var(
                    param_name,
                    VarBindingKind::SharedRef,
                    Some(param_ty.clone()),
                );
                let body_code = self.emit_expr_owned(body, indent);
                self.pop_scope();
                format!("vouch_rt::list_filter({xs}, |{pname}: &{pty}| {body_code})")
            }
            VirContainerOp::ListFold {
                list,
                init,
                acc_name,
                acc_ty,
                elem_name,
                elem_ty,
                body,
            } => {
                let xs = self.emit_slice_ref(list, indent);
                let init_code = self.emit_expr_owned(init, indent);
                let aname = rust_ident(acc_name);
                let aty = format_type(acc_ty);
                let ename = rust_ident(elem_name);
                let ety = format_type(elem_ty);
                self.push_scope();
                self.bind_var(acc_name, VarBindingKind::Owned, Some(acc_ty.clone()));
                self.bind_var(elem_name, VarBindingKind::SharedRef, Some(elem_ty.clone()));
                let body_code = self.emit_expr_owned(body, indent);
                self.pop_scope();
                format!(
                    "vouch_rt::list_fold({xs}, {init_code}, |{aname}: {aty}, {ename}: &{ety}| {body_code})"
                )
            }
            VirContainerOp::MapLen(map) => {
                let m = self.emit_expr_ref(map, indent);
                format!("vouch_rt::map_len({m})")
            }
            VirContainerOp::MapIsEmpty(map) => {
                let m = self.emit_expr_ref(map, indent);
                format!("vouch_rt::map_is_empty({m})")
            }
            VirContainerOp::MapContains { map, key } => {
                let m = self.emit_expr_ref(map, indent);
                let k = self.emit_expr_ref(key, indent);
                format!("vouch_rt::map_contains({m}, {k})")
            }
            VirContainerOp::MapGet { map, key } => {
                let m = self.emit_expr_ref(map, indent);
                let k = self.emit_expr_ref(key, indent);
                format!("vouch_rt::map_get({m}, {k})")
            }
            VirContainerOp::MapInsert { map, key, val } => {
                let m = self.emit_expr_ref(map, indent);
                let k = self.emit_expr_owned(key, indent);
                let v = self.emit_expr_owned(val, indent);
                format!("vouch_rt::map_insert({m}, {k}, {v})")
            }
            VirContainerOp::MapRemove { map, key } => {
                let m = self.emit_expr_ref(map, indent);
                let k = self.emit_expr_ref(key, indent);
                format!("vouch_rt::map_remove({m}, {k})")
            }
            VirContainerOp::MapKeys(map) => {
                let m = self.emit_expr_ref(map, indent);
                format!("vouch_rt::map_keys({m})")
            }
            VirContainerOp::MapValues(map) => {
                let m = self.emit_expr_ref(map, indent);
                format!("vouch_rt::map_values({m})")
            }
            VirContainerOp::MapMapValues {
                map,
                key_name,
                key_ty,
                val_name,
                val_ty,
                body,
            } => {
                let m = self.emit_expr_ref(map, indent);
                let kname = rust_ident(key_name);
                let kty = format_type(key_ty);
                let vname = rust_ident(val_name);
                let vty = format_type(val_ty);
                self.push_scope();
                self.bind_var(key_name, VarBindingKind::SharedRef, Some(key_ty.clone()));
                self.bind_var(val_name, VarBindingKind::SharedRef, Some(val_ty.clone()));
                let body_code = self.emit_expr_owned(body, indent);
                self.pop_scope();
                format!(
                    "vouch_rt::map_map_values({m}, |{kname}: &{kty}, {vname}: &{vty}| {body_code})"
                )
            }
        }
    }

    /// Best-effort type inference from VIR annotations + module declarations.
    /// Used to avoid unnecessary `.clone()` on `Copy` scalars and to assign types to pattern bindings.
    fn infer_expr_ty(&self, expr: &VirExpr) -> Option<VirType> {
        match expr {
            VirExpr::Unit => Some(VirType::Unit),
            VirExpr::BoolLit(_) => Some(VirType::Bool),
            VirExpr::IntLit(_) => Some(VirType::big_int()),
            VirExpr::U64Lit(_) => Some(VirType::u64()),
            VirExpr::I64Lit(_) => Some(VirType::i64()),
            VirExpr::I128Lit(_) => Some(VirType::i128()),
            VirExpr::Var(name) => self.lookup_var(name).and_then(|v| v.ty.clone()),
            VirExpr::Unary { op, operand_ty, .. } => match op {
                VirUnaryOp::Not => Some(VirType::Bool),
                VirUnaryOp::Neg => Some(operand_ty.clone()),
            },
            VirExpr::Binary { op, operand_ty, .. } => match op {
                VirBinOp::Add | VirBinOp::Sub | VirBinOp::Mul | VirBinOp::Div | VirBinOp::Mod => {
                    Some(operand_ty.clone())
                }
                VirBinOp::Eq
                | VirBinOp::Ne
                | VirBinOp::Lt
                | VirBinOp::Le
                | VirBinOp::Gt
                | VirBinOp::Ge
                | VirBinOp::And
                | VirBinOp::Or => Some(VirType::Bool),
            },
            VirExpr::TupleLit(items) => {
                let mut ts = Vec::with_capacity(items.len());
                for item in items {
                    ts.push(self.infer_expr_ty(item)?);
                }
                Some(VirType::Tuple(ts))
            }
            VirExpr::TupleProj { tuple, index } => match self.infer_expr_ty(tuple)? {
                VirType::Tuple(ts) => ts.get(*index).cloned(),
                _ => None,
            },
            VirExpr::OptionSome(inner) => {
                Some(VirType::Option(Box::new(self.infer_expr_ty(inner)?)))
            }
            VirExpr::OptionNone { elem_ty } => Some(VirType::Option(Box::new(elem_ty.clone()))),
            VirExpr::ListLit { elem_ty, .. } => Some(VirType::List(Box::new(elem_ty.clone()))),
            VirExpr::MapLit { key_ty, val_ty, .. } => Some(VirType::Map(
                Box::new(key_ty.clone()),
                Box::new(val_ty.clone()),
            )),
            VirExpr::StructLit { struct_name, .. } => Some(VirType::Struct(struct_name.clone())),
            VirExpr::FieldAccess { base, field } => {
                let VirType::Struct(sname) = self.infer_expr_ty(base)? else {
                    return None;
                };
                self.module
                    .find_struct(&sname)?
                    .fields
                    .iter()
                    .find(|(fname, _)| fname == field)
                    .map(|(_, fty)| fty.clone())
            }
            VirExpr::EnumVariant { enum_name, .. } => Some(VirType::Enum(enum_name.clone())),
            VirExpr::Call { callee, .. } => {
                self.module.find_function(callee).map(|f| f.ret_ty.clone())
            }
            VirExpr::If {
                then_branch,
                else_branch,
                ..
            } => match else_branch {
                None => Some(VirType::Unit),
                Some(eb) => self
                    .infer_expr_ty(then_branch)
                    .or_else(|| self.infer_expr_ty(eb)),
            },
            VirExpr::Match { arms, .. } => arms.iter().find_map(|a| self.infer_expr_ty(&a.body)),
            VirExpr::Return(_) => None,
            VirExpr::Block { tail, .. } => match tail {
                Some(t) => self.infer_expr_ty(t),
                None => Some(VirType::Unit),
            },
            VirExpr::ContainerOp(op) => match op {
                VirContainerOp::ListConcat { lhs, .. } => self.infer_expr_ty(lhs),
                VirContainerOp::ListLen(_) | VirContainerOp::MapLen(_) => Some(VirType::big_int()),
                VirContainerOp::ListIsEmpty(_)
                | VirContainerOp::ListContains { .. }
                | VirContainerOp::MapIsEmpty(_)
                | VirContainerOp::MapContains { .. } => Some(VirType::Bool),
                VirContainerOp::ListGet { list, .. } => match self.infer_expr_ty(list)? {
                    VirType::List(elem) => Some(VirType::Option(elem)),
                    _ => None,
                },
                VirContainerOp::ListSumInt(_) => Some(VirType::big_int()),
                VirContainerOp::ListPush { list, .. } => self.infer_expr_ty(list),
                VirContainerOp::ListFilter { list, .. } => self.infer_expr_ty(list),
                VirContainerOp::ListFold { acc_ty, .. } => Some(acc_ty.clone()),
                VirContainerOp::MapGet { map, .. } => match self.infer_expr_ty(map)? {
                    VirType::Map(_, val) => Some(VirType::Option(val)),
                    _ => None,
                },
                VirContainerOp::MapInsert { map, .. } | VirContainerOp::MapRemove { map, .. } => {
                    self.infer_expr_ty(map)
                }
                VirContainerOp::MapKeys(map) => match self.infer_expr_ty(map)? {
                    VirType::Map(k, _) => Some(VirType::List(k)),
                    _ => None,
                },
                VirContainerOp::MapValues(map) => match self.infer_expr_ty(map)? {
                    VirType::Map(_, v) => Some(VirType::List(v)),
                    _ => None,
                },
                VirContainerOp::ListMap { .. } | VirContainerOp::MapMapValues { .. } => None,
            },
        }
    }
}

fn format_type(ty: &VirType) -> String {
    match ty {
        VirType::Unit => "()".to_string(),
        VirType::Bool => "bool".to_string(),
        VirType::Int(VirIntRepr::BigInt) => "vouch_rt::Int".to_string(),
        VirType::Int(VirIntRepr::CheckedU64) => "u64".to_string(),
        VirType::Int(VirIntRepr::CheckedI64) => "i64".to_string(),
        VirType::Int(VirIntRepr::CheckedI128) => "i128".to_string(),
        VirType::Tuple(elems) => {
            if elems.is_empty() {
                "()".to_string()
            } else if elems.len() == 1 {
                format!("({},)", format_type(&elems[0]))
            } else {
                let parts: Vec<String> = elems.iter().map(format_type).collect();
                format!("({})", parts.join(", "))
            }
        }
        VirType::Option(inner) => format!("Option<{}>", format_type(inner)),
        VirType::List(inner) => format!("Vec<{}>", format_type(inner)),
        VirType::Map(k, v) => format!("BTreeMap<{}, {}>", format_type(k), format_type(v)),
        VirType::Struct(name) | VirType::Enum(name) => rust_ident(name),
    }
}

fn emit_bigint_literal(s: &str) -> String {
    if let Ok(val) = s.parse::<i64>()
        && val > i64::MIN
    {
        format!("vouch_rt::int({val})")
    } else {
        format!("vouch_rt::int_from_str({s:?})")
    }
}

fn indent_str(level: usize) -> String {
    "    ".repeat(level)
}

fn rust_ident(name: &str) -> String {
    match name {
        "self" | "Self" | "super" | "crate" => format!("__vouch_{name}"),
        "as" | "async" | "await" | "break" | "const" | "continue" | "dyn" | "else" | "enum"
        | "extern" | "false" | "fn" | "for" | "gen" | "if" | "impl" | "in" | "let" | "loop"
        | "match" | "mod" | "move" | "mut" | "pub" | "ref" | "return" | "static" | "struct"
        | "trait" | "true" | "type" | "unsafe" | "use" | "where" | "while" | "abstract"
        | "become" | "box" | "do" | "final" | "macro" | "override" | "priv" | "try" | "typeof"
        | "unsized" | "virtual" | "yield" => format!("r#{name}"),
        _ => name.to_string(),
    }
}

fn collect_mutated_vars_expr(expr: &VirExpr, out: &mut BTreeSet<String>) {
    match expr {
        VirExpr::Unit
        | VirExpr::BoolLit(_)
        | VirExpr::IntLit(_)
        | VirExpr::U64Lit(_)
        | VirExpr::I64Lit(_)
        | VirExpr::I128Lit(_)
        | VirExpr::Var(_)
        | VirExpr::OptionNone { .. } => {}
        VirExpr::Unary { expr: inner, .. }
        | VirExpr::TupleProj { tuple: inner, .. }
        | VirExpr::OptionSome(inner)
        | VirExpr::FieldAccess { base: inner, .. }
        | VirExpr::Return(inner) => collect_mutated_vars_expr(inner, out),
        VirExpr::Binary { lhs, rhs, .. } => {
            collect_mutated_vars_expr(lhs, out);
            collect_mutated_vars_expr(rhs, out);
        }
        VirExpr::TupleLit(xs) | VirExpr::ListLit { items: xs, .. } => {
            for x in xs {
                collect_mutated_vars_expr(x, out);
            }
        }
        VirExpr::MapLit { entries, .. } => {
            for (k, v) in entries {
                collect_mutated_vars_expr(k, out);
                collect_mutated_vars_expr(v, out);
            }
        }
        VirExpr::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_mutated_vars_expr(v, out);
            }
        }
        VirExpr::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_mutated_vars_expr(p, out);
            }
        }
        VirExpr::Call { args, .. } => {
            for arg in args {
                if (arg.is_inout || arg.pass_mode == VirPassMode::InOutMut)
                    && let VirExpr::Var(name) = &arg.expr
                {
                    out.insert(name.clone());
                }
                collect_mutated_vars_expr(&arg.expr, out);
            }
        }
        VirExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_mutated_vars_expr(cond, out);
            collect_mutated_vars_expr(then_branch, out);
            if let Some(eb) = else_branch {
                collect_mutated_vars_expr(eb, out);
            }
        }
        VirExpr::Match { scrutinee, arms } => {
            collect_mutated_vars_expr(scrutinee, out);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_mutated_vars_expr(g, out);
                }
                collect_mutated_vars_expr(&arm.body, out);
            }
        }
        VirExpr::Block { stmts, tail } => {
            for s in stmts {
                collect_mutated_vars_stmt(s, out);
            }
            if let Some(t) = tail {
                collect_mutated_vars_expr(t, out);
            }
        }
        VirExpr::ContainerOp(op) => match op {
            VirContainerOp::ListConcat { lhs, rhs } => {
                collect_mutated_vars_expr(lhs, out);
                collect_mutated_vars_expr(rhs, out);
            }
            VirContainerOp::ListLen(e)
            | VirContainerOp::ListIsEmpty(e)
            | VirContainerOp::ListSumInt(e)
            | VirContainerOp::MapLen(e)
            | VirContainerOp::MapIsEmpty(e)
            | VirContainerOp::MapKeys(e)
            | VirContainerOp::MapValues(e) => collect_mutated_vars_expr(e, out),
            VirContainerOp::ListGet { list: a, index: b }
            | VirContainerOp::ListContains { list: a, elem: b }
            | VirContainerOp::ListPush { list: a, elem: b }
            | VirContainerOp::MapContains { map: a, key: b }
            | VirContainerOp::MapGet { map: a, key: b }
            | VirContainerOp::MapRemove { map: a, key: b } => {
                collect_mutated_vars_expr(a, out);
                collect_mutated_vars_expr(b, out);
            }
            VirContainerOp::MapInsert { map, key, val } => {
                collect_mutated_vars_expr(map, out);
                collect_mutated_vars_expr(key, out);
                collect_mutated_vars_expr(val, out);
            }
            VirContainerOp::ListMap { list, body, .. }
            | VirContainerOp::ListFilter { list, body, .. } => {
                collect_mutated_vars_expr(list, out);
                collect_mutated_vars_expr(body, out);
            }
            VirContainerOp::ListFold {
                list, init, body, ..
            } => {
                collect_mutated_vars_expr(list, out);
                collect_mutated_vars_expr(init, out);
                collect_mutated_vars_expr(body, out);
            }
            VirContainerOp::MapMapValues { map, body, .. } => {
                collect_mutated_vars_expr(map, out);
                collect_mutated_vars_expr(body, out);
            }
        },
    }
}

fn collect_mutated_vars_stmt(stmt: &VirStmt, out: &mut BTreeSet<String>) {
    match stmt {
        VirStmt::Let { value, .. } => collect_mutated_vars_expr(value, out),
        VirStmt::Assign { target, value } => {
            out.insert(target.clone());
            collect_mutated_vars_expr(value, out);
        }
        VirStmt::MapSet { target, key, val } => {
            out.insert(target.clone());
            collect_mutated_vars_expr(key, out);
            collect_mutated_vars_expr(val, out);
        }
        VirStmt::MapRemove { target, key } => {
            out.insert(target.clone());
            collect_mutated_vars_expr(key, out);
        }
        VirStmt::ListPush { target, elem } => {
            out.insert(target.clone());
            collect_mutated_vars_expr(elem, out);
        }
        VirStmt::ForList { list, body, .. } => {
            collect_mutated_vars_expr(list, out);
            for s in body {
                collect_mutated_vars_stmt(s, out);
            }
        }
        VirStmt::ForMap { map, body, .. } => {
            collect_mutated_vars_expr(map, out);
            for s in body {
                collect_mutated_vars_stmt(s, out);
            }
        }
        VirStmt::Break | VirStmt::Continue => {}
        VirStmt::Expr(e) => collect_mutated_vars_expr(e, out),
    }
}

fn expr_mentions_var(expr: &VirExpr, var: &str) -> bool {
    match expr {
        VirExpr::Unit
        | VirExpr::BoolLit(_)
        | VirExpr::IntLit(_)
        | VirExpr::U64Lit(_)
        | VirExpr::I64Lit(_)
        | VirExpr::I128Lit(_)
        | VirExpr::OptionNone { .. } => false,
        VirExpr::Var(name) => name == var,
        VirExpr::Unary { expr: inner, .. }
        | VirExpr::TupleProj { tuple: inner, .. }
        | VirExpr::OptionSome(inner)
        | VirExpr::FieldAccess { base: inner, .. }
        | VirExpr::Return(inner) => expr_mentions_var(inner, var),
        VirExpr::Binary { lhs, rhs, .. } => {
            expr_mentions_var(lhs, var) || expr_mentions_var(rhs, var)
        }
        VirExpr::TupleLit(xs) | VirExpr::ListLit { items: xs, .. } => {
            xs.iter().any(|x| expr_mentions_var(x, var))
        }
        VirExpr::MapLit { entries, .. } => entries
            .iter()
            .any(|(k, v)| expr_mentions_var(k, var) || expr_mentions_var(v, var)),
        VirExpr::StructLit { fields, .. } => fields.iter().any(|(_, v)| expr_mentions_var(v, var)),
        VirExpr::EnumVariant { payload, .. } => {
            payload.as_ref().is_some_and(|p| expr_mentions_var(p, var))
        }
        VirExpr::Call { args, .. } => args.iter().any(|a| expr_mentions_var(&a.expr, var)),
        VirExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            expr_mentions_var(cond, var)
                || expr_mentions_var(then_branch, var)
                || else_branch
                    .as_ref()
                    .is_some_and(|eb| expr_mentions_var(eb, var))
        }
        VirExpr::Match { scrutinee, arms } => {
            expr_mentions_var(scrutinee, var)
                || arms.iter().any(|a| {
                    a.guard.as_ref().is_some_and(|g| expr_mentions_var(g, var))
                        || expr_mentions_var(&a.body, var)
                })
        }
        VirExpr::Block { stmts, tail } => {
            stmts.iter().any(|s| stmt_mentions_var(s, var))
                || tail.as_ref().is_some_and(|t| expr_mentions_var(t, var))
        }
        VirExpr::ContainerOp(op) => match op {
            VirContainerOp::ListConcat { lhs, rhs } => {
                expr_mentions_var(lhs, var) || expr_mentions_var(rhs, var)
            }
            VirContainerOp::ListLen(e)
            | VirContainerOp::ListIsEmpty(e)
            | VirContainerOp::ListSumInt(e)
            | VirContainerOp::MapLen(e)
            | VirContainerOp::MapIsEmpty(e)
            | VirContainerOp::MapKeys(e)
            | VirContainerOp::MapValues(e) => expr_mentions_var(e, var),
            VirContainerOp::ListGet { list: a, index: b }
            | VirContainerOp::ListContains { list: a, elem: b }
            | VirContainerOp::ListPush { list: a, elem: b }
            | VirContainerOp::MapContains { map: a, key: b }
            | VirContainerOp::MapGet { map: a, key: b }
            | VirContainerOp::MapRemove { map: a, key: b } => {
                expr_mentions_var(a, var) || expr_mentions_var(b, var)
            }
            VirContainerOp::MapInsert { map, key, val } => {
                expr_mentions_var(map, var)
                    || expr_mentions_var(key, var)
                    || expr_mentions_var(val, var)
            }
            VirContainerOp::ListMap { list, body, .. }
            | VirContainerOp::ListFilter { list, body, .. } => {
                expr_mentions_var(list, var) || expr_mentions_var(body, var)
            }
            VirContainerOp::ListFold {
                list, init, body, ..
            } => {
                expr_mentions_var(list, var)
                    || expr_mentions_var(init, var)
                    || expr_mentions_var(body, var)
            }
            VirContainerOp::MapMapValues { map, body, .. } => {
                expr_mentions_var(map, var) || expr_mentions_var(body, var)
            }
        },
    }
}

fn stmt_mentions_var(stmt: &VirStmt, var: &str) -> bool {
    match stmt {
        VirStmt::Let { value, .. } => expr_mentions_var(value, var),
        VirStmt::Assign { target, value } => target == var || expr_mentions_var(value, var),
        VirStmt::MapSet { target, key, val } => {
            target == var || expr_mentions_var(key, var) || expr_mentions_var(val, var)
        }
        VirStmt::MapRemove { target, key } => target == var || expr_mentions_var(key, var),
        VirStmt::ListPush { target, elem } => target == var || expr_mentions_var(elem, var),
        VirStmt::ForList { list, body, .. } => {
            expr_mentions_var(list, var) || body.iter().any(|s| stmt_mentions_var(s, var))
        }
        VirStmt::ForMap { map, body, .. } => {
            expr_mentions_var(map, var) || body.iter().any(|s| stmt_mentions_var(s, var))
        }
        VirStmt::Break | VirStmt::Continue => false,
        VirStmt::Expr(e) => expr_mentions_var(e, var),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use vouch_vir::{VirMatchArm, VirParam};

    fn ledger_ty() -> VirType {
        VirType::Map(Box::new(VirType::u64()), Box::new(VirType::big_int()))
    }

    fn transfer_ty() -> VirType {
        VirType::Struct("Transfer".to_string())
    }

    fn status_ty() -> VirType {
        VirType::Enum("Status".to_string())
    }

    fn outcome_ty() -> VirType {
        VirType::Enum("Outcome".to_string())
    }

    fn var(name: &str) -> VirExpr {
        VirExpr::Var(name.to_string())
    }

    fn field(base: VirExpr, name: &str) -> VirExpr {
        VirExpr::FieldAccess {
            base: Box::new(base),
            field: name.to_string(),
        }
    }

    fn status_lit(variant: &str) -> VirExpr {
        VirExpr::EnumVariant {
            enum_name: "Status".to_string(),
            variant_name: variant.to_string(),
            payload: None,
        }
    }

    fn rollback_and_reject(do_rollback: bool) -> Vec<VirStmt> {
        let mut stmts = Vec::new();
        if do_rollback {
            stmts.push(VirStmt::ForMap {
                key_pat: VirPattern::Bind("rid".to_string()),
                val_pat: VirPattern::Bind("orig".to_string()),
                map: var("saved"),
                body: vec![VirStmt::MapSet {
                    target: "ledger".to_string(),
                    key: var("rid"),
                    val: var("orig"),
                }],
            });
        }
        stmts.push(VirStmt::Expr(VirExpr::Return(Box::new(status_lit(
            "Rejected",
        )))));
        stmts
    }

    fn build_settle_batch_fn(name: &str, with_rollback: bool) -> VirFn {
        let invalid_tx_cond = VirExpr::Binary {
            op: VirBinOp::Or,
            operand_ty: VirType::Bool,
            lhs: Box::new(VirExpr::Binary {
                op: VirBinOp::Le,
                operand_ty: VirType::big_int(),
                lhs: Box::new(field(var("t"), "amount")),
                rhs: Box::new(VirExpr::IntLit("0".to_string())),
            }),
            rhs: Box::new(VirExpr::Binary {
                op: VirBinOp::Eq,
                operand_ty: VirType::u64(),
                lhs: Box::new(field(var("t"), "from")),
                rhs: Box::new(field(var("t"), "to")),
            }),
        };

        let save_if_absent = |acct_field: &str, bal_var: &str| {
            VirStmt::Expr(VirExpr::If {
                cond: Box::new(VirExpr::Unary {
                    op: VirUnaryOp::Not,
                    operand_ty: VirType::Bool,
                    expr: Box::new(VirExpr::ContainerOp(VirContainerOp::MapContains {
                        map: Box::new(var("saved")),
                        key: Box::new(field(var("t"), acct_field)),
                    })),
                }),
                then_branch: Box::new(VirExpr::Block {
                    stmts: vec![VirStmt::MapSet {
                        target: "saved".to_string(),
                        key: field(var("t"), acct_field),
                        val: var(bal_var),
                    }],
                    tail: None,
                }),
                else_branch: None,
            })
        };

        let tx_loop = VirStmt::ForList {
            elem_pat: VirPattern::Bind("t".to_string()),
            list: var("txs"),
            body: vec![
                VirStmt::Expr(VirExpr::If {
                    cond: Box::new(invalid_tx_cond),
                    then_branch: Box::new(VirExpr::Block {
                        stmts: rollback_and_reject(with_rollback),
                        tail: None,
                    }),
                    else_branch: None,
                }),
                VirStmt::Expr(VirExpr::Match {
                    scrutinee: Box::new(VirExpr::TupleLit(vec![
                        VirExpr::ContainerOp(VirContainerOp::MapGet {
                            map: Box::new(var("ledger")),
                            key: Box::new(field(var("t"), "from")),
                        }),
                        VirExpr::ContainerOp(VirContainerOp::MapGet {
                            map: Box::new(var("ledger")),
                            key: Box::new(field(var("t"), "to")),
                        }),
                    ])),
                    arms: vec![
                        VirMatchArm {
                            pattern: VirPattern::Tuple(vec![
                                VirPattern::OptionSome(Box::new(VirPattern::Bind(
                                    "from_bal".to_string(),
                                ))),
                                VirPattern::OptionSome(Box::new(VirPattern::Bind(
                                    "to_bal".to_string(),
                                ))),
                            ]),
                            guard: None,
                            body: VirExpr::Block {
                                stmts: vec![
                                    save_if_absent("from", "from_bal"),
                                    save_if_absent("to", "to_bal"),
                                    VirStmt::MapSet {
                                        target: "ledger".to_string(),
                                        key: field(var("t"), "from"),
                                        val: VirExpr::Binary {
                                            op: VirBinOp::Sub,
                                            operand_ty: VirType::big_int(),
                                            lhs: Box::new(var("from_bal")),
                                            rhs: Box::new(field(var("t"), "amount")),
                                        },
                                    },
                                    VirStmt::MapSet {
                                        target: "ledger".to_string(),
                                        key: field(var("t"), "to"),
                                        val: VirExpr::Binary {
                                            op: VirBinOp::Add,
                                            operand_ty: VirType::big_int(),
                                            lhs: Box::new(var("to_bal")),
                                            rhs: Box::new(field(var("t"), "amount")),
                                        },
                                    },
                                ],
                                tail: None,
                            },
                        },
                        VirMatchArm {
                            pattern: VirPattern::Wildcard,
                            guard: None,
                            body: VirExpr::Block {
                                stmts: rollback_and_reject(with_rollback),
                                tail: None,
                            },
                        },
                    ],
                }),
            ],
        };

        let check_final_loop = VirStmt::ForMap {
            key_pat: VirPattern::Bind("id".to_string()),
            val_pat: VirPattern::Wildcard,
            map: var("saved"),
            body: vec![VirStmt::Expr(VirExpr::Match {
                scrutinee: Box::new(VirExpr::ContainerOp(VirContainerOp::MapGet {
                    map: Box::new(var("ledger")),
                    key: Box::new(var("id")),
                })),
                arms: vec![
                    VirMatchArm {
                        pattern: VirPattern::OptionSome(Box::new(VirPattern::Bind(
                            "final_bal".to_string(),
                        ))),
                        guard: Some(VirExpr::Binary {
                            op: VirBinOp::Lt,
                            operand_ty: VirType::big_int(),
                            lhs: Box::new(var("final_bal")),
                            rhs: Box::new(VirExpr::IntLit("0".to_string())),
                        }),
                        body: VirExpr::Block {
                            stmts: rollback_and_reject(with_rollback),
                            tail: None,
                        },
                    },
                    VirMatchArm {
                        pattern: VirPattern::Wildcard,
                        guard: None,
                        body: VirExpr::Unit,
                    },
                ],
            })],
        };

        VirFn {
            is_pub: true,
            name: name.to_string(),
            params: vec![
                VirParam {
                    name: "ledger".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::InOutMut,
                },
                VirParam {
                    name: "txs".to_string(),
                    ty: VirType::List(Box::new(transfer_ty())),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: status_ty(),
            body: VirExpr::Block {
                stmts: vec![
                    VirStmt::Let {
                        name: "saved".to_string(),
                        mutable: true,
                        ty: ledger_ty(),
                        value: VirExpr::MapLit {
                            key_ty: VirType::u64(),
                            val_ty: VirType::big_int(),
                            entries: vec![],
                        },
                    },
                    tx_loop,
                    check_final_loop,
                ],
                tail: Some(Box::new(status_lit("Committed"))),
            },
        }
    }

    fn build_full_test_module() -> VirModule {
        let structs = vec![VirStructDecl {
            is_pub: true,
            name: "Transfer".to_string(),
            fields: vec![
                ("from".to_string(), VirType::u64()),
                ("to".to_string(), VirType::u64()),
                ("amount".to_string(), VirType::big_int()),
            ],
        }];

        let enums = vec![
            VirEnumDecl {
                is_pub: true,
                name: "Outcome".to_string(),
                variants: vec![
                    ("Commit".to_string(), Some(ledger_ty())),
                    ("Reject".to_string(), None),
                ],
            },
            VirEnumDecl {
                is_pub: true,
                name: "Status".to_string(),
                variants: vec![
                    ("Committed".to_string(), None),
                    ("Rejected".to_string(), None),
                ],
            },
        ];

        // `nonnegative(l: &Ledger) -> bool` using lowered bounded forall + early-exit Break
        let nonnegative_fn = VirFn {
            is_pub: true,
            name: "nonnegative".to_string(),
            params: vec![VirParam {
                name: "l".to_string(),
                ty: ledger_ty(),
                mode: VirPassMode::ByRef,
            }],
            ret_ty: VirType::Bool,
            body: VirExpr::Block {
                stmts: vec![
                    VirStmt::Let {
                        name: "all_ok".to_string(),
                        mutable: true,
                        ty: VirType::Bool,
                        value: VirExpr::BoolLit(true),
                    },
                    VirStmt::ForMap {
                        key_pat: VirPattern::Wildcard,
                        val_pat: VirPattern::Bind("b".to_string()),
                        map: var("l"),
                        body: vec![VirStmt::Expr(VirExpr::If {
                            cond: Box::new(VirExpr::Unary {
                                op: VirUnaryOp::Not,
                                operand_ty: VirType::Bool,
                                expr: Box::new(VirExpr::Binary {
                                    op: VirBinOp::Ge,
                                    operand_ty: VirType::big_int(),
                                    lhs: Box::new(var("b")),
                                    rhs: Box::new(VirExpr::IntLit("0".to_string())),
                                }),
                            }),
                            then_branch: Box::new(VirExpr::Block {
                                stmts: vec![
                                    VirStmt::Assign {
                                        target: "all_ok".to_string(),
                                        value: VirExpr::BoolLit(false),
                                    },
                                    VirStmt::Break,
                                ],
                                tail: None,
                            }),
                            else_branch: None,
                        })],
                    },
                ],
                tail: Some(Box::new(var("all_ok"))),
            },
        };

        // Pure reference `settle_model` exercising `map_map_values`, `list_filter`, `list_map`, `list_sum_int`
        let settle_model_fn = VirFn {
            is_pub: true,
            name: "settle_model".to_string(),
            params: vec![
                VirParam {
                    name: "before".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::ByRef,
                },
                VirParam {
                    name: "txs".to_string(),
                    ty: VirType::List(Box::new(transfer_ty())),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: outcome_ty(),
            body: VirExpr::Block {
                stmts: vec![
                    VirStmt::ForList {
                        elem_pat: VirPattern::Bind("t".to_string()),
                        list: var("txs"),
                        body: vec![VirStmt::Expr(VirExpr::If {
                            cond: Box::new(VirExpr::Binary {
                                op: VirBinOp::Or,
                                operand_ty: VirType::Bool,
                                lhs: Box::new(VirExpr::Binary {
                                    op: VirBinOp::Or,
                                    operand_ty: VirType::Bool,
                                    lhs: Box::new(VirExpr::Binary {
                                        op: VirBinOp::Le,
                                        operand_ty: VirType::big_int(),
                                        lhs: Box::new(field(var("t"), "amount")),
                                        rhs: Box::new(VirExpr::IntLit("0".to_string())),
                                    }),
                                    rhs: Box::new(VirExpr::Binary {
                                        op: VirBinOp::Eq,
                                        operand_ty: VirType::u64(),
                                        lhs: Box::new(field(var("t"), "from")),
                                        rhs: Box::new(field(var("t"), "to")),
                                    }),
                                }),
                                rhs: Box::new(VirExpr::Binary {
                                    op: VirBinOp::Or,
                                    operand_ty: VirType::Bool,
                                    lhs: Box::new(VirExpr::Unary {
                                        op: VirUnaryOp::Not,
                                        operand_ty: VirType::Bool,
                                        expr: Box::new(VirExpr::ContainerOp(
                                            VirContainerOp::MapContains {
                                                map: Box::new(var("before")),
                                                key: Box::new(field(var("t"), "from")),
                                            },
                                        )),
                                    }),
                                    rhs: Box::new(VirExpr::Unary {
                                        op: VirUnaryOp::Not,
                                        operand_ty: VirType::Bool,
                                        expr: Box::new(VirExpr::ContainerOp(
                                            VirContainerOp::MapContains {
                                                map: Box::new(var("before")),
                                                key: Box::new(field(var("t"), "to")),
                                            },
                                        )),
                                    }),
                                }),
                            }),
                            then_branch: Box::new(VirExpr::Return(Box::new(
                                VirExpr::EnumVariant {
                                    enum_name: "Outcome".to_string(),
                                    variant_name: "Reject".to_string(),
                                    payload: None,
                                },
                            ))),
                            else_branch: None,
                        })],
                    },
                    VirStmt::Let {
                        name: "after".to_string(),
                        mutable: false,
                        ty: ledger_ty(),
                        value: VirExpr::ContainerOp(VirContainerOp::MapMapValues {
                            map: Box::new(var("before")),
                            key_name: "id".to_string(),
                            key_ty: VirType::u64(),
                            val_name: "balance".to_string(),
                            val_ty: VirType::big_int(),
                            body: Box::new(VirExpr::Binary {
                                op: VirBinOp::Sub,
                                operand_ty: VirType::big_int(),
                                lhs: Box::new(VirExpr::Binary {
                                    op: VirBinOp::Add,
                                    operand_ty: VirType::big_int(),
                                    lhs: Box::new(var("balance")),
                                    rhs: Box::new(VirExpr::ContainerOp(
                                        VirContainerOp::ListSumInt(Box::new(VirExpr::ContainerOp(
                                            VirContainerOp::ListMap {
                                                list: Box::new(VirExpr::ContainerOp(
                                                    VirContainerOp::ListFilter {
                                                        list: Box::new(var("txs")),
                                                        param_name: "t".to_string(),
                                                        param_ty: transfer_ty(),
                                                        body: Box::new(VirExpr::Binary {
                                                            op: VirBinOp::Eq,
                                                            operand_ty: VirType::u64(),
                                                            lhs: Box::new(field(var("t"), "to")),
                                                            rhs: Box::new(var("id")),
                                                        }),
                                                    },
                                                )),
                                                param_name: "t".to_string(),
                                                param_ty: transfer_ty(),
                                                body: Box::new(field(var("t"), "amount")),
                                            },
                                        ))),
                                    )),
                                }),
                                rhs: Box::new(VirExpr::ContainerOp(VirContainerOp::ListSumInt(
                                    Box::new(VirExpr::ContainerOp(VirContainerOp::ListMap {
                                        list: Box::new(VirExpr::ContainerOp(
                                            VirContainerOp::ListFilter {
                                                list: Box::new(var("txs")),
                                                param_name: "t".to_string(),
                                                param_ty: transfer_ty(),
                                                body: Box::new(VirExpr::Binary {
                                                    op: VirBinOp::Eq,
                                                    operand_ty: VirType::u64(),
                                                    lhs: Box::new(field(var("t"), "from")),
                                                    rhs: Box::new(var("id")),
                                                }),
                                            },
                                        )),
                                        param_name: "t".to_string(),
                                        param_ty: transfer_ty(),
                                        body: Box::new(field(var("t"), "amount")),
                                    })),
                                ))),
                            }),
                        }),
                    },
                ],
                tail: Some(Box::new(VirExpr::If {
                    cond: Box::new(VirExpr::Call {
                        callee: "nonnegative".to_string(),
                        args: vec![VirCallArg::by_ref(var("after"))],
                    }),
                    then_branch: Box::new(VirExpr::EnumVariant {
                        enum_name: "Outcome".to_string(),
                        variant_name: "Commit".to_string(),
                        payload: Some(Box::new(var("after"))),
                    }),
                    else_branch: Some(Box::new(VirExpr::EnumVariant {
                        enum_name: "Outcome".to_string(),
                        variant_name: "Reject".to_string(),
                        payload: None,
                    })),
                })),
            },
        };

        // >128-bit BigInt arithmetic helper
        let bigint_over_128_fn = VirFn {
            is_pub: true,
            name: "bigint_over_128".to_string(),
            params: vec![VirParam {
                name: "x".to_string(),
                ty: VirType::big_int(),
                mode: VirPassMode::ByRef,
            }],
            ret_ty: VirType::Tuple(vec![
                VirType::big_int(),
                VirType::big_int(),
                VirType::big_int(),
            ]),
            body: VirExpr::Block {
                stmts: vec![
                    VirStmt::Let {
                        name: "huge".to_string(),
                        mutable: false,
                        ty: VirType::big_int(),
                        value: VirExpr::IntLit(
                            "340282366920938463463374607431768211456000000000000".to_string(),
                        ),
                    },
                    VirStmt::Let {
                        name: "prod".to_string(),
                        mutable: false,
                        ty: VirType::big_int(),
                        value: VirExpr::Binary {
                            op: VirBinOp::Add,
                            operand_ty: VirType::big_int(),
                            lhs: Box::new(VirExpr::Binary {
                                op: VirBinOp::Mul,
                                operand_ty: VirType::big_int(),
                                lhs: Box::new(var("huge")),
                                rhs: Box::new(var("x")),
                            }),
                            rhs: Box::new(VirExpr::IntLit("7".to_string())),
                        },
                    },
                ],
                tail: Some(Box::new(VirExpr::TupleLit(vec![
                    var("prod"),
                    VirExpr::Binary {
                        op: VirBinOp::Div,
                        operand_ty: VirType::big_int(),
                        lhs: Box::new(VirExpr::IntLit("-7".to_string())),
                        rhs: Box::new(VirExpr::IntLit("2".to_string())),
                    },
                    VirExpr::Binary {
                        op: VirBinOp::Mod,
                        operand_ty: VirType::big_int(),
                        lhs: Box::new(VirExpr::IntLit("-7".to_string())),
                        rhs: Box::new(VirExpr::IntLit("2".to_string())),
                    },
                ]))),
            },
        };

        // Checked u64 addition helper
        let u64_add_fn = VirFn {
            is_pub: true,
            name: "u64_add_checked".to_string(),
            params: vec![
                VirParam {
                    name: "a".to_string(),
                    ty: VirType::u64(),
                    mode: VirPassMode::ByVal,
                },
                VirParam {
                    name: "b".to_string(),
                    ty: VirType::u64(),
                    mode: VirPassMode::ByVal,
                },
            ],
            ret_ty: VirType::u64(),
            body: VirExpr::Binary {
                op: VirBinOp::Add,
                operand_ty: VirType::u64(),
                lhs: Box::new(var("a")),
                rhs: Box::new(var("b")),
            },
        };

        // Match with BigInt literal patterns + guards
        let classify_int_fn = VirFn {
            is_pub: true,
            name: "classify_int".to_string(),
            params: vec![VirParam {
                name: "n".to_string(),
                ty: VirType::Option(Box::new(VirType::big_int())),
                mode: VirPassMode::ByRef,
            }],
            ret_ty: VirType::big_int(),
            body: VirExpr::Match {
                scrutinee: Box::new(var("n")),
                arms: vec![
                    VirMatchArm {
                        pattern: VirPattern::OptionNone,
                        guard: None,
                        body: VirExpr::IntLit("-1".to_string()),
                    },
                    VirMatchArm {
                        pattern: VirPattern::OptionSome(Box::new(VirPattern::IntLit(
                            "0".to_string(),
                        ))),
                        guard: None,
                        body: VirExpr::IntLit("100".to_string()),
                    },
                    VirMatchArm {
                        pattern: VirPattern::OptionSome(Box::new(VirPattern::IntLit(
                            "340282366920938463463374607431768211457".to_string(),
                        ))),
                        guard: None,
                        body: VirExpr::IntLit("999".to_string()),
                    },
                    VirMatchArm {
                        pattern: VirPattern::OptionSome(Box::new(VirPattern::Bind(
                            "k".to_string(),
                        ))),
                        guard: Some(VirExpr::Binary {
                            op: VirBinOp::Lt,
                            operand_ty: VirType::big_int(),
                            lhs: Box::new(var("k")),
                            rhs: Box::new(VirExpr::IntLit("0".to_string())),
                        }),
                        body: VirExpr::Unary {
                            op: VirUnaryOp::Neg,
                            operand_ty: VirType::big_int(),
                            expr: Box::new(var("k")),
                        },
                    },
                    VirMatchArm {
                        pattern: VirPattern::OptionSome(Box::new(VirPattern::Bind(
                            "k".to_string(),
                        ))),
                        guard: None,
                        body: VirExpr::Binary {
                            op: VirBinOp::Add,
                            operand_ty: VirType::big_int(),
                            lhs: Box::new(var("k")),
                            rhs: Box::new(VirExpr::IntLit("1".to_string())),
                        },
                    },
                ],
            },
        };

        // Helper testing E0502 avoidance: calls `settle_batch` with `inout ledger`
        // AND an extra non-inout arg referencing `ledger` (e.g. `map_len(ledger)`).
        let apply_and_tag_fn = VirFn {
            is_pub: true,
            name: "record_len_in_ledger".to_string(),
            params: vec![
                VirParam {
                    name: "ledger".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::InOutMut,
                },
                VirParam {
                    name: "tag".to_string(),
                    ty: VirType::big_int(),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: VirType::Unit,
            body: VirExpr::Block {
                stmts: vec![VirStmt::MapSet {
                    target: "ledger".to_string(),
                    key: VirExpr::U64Lit(99),
                    val: var("tag"),
                }],
                tail: None,
            },
        };

        let call_with_e0502_risk_fn = VirFn {
            is_pub: true,
            name: "call_with_hoisted_args".to_string(),
            params: vec![VirParam {
                name: "ledger".to_string(),
                ty: ledger_ty(),
                mode: VirPassMode::InOutMut,
            }],
            ret_ty: VirType::Unit,
            body: VirExpr::Block {
                stmts: vec![
                    VirStmt::Expr(VirExpr::Call {
                        callee: "record_len_in_ledger".to_string(),
                        args: vec![
                            VirCallArg::inout(var("ledger")),
                            VirCallArg::by_ref(VirExpr::ContainerOp(VirContainerOp::MapLen(
                                Box::new(var("ledger")),
                            ))),
                        ],
                    }),
                    // Also test in-place MapSet whose value reads the same map + MapRemove + ListPush
                    VirStmt::MapSet {
                        target: "ledger".to_string(),
                        key: VirExpr::U64Lit(100),
                        val: VirExpr::ContainerOp(VirContainerOp::MapLen(Box::new(var("ledger")))),
                    },
                    VirStmt::MapRemove {
                        target: "ledger".to_string(),
                        key: VirExpr::U64Lit(99),
                    },
                ],
                tail: None,
            },
        };

        VirModule::new(
            structs,
            enums,
            vec![
                nonnegative_fn,
                settle_model_fn,
                build_settle_batch_fn("settle_batch", true),
                build_settle_batch_fn("settle_batch_no_rollback", false),
                bigint_over_128_fn,
                u64_add_fn,
                classify_int_fn,
                apply_and_tag_fn,
                call_with_e0502_risk_fn,
            ],
        )
    }

    #[test]
    fn emit_compile_and_run_settlement_and_arith_e2e() {
        // Ensure `vouch_rt` is linked as a dev-dependency so `libvouch_rt-*.rlib` exists in deps/.
        assert_eq!(vouch_rt::int(0), vouch_rt::Int::from(0));

        let module = build_full_test_module();
        let rust_src = emit_rust(&module);

        assert!(rust_src.starts_with("#![forbid(unsafe_code)]"));
        assert!(rust_src.contains("use vouch_rt::*;"));
        assert!(!rust_src.contains("HashMap"));

        let harness = r#"
#![forbid(unsafe_code)]

use vouch_gen::*;
use vouch_rt::*;

fn mk_ledger(entries: &[(u64, i64)]) -> BTreeMap<u64, Int> {
    let mut m = BTreeMap::new();
    for &(k, v) in entries {
        m.insert(k, int(v));
    }
    m
}

fn tx(from: u64, to: u64, amount: i64) -> Transfer {
    Transfer {
        from,
        to,
        amount: int(amount),
    }
}

fn main() {
    // DEC-001: {1:1, 2:0, 3:0}, [2->3:1, 1->2:1] => Committed, {1:0, 2:0, 3:1}
    let dec1_txs = vec![tx(2, 3, 1), tx(1, 2, 1)];
    let mut l1 = mk_ledger(&[(1, 1), (2, 0), (3, 0)]);
    let expected1 = mk_ledger(&[(1, 0), (2, 0), (3, 1)]);
    assert_eq!(settle_model(&l1, &dec1_txs), Outcome::Commit(expected1.clone()));
    assert_eq!(settle_batch(&mut l1, &dec1_txs), Status::Committed);
    assert_eq!(l1, expected1);

    // DEC-002: {1:0, 2:0}, [1->2:1, 2->1:1] => Committed, {1:0, 2:0}
    let dec2_txs = vec![tx(1, 2, 1), tx(2, 1, 1)];
    let mut l2 = mk_ledger(&[(1, 0), (2, 0)]);
    let expected2 = mk_ledger(&[(1, 0), (2, 0)]);
    assert_eq!(settle_model(&l2, &dec2_txs), Outcome::Commit(expected2.clone()));
    assert_eq!(settle_batch(&mut l2, &dec2_txs), Status::Committed);
    assert_eq!(l2, expected2);

    // DEC-003: {1:1, 2:0}, [1->2:1, 1->1:1] => Rejected
    let dec3_txs = vec![tx(1, 2, 1), tx(1, 1, 1)];
    let dec3_init = mk_ledger(&[(1, 1), (2, 0)]);
    assert_eq!(settle_model(&dec3_init, &dec3_txs), Outcome::Reject);

    // settle_batch restores ledger cleanly on DEC-003
    let mut l3_ok = dec3_init.clone();
    assert_eq!(settle_batch(&mut l3_ok, &dec3_txs), Status::Rejected);
    assert_eq!(l3_ok, dec3_init);

    // settle_batch also restores ledger when final balance goes negative
    let neg_txs = vec![tx(1, 2, 2)];
    let mut l_neg = dec3_init.clone();
    assert_eq!(settle_batch(&mut l_neg, &neg_txs), Status::Rejected);
    assert_eq!(l_neg, dec3_init);

    // settle_batch_no_rollback faithfully compiles WITHOUT injected rollback:
    // returns Status::Rejected AND leaves &mut ledger dirty at {1: 0, 2: 1}
    let mut l3_dirty = dec3_init.clone();
    assert_eq!(settle_batch_no_rollback(&mut l3_dirty, &dec3_txs), Status::Rejected);
    assert_eq!(l3_dirty, mk_ledger(&[(1, 0), (2, 1)]));

    // >128-bit BigInt exact arithmetic + VCL-matching truncating div/rem
    let (prod, q, r) = bigint_over_128(&int(3));
    assert_eq!(
        prod,
        int_from_str("1020847100762815390390123822295304634368000000000007")
    );
    assert_eq!(q, int(-3));
    assert_eq!(r, int(-1));

    // Checked u64 arithmetic: normal + overflow panic caught via catch_unwind
    assert_eq!(u64_add_checked(10, 32), 42);
    let overflow = std::panic::catch_unwind(|| u64_add_checked(u64::MAX, 1));
    assert!(overflow.is_err(), "expected u64_add_checked overflow to panic");

    // BigInt literal pattern matching (including >128-bit) and guards
    assert_eq!(classify_int(&None), int(-1));
    assert_eq!(classify_int(&Some(int(0))), int(100));
    assert_eq!(
        classify_int(&Some(int_from_str("340282366920938463463374607431768211457"))),
        int(999)
    );
    assert_eq!(classify_int(&Some(int(-42))), int(42));
    assert_eq!(classify_int(&Some(int(5))), int(6));

    // E0502-safe inout call hoisting + self-referencing MapSet + MapRemove
    let mut l_hoist = mk_ledger(&[(1, 10), (2, 20)]);
    call_with_hoisted_args(&mut l_hoist);
    // Initial len was 2 -> inserted key 99 = 2 (len became 3) -> inserted key 100 = 3 -> removed key 99
    assert_eq!(l_hoist, mk_ledger(&[(1, 10), (2, 20), (100, 3)]));

    println!("ALL_RUST_E2E_ASSERTIONS_PASSED");
}
"#;

        let run = compile_and_run_rust_harness(&rust_src, harness).unwrap_or_else(|e| {
            panic!(
                "failed to compile/run generated Rust:\n{e}\n\n--- Generated source ---\n{rust_src}"
            )
        });

        assert_eq!(
            run.exit_code, 0,
            "harness failed with exit {}:\nstdout:\n{}\nstderr:\n{}\n--- Generated source ---\n{}",
            run.exit_code, run.stdout, run.stderr, rust_src
        );
        assert!(
            run.stdout.contains("ALL_RUST_E2E_ASSERTIONS_PASSED"),
            "unexpected stdout: {}",
            run.stdout
        );
    }

    #[test]
    fn emit_compile_and_run_checked_i64_i128_and_containers() {
        assert_eq!(vouch_rt::int(0), vouch_rt::Int::from(0));

        let module = VirModule::new(
            vec![],
            vec![],
            vec![
                VirFn {
                    is_pub: true,
                    name: "i64_div_neg".to_string(),
                    params: vec![
                        VirParam {
                            name: "a".to_string(),
                            ty: VirType::i64(),
                            mode: VirPassMode::ByVal,
                        },
                        VirParam {
                            name: "b".to_string(),
                            ty: VirType::i64(),
                            mode: VirPassMode::ByVal,
                        },
                    ],
                    ret_ty: VirType::i64(),
                    body: VirExpr::Unary {
                        op: VirUnaryOp::Neg,
                        operand_ty: VirType::i64(),
                        expr: Box::new(VirExpr::Binary {
                            op: VirBinOp::Div,
                            operand_ty: VirType::i64(),
                            lhs: Box::new(var("a")),
                            rhs: Box::new(var("b")),
                        }),
                    },
                },
                VirFn {
                    is_pub: true,
                    name: "i128_mul_checked".to_string(),
                    params: vec![
                        VirParam {
                            name: "a".to_string(),
                            ty: VirType::i128(),
                            mode: VirPassMode::ByVal,
                        },
                        VirParam {
                            name: "b".to_string(),
                            ty: VirType::i128(),
                            mode: VirPassMode::ByVal,
                        },
                    ],
                    ret_ty: VirType::i128(),
                    body: VirExpr::Binary {
                        op: VirBinOp::Mul,
                        operand_ty: VirType::i128(),
                        lhs: Box::new(var("a")),
                        rhs: Box::new(var("b")),
                    },
                },
                VirFn {
                    is_pub: true,
                    name: "push_and_fold".to_string(),
                    params: vec![VirParam {
                        name: "xs".to_string(),
                        ty: VirType::List(Box::new(VirType::big_int())),
                        mode: VirPassMode::InOutMut,
                    }],
                    ret_ty: VirType::big_int(),
                    body: VirExpr::Block {
                        stmts: vec![
                            // Self-referencing push: xs.push(xs.len())
                            VirStmt::ListPush {
                                target: "xs".to_string(),
                                elem: VirExpr::ContainerOp(VirContainerOp::ListLen(Box::new(var(
                                    "xs",
                                )))),
                            },
                        ],
                        tail: Some(Box::new(VirExpr::ContainerOp(VirContainerOp::ListFold {
                            list: Box::new(VirExpr::ContainerOp(VirContainerOp::ListConcat {
                                lhs: Box::new(var("xs")),
                                rhs: Box::new(VirExpr::ListLit {
                                    elem_ty: VirType::big_int(),
                                    items: vec![VirExpr::IntLit("100".to_string())],
                                }),
                            })),
                            init: Box::new(VirExpr::IntLit("0".to_string())),
                            acc_name: "acc".to_string(),
                            acc_ty: VirType::big_int(),
                            elem_name: "x".to_string(),
                            elem_ty: VirType::big_int(),
                            body: Box::new(VirExpr::Binary {
                                op: VirBinOp::Add,
                                operand_ty: VirType::big_int(),
                                lhs: Box::new(var("acc")),
                                rhs: Box::new(var("x")),
                            }),
                        }))),
                    },
                },
            ],
        );

        let rust_src = emit_rust(&module);
        let harness = r#"
#![forbid(unsafe_code)]

use vouch_gen::*;
use vouch_rt::*;

fn main() {
    assert_eq!(i64_div_neg(-7, 2), 3);
    assert!(std::panic::catch_unwind(|| i64_div_neg(i64::MIN, -1)).is_err());
    assert!(std::panic::catch_unwind(|| i64_div_neg(i64::MIN, 1)).is_err());
    assert!(std::panic::catch_unwind(|| i64_div_neg(1, 0)).is_err());

    assert_eq!(i128_mul_checked(6, 7), 42);
    assert!(std::panic::catch_unwind(|| i128_mul_checked(i128::MAX, 2)).is_err());

    let mut xs = vec![int(10), int(20)];
    let total = push_and_fold(&mut xs);
    assert_eq!(xs, vec![int(10), int(20), int(2)]);
    assert_eq!(total, int(132));
}
"#;

        let run = compile_and_run_rust_harness(&rust_src, harness)
            .unwrap_or_else(|e| panic!("failed:\n{e}\n--- Source ---\n{rust_src}"));
        assert_eq!(run.exit_code, 0, "stderr:\n{}", run.stderr);
    }

    #[test]
    fn emit_compile_and_run_edge_cases() {
        assert_eq!(vouch_rt::int(0), vouch_rt::Int::from(0));

        // Covers: Rust 2024 keywords (`gen`, `type`), non-empty MapLit, empty ListLit,
        // OptionNone, TupleProj + FieldAccess chaining, self-referencing Assign on InOutMut Int,
        // nested tuple IntLit pattern + user guard, EnumVariant payload pattern, and all remaining container ops.
        let module = VirModule::new(
            vec![VirStructDecl {
                is_pub: true,
                name: "Item".to_string(),
                fields: vec![
                    ("type".to_string(), VirType::u64()),
                    ("gen".to_string(), VirType::big_int()),
                ],
            }],
            vec![VirEnumDecl {
                is_pub: true,
                name: "Wrap".to_string(),
                variants: vec![
                    ("Val".to_string(), Some(VirType::big_int())),
                    ("Empty".to_string(), None),
                ],
            }],
            vec![
                VirFn {
                    is_pub: true,
                    name: "bump_inout_int".to_string(),
                    params: vec![VirParam {
                        name: "x".to_string(),
                        ty: VirType::big_int(),
                        mode: VirPassMode::InOutMut,
                    }],
                    ret_ty: VirType::Unit,
                    body: VirExpr::Block {
                        stmts: vec![VirStmt::Assign {
                            target: "x".to_string(),
                            value: VirExpr::Binary {
                                op: VirBinOp::Add,
                                operand_ty: VirType::big_int(),
                                lhs: Box::new(var("x")),
                                rhs: Box::new(VirExpr::IntLit("1".to_string())),
                            },
                        }],
                        tail: None,
                    },
                },
                VirFn {
                    is_pub: true,
                    name: "edge_suite".to_string(),
                    params: vec![VirParam {
                        name: "pair".to_string(),
                        ty: VirType::Tuple(vec![
                            VirType::Struct("Item".to_string()),
                            VirType::Enum("Wrap".to_string()),
                        ]),
                        mode: VirPassMode::ByRef,
                    }],
                    ret_ty: VirType::Tuple(vec![
                        VirType::u64(),
                        VirType::big_int(),
                        VirType::Option(Box::new(VirType::big_int())),
                        VirType::List(Box::new(VirType::u64())),
                    ]),
                    body: VirExpr::Block {
                        stmts: vec![
                            VirStmt::Let {
                                name: "m".to_string(),
                                mutable: false,
                                ty: ledger_ty(),
                                value: VirExpr::MapLit {
                                    key_ty: VirType::u64(),
                                    val_ty: VirType::big_int(),
                                    entries: vec![
                                        (VirExpr::U64Lit(2), VirExpr::IntLit("20".to_string())),
                                        (VirExpr::U64Lit(1), VirExpr::IntLit("10".to_string())),
                                    ],
                                },
                            },
                            VirStmt::Let {
                                name: "m2".to_string(),
                                mutable: false,
                                ty: ledger_ty(),
                                value: VirExpr::ContainerOp(VirContainerOp::MapRemove {
                                    map: Box::new(VirExpr::ContainerOp(
                                        VirContainerOp::MapInsert {
                                            map: Box::new(var("m")),
                                            key: Box::new(VirExpr::U64Lit(3)),
                                            val: Box::new(VirExpr::IntLit("30".to_string())),
                                        },
                                    )),
                                    key: Box::new(VirExpr::U64Lit(2)),
                                }),
                            },
                            VirStmt::Let {
                                name: "empty_xs".to_string(),
                                mutable: false,
                                ty: VirType::List(Box::new(VirType::big_int())),
                                value: VirExpr::ListLit {
                                    elem_ty: VirType::big_int(),
                                    items: vec![],
                                },
                            },
                            VirStmt::Let {
                                name: "pushed".to_string(),
                                mutable: false,
                                ty: VirType::List(Box::new(VirType::big_int())),
                                value: VirExpr::ContainerOp(VirContainerOp::ListPush {
                                    list: Box::new(var("empty_xs")),
                                    elem: Box::new(VirExpr::IntLit("7".to_string())),
                                }),
                            },
                            VirStmt::Let {
                                name: "unwrapped".to_string(),
                                mutable: false,
                                ty: VirType::big_int(),
                                value: VirExpr::Match {
                                    scrutinee: Box::new(VirExpr::TupleLit(vec![
                                        VirExpr::TupleProj {
                                            tuple: Box::new(var("pair")),
                                            index: 1,
                                        },
                                        VirExpr::FieldAccess {
                                            base: Box::new(VirExpr::TupleProj {
                                                tuple: Box::new(var("pair")),
                                                index: 0,
                                            }),
                                            field: "gen".to_string(),
                                        },
                                    ])),
                                    arms: vec![
                                        VirMatchArm {
                                            pattern: VirPattern::Tuple(vec![
                                                VirPattern::EnumVariant {
                                                    enum_name: "Wrap".to_string(),
                                                    variant_name: "Val".to_string(),
                                                    payload: Some(Box::new(VirPattern::IntLit(
                                                        "5".to_string(),
                                                    ))),
                                                },
                                                VirPattern::Bind("g".to_string()),
                                            ]),
                                            guard: Some(VirExpr::Binary {
                                                op: VirBinOp::Gt,
                                                operand_ty: VirType::big_int(),
                                                lhs: Box::new(var("g")),
                                                rhs: Box::new(VirExpr::IntLit("0".to_string())),
                                            }),
                                            body: VirExpr::Binary {
                                                op: VirBinOp::Add,
                                                operand_ty: VirType::big_int(),
                                                lhs: Box::new(var("g")),
                                                rhs: Box::new(VirExpr::IntLit("50".to_string())),
                                            },
                                        },
                                        VirMatchArm {
                                            pattern: VirPattern::Wildcard,
                                            guard: None,
                                            body: VirExpr::IntLit("0".to_string()),
                                        },
                                    ],
                                },
                            },
                        ],
                        tail: Some(Box::new(VirExpr::TupleLit(vec![
                            VirExpr::FieldAccess {
                                base: Box::new(VirExpr::TupleProj {
                                    tuple: Box::new(var("pair")),
                                    index: 0,
                                }),
                                field: "type".to_string(),
                            },
                            VirExpr::Binary {
                                op: VirBinOp::Add,
                                operand_ty: VirType::big_int(),
                                lhs: Box::new(var("unwrapped")),
                                rhs: Box::new(VirExpr::ContainerOp(VirContainerOp::ListSumInt(
                                    Box::new(VirExpr::ContainerOp(VirContainerOp::MapValues(
                                        Box::new(var("m2")),
                                    ))),
                                ))),
                            },
                            VirExpr::If {
                                cond: Box::new(VirExpr::Binary {
                                    op: VirBinOp::And,
                                    operand_ty: VirType::Bool,
                                    lhs: Box::new(VirExpr::ContainerOp(
                                        VirContainerOp::ListIsEmpty(Box::new(var("empty_xs"))),
                                    )),
                                    rhs: Box::new(VirExpr::Binary {
                                        op: VirBinOp::And,
                                        operand_ty: VirType::Bool,
                                        lhs: Box::new(VirExpr::Unary {
                                            op: VirUnaryOp::Not,
                                            operand_ty: VirType::Bool,
                                            expr: Box::new(VirExpr::ContainerOp(
                                                VirContainerOp::MapIsEmpty(Box::new(var("m2"))),
                                            )),
                                        }),
                                        rhs: Box::new(VirExpr::ContainerOp(
                                            VirContainerOp::ListContains {
                                                list: Box::new(var("pushed")),
                                                elem: Box::new(VirExpr::IntLit("7".to_string())),
                                            },
                                        )),
                                    }),
                                }),
                                then_branch: Box::new(VirExpr::ContainerOp(
                                    VirContainerOp::ListGet {
                                        list: Box::new(var("pushed")),
                                        index: Box::new(VirExpr::IntLit("0".to_string())),
                                    },
                                )),
                                else_branch: Some(Box::new(VirExpr::OptionNone {
                                    elem_ty: VirType::big_int(),
                                })),
                            },
                            VirExpr::ContainerOp(VirContainerOp::MapKeys(Box::new(var("m2")))),
                        ]))),
                    },
                },
            ],
        );

        let rust_src = emit_rust(&module);
        let harness = r#"
#![forbid(unsafe_code)]

use vouch_gen::*;
use vouch_rt::*;

fn main() {
    let mut x = int(41);
    bump_inout_int(&mut x);
    assert_eq!(x, int(42));

    let pair = (Item { r#type: 9, r#gen: int(3) }, Wrap::Val(int(5)));
    let (ty, total, opt, keys) = edge_suite(&pair);
    assert_eq!(ty, 9);
    // unwrapped = 3 + 50 = 53; m2 values = [10, 30] -> sum 40; total = 93
    assert_eq!(total, int(93));
    assert_eq!(opt, Some(int(7)));
    assert_eq!(keys, vec![1u64, 3u64]);
}
"#;

        let run = compile_and_run_rust_harness(&rust_src, harness)
            .unwrap_or_else(|e| panic!("failed:\n{e}\n--- Source ---\n{rust_src}"));
        assert_eq!(run.exit_code, 0, "stderr:\n{}", run.stderr);
    }
}
