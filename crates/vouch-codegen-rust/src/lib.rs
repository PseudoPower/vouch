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
use std::sync::Mutex;
use std::sync::atomic::{AtomicU64, Ordering};

use vouch_vir::{
    VirBackendTarget, VirBinOp, VirCallArg, VirContainerOp, VirEnumDecl, VirExpr, VirFn,
    VirIntRepr, VirIsolationMode, VirModule, VirPassMode, VirPattern, VirStmt, VirStructDecl,
    VirType, VirUnaryOp, VirViaSpec, VirWasmExportEntry, VirWasmScalarKind, VirWitnessWrapper,
    check_backend_boundary,
};

/// Emit standalone, `#![forbid(unsafe_code)]` Rust source code for `module`.
pub fn emit_rust(module: &VirModule) -> String {
    let mut emitter = RustEmitter::new(module);
    emitter.emit_module();
    emitter.out
}

/// Emit an embeddable `#![forbid(unsafe_code)]` Rust module for `module`
/// without crate-root-only `#![no_std]` or `extern crate alloc;` attributes,
/// allowing direct inclusion as a submodule in `#![no_std]` crates.
pub fn emit_rust_module(module: &VirModule) -> String {
    let mut emitter = RustEmitter::new(module);
    emitter.emit_submodule();
    emitter.out
}

/// Emit standalone `#![no_std]` Rust source targeting `wasm32-unknown-unknown`
/// `--crate-type cdylib`.
///
/// The entire generated VIR program lives inside `#[forbid(unsafe_code)] pub mod vouch_core`.
/// Only thin `#[allow(unsafe_code)] #[unsafe(export_name = "...")]` FFI shims for scalar
/// boundary-approved items (and the `#[cfg(all(target_arch = "wasm32", not(test)))]`
/// panic/allocator runtime glue) sit outside `vouch_core`. Every `Checked<T, P>` scalar
/// parameter is validated via `Checked::check(raw)` and traps (`panic!`) on failure.
pub fn emit_wasm_rust(module: &VirModule) -> String {
    let boundary = check_backend_boundary(module, VirBackendTarget::Wasm);

    let mut core_emitter = RustEmitter::new(module);
    core_emitter.emit_core_items();

    let mut out = String::new();
    out.push_str("#![no_std]\n");
    out.push_str("#![deny(unsafe_code)]\n");
    out.push_str(
        "#![allow(unused_imports, unused_variables, unused_mut, unused_parens, dead_code, unreachable_code, non_snake_case)]\n\n",
    );
    out.push_str("extern crate alloc;\n\n");
    out.push_str("#[forbid(unsafe_code)]\n");
    out.push_str("pub mod vouch_core {\n");
    for line in core_emitter.out.lines() {
        if line.is_empty() {
            out.push('\n');
        } else {
            out.push_str("    ");
            out.push_str(line);
            out.push('\n');
        }
    }
    out.push_str("}\n");

    let mut used_shim_names = BTreeSet::new();
    for entry in &boundary.wasm_exports {
        out.push('\n');
        emit_wasm_export_shim(&mut out, entry, &mut used_shim_names);
    }

    out.push_str(
        "\n#[cfg(all(target_arch = \"wasm32\", not(test)))]\n\
         mod __vouch_wasm_rt {\n\
         \x20   use core::alloc::{GlobalAlloc, Layout};\n\
         \x20   use core::cell::UnsafeCell;\n\
         \x20   use core::panic::PanicInfo;\n\
         \x20   use core::ptr;\n\
         \x20   use core::sync::atomic::{AtomicBool, Ordering};\n\
         \n\
         \x20   #[panic_handler]\n\
         \x20   fn panic(_info: &PanicInfo) -> ! {\n\
         \x20       core::arch::wasm32::unreachable()\n\
         \x20   }\n\
         \n\
         \x20   struct BumpState {\n\
         \x20       cur: usize,\n\
         \x20       end: usize,\n\
         \x20   }\n\
         \n\
         \x20   struct SyncState(UnsafeCell<BumpState>);\n\
         \n\
         \x20   #[allow(unsafe_code)]\n\
         \x20   unsafe impl Sync for SyncState {}\n\
         \n\
         \x20   static LOCK: AtomicBool = AtomicBool::new(false);\n\
         \x20   static STATE: SyncState = SyncState(UnsafeCell::new(BumpState { cur: 0, end: 0 }));\n\
         \n\
         \x20   struct WasmPageAlloc;\n\
         \n\
         \x20   #[global_allocator]\n\
         \x20   static ALLOC: WasmPageAlloc = WasmPageAlloc;\n\
         \n\
         \x20   #[allow(unsafe_code)]\n\
         \x20   unsafe impl GlobalAlloc for WasmPageAlloc {\n\
         \x20       unsafe fn alloc(&self, layout: Layout) -> *mut u8 {\n\
         \x20           let align = layout.align().max(1);\n\
         \x20           let size = layout.size();\n\
         \x20           if size == 0 {\n\
         \x20               return ptr::without_provenance_mut(align);\n\
         \x20           }\n\
         \x20           while LOCK.swap(true, Ordering::Acquire) {}\n\
         \x20           let st = unsafe { &mut *STATE.0.get() };\n\
         \x20           let mut aligned = (st.cur + (align - 1)) & !(align - 1);\n\
         \x20           let Some(mut next) = aligned.checked_add(size) else {\n\
         \x20               LOCK.store(false, Ordering::Release);\n\
         \x20               return ptr::null_mut();\n\
         \x20           };\n\
         \x20           if st.end == 0 || next > st.end {\n\
         \x20               let needed = if st.end == 0 {\n\
         \x20                   size.saturating_add(align)\n\
         \x20               } else {\n\
         \x20                   next - st.end\n\
         \x20               };\n\
         \x20               let pages = needed.div_ceil(65536).max(1);\n\
         \x20               let prev = core::arch::wasm32::memory_grow::<0>(pages);\n\
         \x20               if prev == usize::MAX {\n\
         \x20                   LOCK.store(false, Ordering::Release);\n\
         \x20                   return ptr::null_mut();\n\
         \x20               }\n\
         \x20               let prev_end = prev.saturating_mul(65536);\n\
         \x20               let new_end = prev.saturating_add(pages).saturating_mul(65536);\n\
         \x20               if st.end == 0 || prev_end != st.end {\n\
         \x20                   aligned = (prev_end + (align - 1)) & !(align - 1);\n\
         \x20                   let Some(fresh_next) = aligned.checked_add(size) else {\n\
         \x20                       LOCK.store(false, Ordering::Release);\n\
         \x20                       return ptr::null_mut();\n\
         \x20                   };\n\
         \x20                   next = fresh_next;\n\
         \x20               }\n\
         \x20               if next > new_end {\n\
         \x20                   LOCK.store(false, Ordering::Release);\n\
         \x20                   return ptr::null_mut();\n\
         \x20               }\n\
         \x20               st.end = new_end;\n\
         \x20           }\n\
         \x20           st.cur = next;\n\
         \x20           LOCK.store(false, Ordering::Release);\n\
         \x20           ptr::with_exposed_provenance_mut(aligned)\n\
         \x20       }\n\
         \n\
         \x20       unsafe fn dealloc(&self, _ptr: *mut u8, _layout: Layout) {}\n\
         \x20   }\n\
         }\n",
    );

    out
}

fn wasm_scalar_rust_ty(kind: VirWasmScalarKind) -> &'static str {
    match kind {
        VirWasmScalarKind::Unit => "()",
        VirWasmScalarKind::BoolAsI32 => "bool",
        VirWasmScalarKind::U64 => "u64",
        VirWasmScalarKind::I64 => "i64",
    }
}

fn sanitize_wasm_shim_ident(export_name: &str, used: &mut BTreeSet<String>) -> String {
    let mut base = String::from("__vouch_wasm_export_");
    for ch in export_name.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            base.push(ch);
        } else {
            let _ = write!(base, "_x{:02x}_", ch as u32);
        }
    }
    let mut cand = base.clone();
    let mut suffix = 2usize;
    while !used.insert(cand.clone()) {
        cand = format!("{base}_{suffix}");
        suffix += 1;
    }
    cand
}

fn emit_wasm_export_shim(
    out: &mut String,
    entry: &VirWasmExportEntry,
    used_shim_names: &mut BTreeSet<String>,
) {
    let shim_fn = sanitize_wasm_shim_ident(&entry.wasm_export_name, used_shim_names);
    let mut abi_params = Vec::new();
    for (idx, p) in entry.params.iter().enumerate() {
        match p.abi {
            VirWasmScalarKind::Unit => {}
            VirWasmScalarKind::BoolAsI32 => abi_params.push(format!("__vouch_arg_{idx}: i32")),
            VirWasmScalarKind::U64 => abi_params.push(format!("__vouch_arg_{idx}: u64")),
            VirWasmScalarKind::I64 => abi_params.push(format!("__vouch_arg_{idx}: i64")),
        }
    }

    let ret_sig = match entry.ret {
        VirWasmScalarKind::Unit => String::new(),
        VirWasmScalarKind::BoolAsI32 => " -> i32".to_string(),
        VirWasmScalarKind::U64 => " -> u64".to_string(),
        VirWasmScalarKind::I64 => " -> i64".to_string(),
    };

    let _ = writeln!(out, "#[allow(unsafe_code)]");
    let _ = writeln!(out, "#[unsafe(export_name = {:?})]", entry.wasm_export_name);
    let _ = writeln!(
        out,
        "pub extern \"C\" fn {shim_fn}({}){ret_sig} {{",
        abi_params.join(", ")
    );

    let mut call_args = Vec::with_capacity(entry.params.len());
    for (idx, p) in entry.params.iter().enumerate() {
        let raw_expr = match p.abi {
            VirWasmScalarKind::Unit => "()".to_string(),
            VirWasmScalarKind::BoolAsI32 => format!("__vouch_arg_{idx} != 0"),
            VirWasmScalarKind::U64 | VirWasmScalarKind::I64 => format!("__vouch_arg_{idx}"),
        };
        if let Some(pred_fn) = &p.checked_pred {
            let inner_ty = wasm_scalar_rust_ty(p.abi);
            let marker = pred_marker_ident(pred_fn);
            let checked_var = format!("__vouch_checked_{idx}");
            let fail_msg = format!(
                "vouch wasm abi: checked precondition '{}' failed for parameter '{}'",
                pred_fn, p.name
            );
            let _ = writeln!(
                out,
                "    let {checked_var} = vouch_core::__vouch_checked::Checked::<{inner_ty}, vouch_core::{marker}>::check({raw_expr})\n\
                 \x20       .unwrap_or_else(|| panic!({fail_msg:?}));"
            );
            call_args.push(checked_var);
        } else {
            call_args.push(raw_expr);
        }
    }

    let core_callee = rust_ident(&entry.vir_name);
    let _ = writeln!(
        out,
        "    let __vouch_ret = vouch_core::{core_callee}({});",
        call_args.join(", ")
    );
    let ret_val_expr = if entry.ret_checked_pred.is_some() {
        "__vouch_ret.into_value()"
    } else {
        "__vouch_ret"
    };
    match entry.ret {
        VirWasmScalarKind::Unit => {
            let _ = writeln!(out, "    let _ = {ret_val_expr};");
        }
        VirWasmScalarKind::BoolAsI32 => {
            let _ = writeln!(out, "    i32::from({ret_val_expr})");
        }
        VirWasmScalarKind::U64 | VirWasmScalarKind::I64 => {
            let _ = writeln!(out, "    {ret_val_expr}");
        }
    }
    out.push_str("}\n");
}

/// Summary parsed directly from a compiled WebAssembly binary module.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WasmBinaryInspection {
    pub magic_ok: bool,
    pub version: u32,
    pub imports: Vec<(String, String)>,
    pub exports: Vec<String>,
    pub byte_len: usize,
}

/// Strictly parse a WebAssembly binary module header, Import section (ID 2), and
/// Export section (ID 7) using checked ULEB128 and UTF-8 validation.
pub fn inspect_wasm_binary(bytes: &[u8]) -> Result<WasmBinaryInspection, String> {
    if bytes.len() < 8 {
        return Err(format!(
            "truncated WASM binary header: expected at least 8 bytes, got {}",
            bytes.len()
        ));
    }
    if &bytes[0..4] != b"\0asm" {
        return Err(format!(
            "invalid WASM magic bytes: expected \\0asm, got {:02x?}",
            &bytes[0..4]
        ));
    }
    let version = u32::from_le_bytes([bytes[4], bytes[5], bytes[6], bytes[7]]);
    if version != 1 {
        return Err(format!(
            "unsupported WASM binary version {version} (expected 1)"
        ));
    }

    let mut imports = Vec::new();
    let mut exports = Vec::new();
    let mut pos = 8usize;

    while pos < bytes.len() {
        let section_id = bytes[pos];
        pos += 1;
        let section_len = read_uleb128_u32(bytes, &mut pos)? as usize;
        let section_end = pos
            .checked_add(section_len)
            .ok_or_else(|| "WASM section length overflow".to_string())?;
        if section_end > bytes.len() {
            return Err(format!(
                "truncated WASM section {section_id}: declared end {section_end} > binary length {}",
                bytes.len()
            ));
        }

        let sec_slice = &bytes[..section_end];
        let mut cur = pos;

        if section_id == 2 {
            let count = read_uleb128_u32(sec_slice, &mut cur)?;
            for _ in 0..count {
                let module_name = read_wasm_name(sec_slice, &mut cur)?;
                let field_name = read_wasm_name(sec_slice, &mut cur)?;
                let kind = read_wasm_byte(sec_slice, &mut cur)?;
                match kind {
                    0x00 => {
                        let _typeidx = read_uleb128_u32(sec_slice, &mut cur)?;
                    }
                    0x01 => {
                        let _elemtype = read_wasm_byte(sec_slice, &mut cur)?;
                        skip_wasm_limits(sec_slice, &mut cur)?;
                    }
                    0x02 => {
                        skip_wasm_limits(sec_slice, &mut cur)?;
                    }
                    0x03 => {
                        let _valtype = read_wasm_byte(sec_slice, &mut cur)?;
                        let _mutability = read_wasm_byte(sec_slice, &mut cur)?;
                    }
                    0x04 => {
                        let _attr = read_wasm_byte(sec_slice, &mut cur)?;
                        let _typeidx = read_uleb128_u32(sec_slice, &mut cur)?;
                    }
                    other => {
                        return Err(format!("invalid WASM import descriptor kind 0x{other:02x}"));
                    }
                }
                imports.push((module_name, field_name));
            }
            if cur != section_end {
                return Err(format!(
                    "WASM import section size mismatch: parsed to {cur}, expected {section_end}"
                ));
            }
        } else if section_id == 7 {
            let count = read_uleb128_u32(sec_slice, &mut cur)?;
            for _ in 0..count {
                let export_name = read_wasm_name(sec_slice, &mut cur)?;
                let kind = read_wasm_byte(sec_slice, &mut cur)?;
                if kind > 0x04 {
                    return Err(format!("invalid WASM export descriptor kind 0x{kind:02x}"));
                }
                let _idx = read_uleb128_u32(sec_slice, &mut cur)?;
                exports.push(export_name);
            }
            if cur != section_end {
                return Err(format!(
                    "WASM export section size mismatch: parsed to {cur}, expected {section_end}"
                ));
            }
        }

        pos = section_end;
    }

    Ok(WasmBinaryInspection {
        magic_ok: true,
        version,
        imports,
        exports,
        byte_len: bytes.len(),
    })
}

fn read_wasm_byte(bytes: &[u8], pos: &mut usize) -> Result<u8, String> {
    let b = bytes
        .get(*pos)
        .copied()
        .ok_or_else(|| "unexpected EOF reading WASM byte".to_string())?;
    *pos += 1;
    Ok(b)
}

fn read_uleb128_u32(bytes: &[u8], pos: &mut usize) -> Result<u32, String> {
    let mut val = 0u32;
    let mut shift = 0u32;
    for step in 0..5 {
        let byte = read_wasm_byte(bytes, pos)?;
        if step == 4 && ((byte & 0x80) != 0 || (byte & 0xf0) != 0) {
            return Err("WASM ULEB128 u32 overflow".to_string());
        }
        val |= u32::from(byte & 0x7f) << shift;
        if (byte & 0x80) == 0 {
            return Ok(val);
        }
        shift += 7;
    }
    Err("WASM ULEB128 u32 exceeded 5 bytes".to_string())
}

fn read_uleb128_u64(bytes: &[u8], pos: &mut usize) -> Result<u64, String> {
    let mut val = 0u64;
    let mut shift = 0u32;
    for step in 0..10 {
        let byte = read_wasm_byte(bytes, pos)?;
        if step == 9 && ((byte & 0x80) != 0 || (byte & 0xfe) != 0) {
            return Err("WASM ULEB128 u64 overflow".to_string());
        }
        val |= u64::from(byte & 0x7f) << shift;
        if (byte & 0x80) == 0 {
            return Ok(val);
        }
        shift += 7;
    }
    Err("WASM ULEB128 u64 exceeded 10 bytes".to_string())
}

fn read_wasm_name(bytes: &[u8], pos: &mut usize) -> Result<String, String> {
    let len = read_uleb128_u32(bytes, pos)? as usize;
    let end = pos
        .checked_add(len)
        .ok_or_else(|| "WASM name length overflow".to_string())?;
    if end > bytes.len() {
        return Err(format!(
            "truncated WASM UTF-8 name: need {end} bytes, have {}",
            bytes.len()
        ));
    }
    let s = core::str::from_utf8(&bytes[*pos..end])
        .map_err(|e| format!("invalid UTF-8 in WASM name: {e}"))?;
    *pos = end;
    Ok(s.to_string())
}

fn skip_wasm_limits(bytes: &[u8], pos: &mut usize) -> Result<(), String> {
    let flags = read_wasm_byte(bytes, pos)?;
    let _min = read_uleb128_u64(bytes, pos)?;
    if (flags & 0x01) != 0 {
        let _max = read_uleb128_u64(bytes, pos)?;
    }
    Ok(())
}

/// Return `true` if `rustc` has the `wasm32-unknown-unknown` standard library target installed.
pub fn wasm32_target_installed() -> bool {
    let Ok(out) = Command::new("rustc")
        .arg("--target")
        .arg("wasm32-unknown-unknown")
        .arg("--print")
        .arg("target-libdir")
        .output()
    else {
        return false;
    };
    if !out.status.success() {
        return false;
    }
    let dir_str = String::from_utf8_lossy(&out.stdout);
    let libdir = Path::new(dir_str.trim());
    let Ok(entries) = std::fs::read_dir(libdir) else {
        return false;
    };
    entries.flatten().any(|e| {
        e.file_name()
            .to_str()
            .is_some_and(|n| n.starts_with("libcore-") && n.ends_with(".rlib"))
    })
}

/// Compile `wasm_rust_source` to a real `wasm32-unknown-unknown` `--crate-type cdylib`
/// `.wasm` binary at `out_wasm`, building `vouch-rt` for `wasm32-unknown-unknown` if needed,
/// and return the parsed [`WasmBinaryInspection`].
pub fn compile_wasm_cdylib(
    wasm_rust_source: &str,
    out_wasm: &Path,
    target_dir_hint: Option<&Path>,
) -> Result<WasmBinaryInspection, RustCompileError> {
    if !wasm32_target_installed() {
        return Err(RustCompileError::CompileFailed {
            stage: "wasm32 target check".to_string(),
            stderr: "rustc target 'wasm32-unknown-unknown' is not installed".to_string(),
            exit_code: None,
        });
    }

    let link_info = ensure_wasm_vouch_rt_link_info(target_dir_hint)?;

    if let Some(parent) = out_wasm.parent()
        && !parent.as_os_str().is_empty()
    {
        std::fs::create_dir_all(parent)
            .map_err(|e| RustCompileError::Io(format!("creating {}: {e}", parent.display())))?;
    }

    let temp_dir = TempDirGuard::new("vouch_codegen_wasm")?;
    let src_path = temp_dir.path().join("vouch_gen_wasm.rs");
    std::fs::write(&src_path, wasm_rust_source)
        .map_err(|e| RustCompileError::Io(format!("writing {}: {e}", src_path.display())))?;

    let mut cmd = Command::new("rustc");
    cmd.arg("--target")
        .arg("wasm32-unknown-unknown")
        .arg("--crate-type")
        .arg("cdylib")
        .arg("--crate-name")
        .arg("vouch_gen_wasm")
        .arg("--edition")
        .arg("2024")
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
        .arg(out_wasm)
        .output()
        .map_err(|e| RustCompileError::Io(format!("spawning rustc for wasm32: {e}")))?;

    if !output.status.success() {
        return Err(RustCompileError::CompileFailed {
            stage: "wasm32 cdylib compilation".to_string(),
            stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
            exit_code: output.status.code(),
        });
    }

    let wasm_bytes = std::fs::read(out_wasm)
        .map_err(|e| RustCompileError::Io(format!("reading {}: {e}", out_wasm.display())))?;
    inspect_wasm_binary(&wasm_bytes).map_err(|err| RustCompileError::CompileFailed {
        stage: "wasm binary inspection".to_string(),
        stderr: err,
        exit_code: None,
    })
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

static WASM_RT_BUILD_LOCK: Mutex<()> = Mutex::new(());

fn find_workspace_root() -> Option<PathBuf> {
    for root in [
        option_env!("CARGO_MANIFEST_DIR").map(PathBuf::from),
        std::env::current_dir().ok(),
        std::env::current_exe().ok(),
    ]
    .into_iter()
    .flatten()
    {
        for anc in root.ancestors() {
            if anc.join("Cargo.toml").is_file()
                && anc
                    .join("crates")
                    .join("vouch-rt")
                    .join("Cargo.toml")
                    .is_file()
            {
                return Some(anc.to_path_buf());
            }
        }
    }
    None
}

fn find_wasm_vouch_rt_link_info(
    target_dir_hint: Option<&Path>,
) -> Result<VouchRtLinkInfo, RustCompileError> {
    let mut profile_dirs: Vec<PathBuf> = Vec::new();
    let mut flat_deps_dirs: Vec<PathBuf> = Vec::new();

    let mut push_target_base = |base: &Path| {
        for sub in [
            base.join("wasm32-unknown-unknown").join("debug"),
            base.join("wasm32-unknown-unknown").join("release"),
            base.join("debug"),
            base.join("release"),
            base.to_path_buf(),
        ] {
            if sub.is_dir() {
                let deps = sub.join("deps");
                if !flat_deps_dirs.contains(&deps) {
                    flat_deps_dirs.push(deps);
                }
                if !profile_dirs.contains(&sub) {
                    profile_dirs.push(sub);
                }
            }
        }
    };

    if let Some(hint) = target_dir_hint {
        push_target_base(hint);
    } else {
        if let Ok(td) = std::env::var("CARGO_TARGET_DIR") {
            push_target_base(Path::new(&td));
        }
        if let Some(ws) = find_workspace_root() {
            push_target_base(&ws.join("target"));
        }
        for root in [
            option_env!("CARGO_MANIFEST_DIR").map(PathBuf::from),
            std::env::current_dir().ok(),
            std::env::current_exe().ok(),
        ]
        .into_iter()
        .flatten()
        {
            for anc in root.ancestors() {
                let td = anc.join("target");
                if td.is_dir() {
                    push_target_base(&td);
                }
            }
        }
    }

    for dir in &flat_deps_dirs {
        if let Some(rlib) = find_newest_vouch_rt_in_dir(dir) {
            return Ok(VouchRtLinkInfo {
                rlib_path: rlib,
                dep_dirs: vec![dir.clone()],
            });
        }
    }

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

fn ensure_wasm_vouch_rt_link_info(
    target_dir_hint: Option<&Path>,
) -> Result<VouchRtLinkInfo, RustCompileError> {
    if let Ok(info) = find_wasm_vouch_rt_link_info(target_dir_hint) {
        return Ok(info);
    }

    let _guard = WASM_RT_BUILD_LOCK
        .lock()
        .unwrap_or_else(|poisoned| poisoned.into_inner());
    if let Ok(info) = find_wasm_vouch_rt_link_info(target_dir_hint) {
        return Ok(info);
    }

    let ws_root = find_workspace_root().ok_or_else(|| RustCompileError::CompileFailed {
        stage: "wasm32 vouch-rt build".to_string(),
        stderr: "could not locate vouch workspace Cargo.toml to build vouch-rt for wasm32-unknown-unknown".to_string(),
        exit_code: None,
    })?;

    let cargo_bin = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
    let mut cmd = Command::new(cargo_bin);
    cmd.arg("build")
        .arg("--locked")
        .arg("--target")
        .arg("wasm32-unknown-unknown")
        .arg("-p")
        .arg("vouch-rt")
        .arg("--manifest-path")
        .arg(ws_root.join("Cargo.toml"));
    if let Some(hint) = target_dir_hint {
        cmd.arg("--target-dir").arg(hint);
    }

    let build_out = cmd.output().map_err(|e| {
        RustCompileError::Io(format!("spawning cargo build for wasm32 vouch-rt: {e}"))
    })?;

    if !build_out.status.success() {
        return Err(RustCompileError::CompileFailed {
            stage: "wasm32 vouch-rt build".to_string(),
            stderr: String::from_utf8_lossy(&build_out.stderr).into_owned(),
            exit_code: build_out.status.code(),
        });
    }

    find_wasm_vouch_rt_link_info(target_dir_hint)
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
    DeltaMapOwned,
    DeltaMapMutRef,
    CowStageOwned,
    CowStageMutRef,
}

impl VarBindingKind {
    fn is_staged(self) -> bool {
        matches!(
            self,
            Self::DeltaMapOwned | Self::DeltaMapMutRef | Self::CowStageOwned | Self::CowStageMutRef
        )
    }
}

#[derive(Debug, Clone)]
struct VarInfo {
    kind: VarBindingKind,
    ty: Option<VirType>,
    rust_name: String,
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
        self.bind_var_aliased(name, rust_local_ident(name), kind, ty);
    }

    fn bind_var_aliased(
        &mut self,
        name: &str,
        rust_name: String,
        kind: VarBindingKind,
        ty: Option<VirType>,
    ) {
        if let Some(scope) = self.scopes.last_mut() {
            scope.insert(
                name.to_string(),
                VarInfo {
                    kind,
                    ty,
                    rust_name,
                },
            );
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

    fn var_rust_name(&self, name: &str) -> String {
        self.lookup_var(name)
            .map(|v| v.rust_name.clone())
            .unwrap_or_else(|| rust_local_ident(name))
    }

    fn delta_map_ref_expr(&self, expr: &VirExpr) -> Option<String> {
        if let VirExpr::Var(name) = expr
            && let Some(info) = self.lookup_var(name)
        {
            match info.kind {
                VarBindingKind::DeltaMapOwned => return Some(format!("&{}", info.rust_name)),
                VarBindingKind::DeltaMapMutRef => return Some(format!("&*{}", info.rust_name)),
                _ => {}
            }
        }
        None
    }

    fn staged_equals_base_var(&self, lhs: &VirExpr, rhs: &VirExpr) -> Option<String> {
        let matched_name = match (lhs, rhs) {
            (VirExpr::Var(a), VirExpr::OldBase(b)) | (VirExpr::OldBase(b), VirExpr::Var(a))
                if a == b =>
            {
                a
            }
            _ => return None,
        };
        self.lookup_var(matched_name)
            .filter(|v| v.kind.is_staged())
            .map(|v| v.rust_name.clone())
    }

    fn emit_module(&mut self) {
        self.out.push_str("#![forbid(unsafe_code)]\n");
        self.out.push_str("#![no_std]\n");
        self.out.push_str(
            "#![allow(unused_imports, unused_variables, unused_mut, unused_parens, dead_code, unreachable_code, non_snake_case)]\n\n",
        );
        self.out.push_str("extern crate alloc;\n\n");
        self.emit_core_items();
    }

    fn emit_submodule(&mut self) {
        self.out.push_str("#![forbid(unsafe_code)]\n");
        self.out.push_str(
            "#![allow(unused_imports, unused_variables, unused_mut, unused_parens, dead_code, unreachable_code, non_snake_case, clippy::all)]\n\n",
        );
        self.emit_core_items();
    }

    fn emit_core_items(&mut self) {
        self.out.push_str("use alloc::vec;\n");
        self.out.push_str("use alloc::vec::Vec;\n");
        self.out.push_str("use vouch_rt::*;\n");

        let checked_preds = collect_checked_preds_in_module(self.module);
        if !checked_preds.is_empty() {
            self.out.push('\n');
            self.emit_checked_support_module();
        }

        for s in &self.module.structs {
            self.out.push('\n');
            self.emit_struct(s);
        }

        for e in &self.module.enums {
            self.out.push('\n');
            self.emit_enum(e);
        }

        for (pred_fn, fallback_inner_ty, has_check_call) in &checked_preds {
            self.out.push('\n');
            self.emit_checked_predicate_marker_and_impl(
                pred_fn,
                fallback_inner_ty,
                *has_check_call,
            );
        }

        for f in &self.module.functions {
            self.out.push('\n');
            self.emit_fn(f);
        }

        for w in &self.module.wrappers {
            self.out.push('\n');
            self.emit_witness_wrapper(w);
        }
    }

    fn emit_checked_support_module(&mut self) {
        self.out.push_str(
            "pub mod __vouch_checked {\n\
             \x20   use core::cmp::Ordering;\n\
             \x20   use core::fmt;\n\
             \x20   use core::hash::{Hash, Hasher};\n\
             \x20   use core::marker::PhantomData;\n\
             \n\
             \x20   pub struct Checked<T, P> {\n\
             \x20       value: T,\n\
             \x20       _pred: PhantomData<fn() -> P>,\n\
             \x20   }\n\
             \n\
             \x20   impl<T: Clone, P> Clone for Checked<T, P> {\n\
             \x20       #[inline]\n\
             \x20       fn clone(&self) -> Self {\n\
             \x20           Self {\n\
             \x20               value: self.value.clone(),\n\
             \x20               _pred: PhantomData,\n\
             \x20           }\n\
             \x20       }\n\
             \x20   }\n\
             \n\
             \x20   impl<T: Copy, P> Copy for Checked<T, P> {}\n\
             \n\
             \x20   impl<T: PartialEq, P> PartialEq for Checked<T, P> {\n\
             \x20       #[inline]\n\
             \x20       fn eq(&self, other: &Self) -> bool {\n\
             \x20           self.value == other.value\n\
             \x20       }\n\
             \x20   }\n\
             \n\
             \x20   impl<T: Eq, P> Eq for Checked<T, P> {}\n\
             \n\
             \x20   impl<T: PartialOrd, P> PartialOrd for Checked<T, P> {\n\
             \x20       #[inline]\n\
             \x20       fn partial_cmp(&self, other: &Self) -> Option<Ordering> {\n\
             \x20           self.value.partial_cmp(&other.value)\n\
             \x20       }\n\
             \x20   }\n\
             \n\
             \x20   impl<T: Ord, P> Ord for Checked<T, P> {\n\
             \x20       #[inline]\n\
             \x20       fn cmp(&self, other: &Self) -> Ordering {\n\
             \x20           self.value.cmp(&other.value)\n\
             \x20       }\n\
             \x20   }\n\
             \n\
             \x20   impl<T: Hash, P> Hash for Checked<T, P> {\n\
             \x20       #[inline]\n\
             \x20       fn hash<H: Hasher>(&self, state: &mut H) {\n\
             \x20           self.value.hash(state);\n\
             \x20       }\n\
             \x20   }\n\
             \n\
             \x20   impl<T: fmt::Debug, P> fmt::Debug for Checked<T, P> {\n\
             \x20       fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {\n\
             \x20           f.debug_tuple(\"Checked\").field(&self.value).finish()\n\
             \x20       }\n\
             \x20   }\n\
             \n\
             \x20   impl<T, P> Checked<T, P> {\n\
             \x20       #[inline]\n\
             \x20       pub fn value(&self) -> &T {\n\
             \x20           &self.value\n\
             \x20       }\n\
             \n\
             \x20       #[inline]\n\
             \x20       pub fn into_value(self) -> T {\n\
             \x20           self.value\n\
             \x20       }\n\
             \n\
             \x20       #[inline]\n\
             \x20       pub(super) fn __from_proved(value: T) -> Self {\n\
             \x20           Self {\n\
             \x20               value,\n\
             \x20               _pred: PhantomData,\n\
             \x20           }\n\
             \x20       }\n\
             \x20   }\n\
             }\n",
        );
    }

    fn emit_checked_predicate_marker_and_impl(
        &mut self,
        pred_fn: &str,
        fallback_inner_ty: &VirType,
        has_check_call: bool,
    ) {
        let marker = pred_marker_ident(pred_fn);
        self.out.push_str("#[allow(non_camel_case_types)]\n");
        self.out
            .push_str("#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]\n");
        let _ = writeln!(self.out, "pub enum {marker} {{}}");

        let resolved_param = self
            .module
            .find_function(pred_fn)
            .filter(|f| f.params.len() == 1 && f.ret_ty == VirType::Bool)
            .map(|f| (&f.params[0].ty, f.params[0].mode))
            .or_else(|| {
                self.module
                    .find_wrapper(pred_fn)
                    .filter(|w| w.params.len() == 1 && w.ret_ty == VirType::Bool)
                    .map(|w| (&w.params[0].ty, w.params[0].mode))
            });

        let (inner_ty, pass_mode) = match resolved_param {
            Some((ty, mode)) => (ty, mode),
            None if has_check_call => (
                fallback_inner_ty,
                fallback_inner_ty.default_read_pass_mode(),
            ),
            None => return,
        };

        let t_rust = format_type(inner_ty);
        let callee = rust_ident(pred_fn);
        let arg_expr = match pass_mode {
            VirPassMode::ByVal if inner_ty.is_copy_scalar() => "value",
            VirPassMode::ByVal => "value.clone()",
            _ => "&value",
        };

        let _ = writeln!(
            self.out,
            "\nimpl __vouch_checked::Checked<{t_rust}, {marker}> {{\n\
             \x20   #[inline]\n\
             \x20   pub fn check(value: {t_rust}) -> Option<Self> {{\n\
             \x20       if {callee}({arg_expr}) {{\n\
             \x20           Some(Self::__from_proved(value))\n\
             \x20       }} else {{\n\
             \x20           None\n\
             \x20       }}\n\
             \x20   }}\n\
             }}"
        );
    }

    fn emit_struct(&mut self, s: &VirStructDecl) {
        if s.name.contains("__")
            || s.name
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_lowercase())
        {
            self.out.push_str("#[allow(non_camel_case_types)]\n");
        }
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
        if e.name.contains("__")
            || e.name
                .chars()
                .next()
                .is_some_and(|c| c.is_ascii_lowercase())
        {
            self.out.push_str("#[allow(non_camel_case_types)]\n");
        }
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
            let pname = rust_local_ident(&p.name);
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
                VirPassMode::DeltaMapMut => {
                    if let VirType::Map(k, v) = &p.ty {
                        let _ = write!(
                            self.out,
                            "{pname}: &mut vouch_rt::DeltaMap<'_, {}, {}>",
                            format_type(k),
                            format_type(v)
                        );
                    } else {
                        let _ = write!(self.out, "{pname}: &mut {pty}");
                    }
                }
                VirPassMode::CowStageMut => {
                    let _ = write!(self.out, "{pname}: &mut vouch_rt::CowStage<'_, {pty}>");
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
                VirPassMode::DeltaMapMut => VarBindingKind::DeltaMapMutRef,
                VirPassMode::CowStageMut => VarBindingKind::CowStageMutRef,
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
                    rust_local_ident(name),
                    format_type(ty)
                )
            }
            VirStmt::Assign { target, value } => {
                let target_kind = self.lookup_var(target).map(|v| v.kind);
                let val_code = self.emit_expr_owned(value, indent);
                let tname = self.var_rust_name(target);
                match target_kind {
                    Some(VarBindingKind::DeltaMapMutRef | VarBindingKind::DeltaMapOwned) => {
                        let tmp = self.fresh_name("map_val");
                        let ok = self.fresh_name("old_k");
                        let nk = self.fresh_name("new_k");
                        let nv = self.fresh_name("new_v");
                        format!(
                            "{pad}{{\n\
                             {pad}    let {tmp} = {val_code};\n\
                             {pad}    for {ok} in {tname}.keys() {{\n\
                             {pad}        if !{tmp}.contains_key(&{ok}) {{\n\
                             {pad}            {tname}.remove(&{ok});\n\
                             {pad}        }}\n\
                             {pad}    }}\n\
                             {pad}    for ({nk}, {nv}) in {tmp} {{\n\
                             {pad}        {tname}.set({nk}, {nv});\n\
                             {pad}    }}\n\
                             {pad}}}\n"
                        )
                    }
                    Some(VarBindingKind::CowStageMutRef | VarBindingKind::CowStageOwned) => {
                        if expr_mentions_var(value, target) {
                            let tmp = self.fresh_name("val");
                            format!(
                                "{pad}{{\n{pad}    let {tmp} = {val_code};\n{pad}    *{tname}.as_mut() = {tmp};\n{pad}}}\n"
                            )
                        } else {
                            format!("{pad}*{tname}.as_mut() = {val_code};\n")
                        }
                    }
                    Some(VarBindingKind::MutRef) => {
                        if expr_mentions_var(value, target) {
                            let tmp = self.fresh_name("val");
                            format!(
                                "{pad}{{\n{pad}    let {tmp} = {val_code};\n{pad}    *{tname} = {tmp};\n{pad}}}\n"
                            )
                        } else {
                            format!("{pad}*{tname} = {val_code};\n")
                        }
                    }
                    _ => format!("{pad}{tname} = {val_code};\n"),
                }
            }
            VirStmt::MapSet { target, key, val } => {
                let target_kind = self.lookup_var(target).map(|v| v.kind);
                let tname = self.var_rust_name(target);
                let key_code = self.emit_expr_owned(key, indent);
                let val_code = self.emit_expr_owned(val, indent);
                let set_call = |k: &str, v: &str| match target_kind {
                    Some(VarBindingKind::DeltaMapMutRef | VarBindingKind::DeltaMapOwned) => {
                        format!("{tname}.set({k}, {v});")
                    }
                    Some(VarBindingKind::CowStageMutRef | VarBindingKind::CowStageOwned) => {
                        format!("{tname}.as_mut().insert({k}, {v});")
                    }
                    _ => format!("{tname}.insert({k}, {v});"),
                };
                if expr_mentions_var(key, target) || expr_mentions_var(val, target) {
                    let tk = self.fresh_name("key");
                    let tv = self.fresh_name("val");
                    let call = set_call(&tk, &tv);
                    format!(
                        "{pad}{{\n{pad}    let {tk} = {key_code};\n{pad}    let {tv} = {val_code};\n{pad}    {call}\n{pad}}}\n"
                    )
                } else {
                    let call = set_call(&key_code, &val_code);
                    format!("{pad}{call}\n")
                }
            }
            VirStmt::MapRemove { target, key } => {
                let target_kind = self.lookup_var(target).map(|v| v.kind);
                let tname = self.var_rust_name(target);
                let rem_call = |kref: &str| match target_kind {
                    Some(VarBindingKind::CowStageMutRef | VarBindingKind::CowStageOwned) => {
                        format!("{tname}.as_mut().remove({kref});")
                    }
                    _ => format!("{tname}.remove({kref});"),
                };
                if expr_mentions_var(key, target) {
                    let key_code = self.emit_expr_owned(key, indent);
                    let tk = self.fresh_name("key");
                    let call = rem_call(&format!("&{tk}"));
                    format!("{pad}{{\n{pad}    let {tk} = {key_code};\n{pad}    {call}\n{pad}}}\n")
                } else {
                    let key_ref = self.emit_expr_ref(key, indent);
                    let call = rem_call(&key_ref);
                    format!("{pad}{call}\n")
                }
            }
            VirStmt::ListPush { target, elem } => {
                let target_kind = self.lookup_var(target).map(|v| v.kind);
                let tname = self.var_rust_name(target);
                let elem_code = self.emit_expr_owned(elem, indent);
                let push_call = |e: &str| match target_kind {
                    Some(VarBindingKind::CowStageMutRef | VarBindingKind::CowStageOwned) => {
                        format!("{tname}.as_mut().push({e});")
                    }
                    _ => format!("{tname}.push({e});"),
                };
                if expr_mentions_var(elem, target) {
                    let te = self.fresh_name("elem");
                    let call = push_call(&te);
                    format!("{pad}{{\n{pad}    let {te} = {elem_code};\n{pad}    {call}\n{pad}}}\n")
                } else {
                    let call = push_call(&elem_code);
                    format!("{pad}{call}\n")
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
            VirStmt::ForBytes {
                elem_pat,
                bytes,
                body,
            } => {
                let bytes_code = self.emit_expr_owned(bytes, indent);
                self.push_scope();
                let mut extra_guards = Vec::new();
                let pat_code = self.emit_pattern(elem_pat, Some(&VirType::u8()), &mut extra_guards);
                let mut buf = String::new();
                let _ = writeln!(
                    buf,
                    "{pad}for {pat_code} in ({bytes_code}).as_slice().iter().copied() {{"
                );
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
                // Snapshot into an owned collection in canonical ascending key order before
                // iterating so loop bodies may freely mutate the same map without borrow conflicts.
                let iter_code = if let Some(dm_ref) = self.delta_map_ref_expr(map) {
                    format!("vouch_rt::delta_map_entries({dm_ref})")
                } else {
                    self.emit_expr_owned(map, indent)
                };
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
            VirExpr::U32Lit(n) => format!("{n}u32"),
            VirExpr::U8Lit(n) => format!("{n}u8"),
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
            VirExpr::BytesLit(bs) => {
                if bs.is_empty() {
                    "vouch_rt::bytes_empty()".to_string()
                } else {
                    let elems: Vec<String> = bs.iter().map(|b| format!("{b}u8")).collect();
                    format!("vouch_rt::bytes_from_slice(&[{}])", elems.join(", "))
                }
            }
            VirExpr::IntCast {
                from_ty,
                to_ty,
                checked,
                expr: inner,
            } => {
                let arg = if matches!(from_ty, VirType::Int(VirIntRepr::BigInt)) {
                    self.emit_expr_ref(inner, indent)
                } else {
                    self.emit_expr_owned(inner, indent)
                };
                let helper = rust_int_cast_helper(from_ty, to_ty, *checked);
                format!("vouch_rt::{helper}({arg})")
            }
            VirExpr::Var(name) => match self.lookup_var(name) {
                Some(info) => {
                    let rname = &info.rust_name;
                    let is_copy = info.ty.as_ref().is_some_and(VirType::is_copy_scalar);
                    match (info.kind, is_copy) {
                        (VarBindingKind::Owned, true) => rname.clone(),
                        (VarBindingKind::Owned, false) => format!("{rname}.clone()"),
                        (VarBindingKind::SharedRef | VarBindingKind::MutRef, true) => {
                            format!("(*{rname})")
                        }
                        (VarBindingKind::SharedRef | VarBindingKind::MutRef, false) => {
                            format!("(*{rname}).clone()")
                        }
                        (VarBindingKind::DeltaMapOwned | VarBindingKind::DeltaMapMutRef, _) => {
                            format!("{rname}.to_btree_map()")
                        }
                        (VarBindingKind::CowStageOwned | VarBindingKind::CowStageMutRef, true) => {
                            format!("(*{rname}.as_ref())")
                        }
                        (VarBindingKind::CowStageOwned | VarBindingKind::CowStageMutRef, false) => {
                            format!("{rname}.to_owned_value()")
                        }
                    }
                }
                None => format!("{}.clone()", rust_local_ident(name)),
            },
            VirExpr::OldBase(name) => match self.lookup_var(name) {
                Some(info) if info.kind.is_staged() => {
                    let rname = &info.rust_name;
                    let is_copy = info.ty.as_ref().is_some_and(VirType::is_copy_scalar);
                    if is_copy {
                        format!("(*{rname}.base())")
                    } else {
                        format!("{rname}.base().clone()")
                    }
                }
                _ => self.emit_expr_owned(&VirExpr::Var(name.clone()), indent),
            },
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
            VirExpr::CheckedCheck {
                inner_ty,
                pred_fn,
                expr: inner,
            } => {
                let val = self.emit_expr_owned(inner, indent);
                format!(
                    "__vouch_checked::Checked::<{}, {}>::check({val})",
                    format_type(inner_ty),
                    pred_marker_ident(pred_fn)
                )
            }
            VirExpr::CheckedFromProved {
                inner_ty,
                pred_fn,
                expr: inner,
            } => {
                let val = self.emit_expr_owned(inner, indent);
                format!(
                    "__vouch_checked::Checked::<{}, {}>::__from_proved({val})",
                    format_type(inner_ty),
                    pred_marker_ident(pred_fn)
                )
            }
            VirExpr::CheckedValue {
                inner_ty,
                expr: inner,
                ..
            } => {
                if self.is_borrowable_place(inner) {
                    let recv = self.emit_place_expr(inner, indent);
                    if inner_ty.is_copy_scalar() {
                        format!("(*({recv}).value())")
                    } else {
                        format!("({recv}).value().clone()")
                    }
                } else {
                    let owned_checked = self.emit_expr_owned(inner, indent);
                    format!("({owned_checked}).into_value()")
                }
            }
        }
    }

    fn is_borrowable_place(&self, expr: &VirExpr) -> bool {
        match expr {
            VirExpr::Var(name) => self.lookup_var(name).is_some_and(|info| {
                matches!(
                    info.kind,
                    VarBindingKind::Owned
                        | VarBindingKind::SharedRef
                        | VarBindingKind::MutRef
                        | VarBindingKind::CowStageOwned
                        | VarBindingKind::CowStageMutRef
                )
            }),
            VirExpr::OldBase(name) => self.lookup_var(name).is_some_and(|info| {
                info.kind.is_staged()
                    || matches!(
                        info.kind,
                        VarBindingKind::Owned | VarBindingKind::SharedRef | VarBindingKind::MutRef
                    )
            }),
            VirExpr::FieldAccess { base, .. } => self.is_borrowable_place(base),
            VirExpr::TupleProj { tuple, .. } => self.is_borrowable_place(tuple),
            VirExpr::CheckedValue { expr: inner, .. } => self.is_borrowable_place(inner),
            _ => false,
        }
    }

    /// Emit `expr` producing a shared reference `&T` without unnecessary cloning.
    fn emit_expr_ref(&mut self, expr: &VirExpr, indent: usize) -> String {
        match expr {
            VirExpr::Var(name) => match self.lookup_var(name) {
                Some(info) => {
                    let rname = &info.rust_name;
                    match info.kind {
                        VarBindingKind::SharedRef => rname.clone(),
                        VarBindingKind::MutRef => format!("&*{rname}"),
                        VarBindingKind::Owned => format!("&{rname}"),
                        VarBindingKind::DeltaMapOwned | VarBindingKind::DeltaMapMutRef => {
                            format!("&({rname}.to_btree_map())")
                        }
                        VarBindingKind::CowStageOwned | VarBindingKind::CowStageMutRef => {
                            format!("{rname}.as_ref()")
                        }
                    }
                }
                None => format!("&{}", rust_local_ident(name)),
            },
            VirExpr::OldBase(name) => match self.lookup_var(name) {
                Some(info) if info.kind.is_staged() => format!("{}.base()", info.rust_name),
                _ => self.emit_expr_ref(&VirExpr::Var(name.clone()), indent),
            },
            VirExpr::FieldAccess { base, field } => {
                let place = self.emit_place_expr(base, indent);
                format!("&{place}.{}", rust_ident(field))
            }
            VirExpr::TupleProj { tuple, index } => {
                let place = self.emit_place_expr(tuple, indent);
                format!("&({place}).{index}")
            }
            VirExpr::CheckedValue { expr: inner, .. } if self.is_borrowable_place(inner) => {
                let recv = self.emit_place_expr(inner, indent);
                format!("({recv}).value()")
            }
            VirExpr::IntLit(_)
            | VirExpr::U64Lit(_)
            | VirExpr::U32Lit(_)
            | VirExpr::U8Lit(_)
            | VirExpr::I64Lit(_)
            | VirExpr::I128Lit(_)
            | VirExpr::BytesLit(_)
            | VirExpr::BoolLit(_)
            | VirExpr::Unit
            | VirExpr::IntCast { .. }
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
            VirExpr::Var(name) => match self.lookup_var(name) {
                Some(info) => {
                    let rname = &info.rust_name;
                    match info.kind {
                        VarBindingKind::SharedRef | VarBindingKind::Owned => {
                            format!("{rname}.as_slice()")
                        }
                        VarBindingKind::MutRef => format!("(&*{rname}).as_slice()"),
                        VarBindingKind::CowStageOwned | VarBindingKind::CowStageMutRef => {
                            format!("{rname}.as_ref().as_slice()")
                        }
                        VarBindingKind::DeltaMapOwned | VarBindingKind::DeltaMapMutRef => {
                            format!("({rname}.to_btree_map()).as_slice()")
                        }
                    }
                }
                None => format!("{}.as_slice()", rust_local_ident(name)),
            },
            VirExpr::OldBase(name) => match self.lookup_var(name) {
                Some(info) if info.kind.is_staged() => {
                    format!("{}.base().as_slice()", info.rust_name)
                }
                _ => self.emit_slice_ref(&VirExpr::Var(name.clone()), indent),
            },
            VirExpr::CheckedValue { expr: inner, .. } if self.is_borrowable_place(inner) => {
                let recv = self.emit_place_expr(inner, indent);
                format!("({recv}).value().as_slice()")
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
            VirExpr::Var(name) => match self.lookup_var(name) {
                Some(info) => match info.kind {
                    VarBindingKind::Owned | VarBindingKind::SharedRef | VarBindingKind::MutRef => {
                        info.rust_name.clone()
                    }
                    VarBindingKind::CowStageOwned | VarBindingKind::CowStageMutRef => {
                        format!("{}.as_ref()", info.rust_name)
                    }
                    VarBindingKind::DeltaMapOwned | VarBindingKind::DeltaMapMutRef => {
                        format!("({}.to_btree_map())", info.rust_name)
                    }
                },
                None => rust_local_ident(name),
            },
            VirExpr::OldBase(name) => match self.lookup_var(name) {
                Some(info) if info.kind.is_staged() => format!("{}.base()", info.rust_name),
                _ => self.emit_place_expr(&VirExpr::Var(name.clone()), indent),
            },
            VirExpr::FieldAccess { base, field } => {
                let inner = self.emit_place_expr(base, indent);
                format!("{inner}.{}", rust_ident(field))
            }
            VirExpr::TupleProj { tuple, index } => {
                let inner = self.emit_place_expr(tuple, indent);
                format!("({inner}).{index}")
            }
            VirExpr::CheckedValue { expr: inner, .. } if self.is_borrowable_place(inner) => {
                let recv = self.emit_place_expr(inner, indent);
                format!("(*({recv}).value())")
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
                if matches!(op, VirBinOp::Eq | VirBinOp::Ne)
                    && let Some(stage_rname) = self.staged_equals_base_var(lhs, rhs)
                {
                    return if op == VirBinOp::Eq {
                        format!("{stage_rname}.equals_base()")
                    } else {
                        format!("(!({stage_rname}.equals_base()))")
                    };
                }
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
                    VirType::Int(VirIntRepr::CheckedU32) => {
                        let l = self.emit_expr_owned(lhs, indent);
                        let r = self.emit_expr_owned(rhs, indent);
                        let helper = match op {
                            VirBinOp::Add => "u32_checked_add",
                            VirBinOp::Sub => "u32_checked_sub",
                            VirBinOp::Mul => "u32_checked_mul",
                            VirBinOp::Div => "u32_checked_div",
                            VirBinOp::Mod => "u32_checked_rem",
                            _ => unreachable!(),
                        };
                        format!("vouch_rt::{helper}({l}, {r})")
                    }
                    VirType::Int(VirIntRepr::CheckedU8) => {
                        let l = self.emit_expr_owned(lhs, indent);
                        let r = self.emit_expr_owned(rhs, indent);
                        let helper = match op {
                            VirBinOp::Add => "u8_checked_add",
                            VirBinOp::Sub => "u8_checked_sub",
                            VirBinOp::Mul => "u8_checked_mul",
                            VirBinOp::Div => "u8_checked_div",
                            VirBinOp::Mod => "u8_checked_rem",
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
            .any(|a| a.is_inout || a.pass_mode.is_mut_inout());

        if !has_inout {
            let rendered: Vec<String> = args
                .iter()
                .map(|arg| match arg.pass_mode {
                    VirPassMode::ByVal => self.emit_expr_owned(&arg.expr, indent),
                    VirPassMode::ByRef => self.emit_expr_ref(&arg.expr, indent),
                    VirPassMode::InOutMut | VirPassMode::DeltaMapMut | VirPassMode::CowStageMut => {
                        unreachable!()
                    }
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
            if arg.is_inout || arg.pass_mode.is_mut_inout() {
                match &arg.expr {
                    VirExpr::Var(name) => {
                        let rname = self.var_rust_name(name);
                        let is_mut_ref = self.lookup_var(name).is_some_and(|v| {
                            matches!(
                                v.kind,
                                VarBindingKind::MutRef
                                    | VarBindingKind::DeltaMapMutRef
                                    | VarBindingKind::CowStageMutRef
                            )
                        });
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
                    VirPassMode::InOutMut | VirPassMode::DeltaMapMut | VirPassMode::CowStageMut => {
                        unreachable!()
                    }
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
                    rust_local_ident(name)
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
            VirPattern::U32Lit(n) => format!("{n}u32"),
            VirPattern::U8Lit(n) => format!("{n}u8"),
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
            VirPattern::BytesLit(bs) => {
                let tmp = self.fresh_name("pat");
                if bs.is_empty() {
                    extra_guards.push(format!("{tmp}.as_slice().is_empty()"));
                } else {
                    let elems: Vec<String> = bs.iter().map(|b| format!("{b}u8")).collect();
                    extra_guards.push(format!("({tmp}.as_slice() == &[{}])", elems.join(", ")));
                }
                tmp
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
            VirContainerOp::BytesEmpty => "vouch_rt::bytes_empty()".to_string(),
            VirContainerOp::BytesFromList(list) => {
                let xs = self.emit_slice_ref(list, indent);
                format!("vouch_rt::bytes_from_list({xs})")
            }
            VirContainerOp::BytesLen(bytes) => {
                let b = self.emit_expr_ref(bytes, indent);
                format!("vouch_rt::bytes_len({b})")
            }
            VirContainerOp::BytesIsEmpty(bytes) => {
                let b = self.emit_expr_ref(bytes, indent);
                format!("vouch_rt::bytes_is_empty({b})")
            }
            VirContainerOp::BytesGet { bytes, index } => {
                let b = self.emit_expr_ref(bytes, indent);
                let idx = self.emit_expr_ref(index, indent);
                format!("vouch_rt::bytes_get({b}, {idx})")
            }
            VirContainerOp::BytesSlice { bytes, start, end } => {
                let b = self.emit_expr_ref(bytes, indent);
                let s = self.emit_expr_ref(start, indent);
                let e = self.emit_expr_ref(end, indent);
                format!("vouch_rt::bytes_slice({b}, {s}, {e})")
            }
            VirContainerOp::BytesToList(bytes) => {
                let b = self.emit_expr_ref(bytes, indent);
                format!("vouch_rt::bytes_to_list({b})")
            }
            VirContainerOp::BytesEq { lhs, rhs } => {
                let l = self.emit_expr_ref(lhs, indent);
                let r = self.emit_expr_ref(rhs, indent);
                format!("vouch_rt::bytes_eq({l}, {r})")
            }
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
                let pname = rust_local_ident(param_name);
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
                let pname = rust_local_ident(param_name);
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
                let aname = rust_local_ident(acc_name);
                let aty = format_type(acc_ty);
                let ename = rust_local_ident(elem_name);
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
                if let Some(dm) = self.delta_map_ref_expr(map) {
                    format!("vouch_rt::delta_map_len({dm})")
                } else {
                    let m = self.emit_expr_ref(map, indent);
                    format!("vouch_rt::map_len({m})")
                }
            }
            VirContainerOp::MapIsEmpty(map) => {
                if let Some(dm) = self.delta_map_ref_expr(map) {
                    format!("vouch_rt::delta_map_is_empty({dm})")
                } else {
                    let m = self.emit_expr_ref(map, indent);
                    format!("vouch_rt::map_is_empty({m})")
                }
            }
            VirContainerOp::MapContains { map, key } => {
                let k = self.emit_expr_ref(key, indent);
                if let Some(dm) = self.delta_map_ref_expr(map) {
                    format!("vouch_rt::delta_map_contains({dm}, {k})")
                } else {
                    let m = self.emit_expr_ref(map, indent);
                    format!("vouch_rt::map_contains({m}, {k})")
                }
            }
            VirContainerOp::MapGet { map, key } => {
                let k = self.emit_expr_ref(key, indent);
                if let Some(dm) = self.delta_map_ref_expr(map) {
                    format!("vouch_rt::delta_map_get({dm}, {k})")
                } else {
                    let m = self.emit_expr_ref(map, indent);
                    format!("vouch_rt::map_get({m}, {k})")
                }
            }
            VirContainerOp::MapInsert { map, key, val } => {
                let k = self.emit_expr_owned(key, indent);
                let v = self.emit_expr_owned(val, indent);
                if let Some(dm) = self.delta_map_ref_expr(map) {
                    format!("vouch_rt::delta_map_insert({dm}, {k}, {v})")
                } else {
                    let m = self.emit_expr_ref(map, indent);
                    format!("vouch_rt::map_insert({m}, {k}, {v})")
                }
            }
            VirContainerOp::MapRemove { map, key } => {
                let k = self.emit_expr_ref(key, indent);
                if let Some(dm) = self.delta_map_ref_expr(map) {
                    format!("vouch_rt::delta_map_remove({dm}, {k})")
                } else {
                    let m = self.emit_expr_ref(map, indent);
                    format!("vouch_rt::map_remove({m}, {k})")
                }
            }
            VirContainerOp::MapKeys(map) => {
                if let Some(dm) = self.delta_map_ref_expr(map) {
                    format!("vouch_rt::delta_map_keys({dm})")
                } else {
                    let m = self.emit_expr_ref(map, indent);
                    format!("vouch_rt::map_keys({m})")
                }
            }
            VirContainerOp::MapValues(map) => {
                if let Some(dm) = self.delta_map_ref_expr(map) {
                    format!("vouch_rt::delta_map_values({dm})")
                } else {
                    let m = self.emit_expr_ref(map, indent);
                    format!("vouch_rt::map_values({m})")
                }
            }
            VirContainerOp::MapMapValues {
                map,
                key_name,
                key_ty,
                val_name,
                val_ty,
                body,
            } => {
                let dm_opt = self.delta_map_ref_expr(map);
                let m = if dm_opt.is_none() {
                    Some(self.emit_expr_ref(map, indent))
                } else {
                    None
                };
                let kname = rust_local_ident(key_name);
                let kty = format_type(key_ty);
                let vname = rust_local_ident(val_name);
                let vty = format_type(val_ty);
                self.push_scope();
                self.bind_var(key_name, VarBindingKind::SharedRef, Some(key_ty.clone()));
                self.bind_var(val_name, VarBindingKind::SharedRef, Some(val_ty.clone()));
                let body_code = self.emit_expr_owned(body, indent);
                self.pop_scope();
                if let Some(dm) = dm_opt {
                    format!(
                        "vouch_rt::delta_map_map_values({dm}, |{kname}: &{kty}, {vname}: &{vty}| {body_code})"
                    )
                } else {
                    let m = m.unwrap();
                    format!(
                        "vouch_rt::map_map_values({m}, |{kname}: &{kty}, {vname}: &{vty}| {body_code})"
                    )
                }
            }
        }
    }

    fn emit_witness_wrapper(&mut self, w: &VirWitnessWrapper) {
        self.fresh_counter = 0;

        let vis = if w.is_pub { "pub " } else { "" };
        let fn_name = rust_ident(&w.name);
        let checked_name = rust_ident(&format!("{}_checked", w.name));
        let with_obs_name = rust_ident(&format!("{}_with_observer", w.name));
        let obs_param = if w.params.iter().any(|p| p.name == "observer") {
            "__vouch_observer"
        } else {
            "observer"
        };
        let ret_ty_str = format_type(&w.ret_ty);

        let params_sig = format_wrapper_params(&w.params);
        let params_sig_with_obs = if params_sig.is_empty() {
            format!("{obs_param}: &mut __VouchObs")
        } else {
            format!("{params_sig}, {obs_param}: &mut __VouchObs")
        };

        let forward_args: Vec<String> =
            w.params.iter().map(|p| rust_local_ident(&p.name)).collect();
        let forward_args_str = forward_args.join(", ");
        let forward_with_obs = if forward_args_str.is_empty() {
            obs_param.to_string()
        } else {
            format!("{forward_args_str}, {obs_param}")
        };
        let forward_with_noop = if forward_args_str.is_empty() {
            "&mut vouch_rt::NoopObserver".to_string()
        } else {
            format!("{forward_args_str}, &mut vouch_rt::NoopObserver")
        };

        let cand_lit = format!("{:?}", w.name);
        let fb_lit = format!("{:?}", w.fallback_fn_name);
        let has_staged = !w.staged_params.is_empty();

        // 1. `<name>_checked<__VouchObs: vouch_rt::WitnessObserver>(...) -> Result<R, WitnessRuntimeError>`
        let _ = writeln!(
            self.out,
            "{vis}fn {checked_name}<__VouchObs: vouch_rt::WitnessObserver>({params_sig_with_obs}) -> Result<{ret_ty_str}, vouch_rt::WitnessRuntimeError> {{"
        );

        let cand_block =
            self.emit_wrapper_attempt_block(w, &w.raw_fn_name, w.candidate_via.as_ref(), true, 2);
        let _ = writeln!(
            self.out,
            "    let __vouch_cand_res: Result<_, (vouch_rt::WitnessFailureReason, usize)> = {{\n{cand_block}    }};"
        );

        if has_staged {
            let patch_pats: Vec<String> = (0..w.staged_params.len())
                .map(|i| format!("__vouch_patch_{i}"))
                .collect();
            let commit_pats: Vec<String> = (0..w.staged_params.len())
                .map(|i| format!("__vouch_commit_{i}"))
                .collect();
            let _ = writeln!(self.out, "    match __vouch_cand_res {{");
            let _ = writeln!(
                self.out,
                "        Ok((__vouch_ret, {}, {}, __vouch_touched)) => {{",
                format_tuple_str(&patch_pats),
                format_tuple_str(&commit_pats),
            );
            for (i, sp) in w.staged_params.iter().enumerate() {
                let pname = rust_local_ident(&sp.param_name);
                let _ = writeln!(self.out, "            if __vouch_commit_{i} {{");
                let _ = writeln!(
                    self.out,
                    "                __vouch_patch_{i}.apply_to({pname});"
                );
                let _ = writeln!(self.out, "            }}");
            }
            let _ = writeln!(
                self.out,
                "            {obs_param}.on_event(vouch_rt::WitnessEvent::CandidateAccepted {{"
            );
            let _ = writeln!(self.out, "                candidate: {cand_lit},");
            let _ = writeln!(self.out, "                touched_keys: __vouch_touched,");
            let _ = writeln!(self.out, "            }});");
            let _ = writeln!(self.out, "            return Ok(__vouch_ret);");
            let _ = writeln!(self.out, "        }}");
            let _ = writeln!(
                self.out,
                "        Err((__vouch_reason, __vouch_touched)) => {{"
            );
            let _ = writeln!(
                self.out,
                "            {obs_param}.on_event(vouch_rt::WitnessEvent::CandidateFailed {{"
            );
            let _ = writeln!(self.out, "                candidate: {cand_lit},");
            let _ = writeln!(self.out, "                reason: __vouch_reason,");
            let _ = writeln!(self.out, "                touched_keys: __vouch_touched,");
            let _ = writeln!(self.out, "            }});");
            let _ = writeln!(self.out, "        }}");
            let _ = writeln!(self.out, "    }}");
        } else {
            let _ = writeln!(self.out, "    match __vouch_cand_res {{");
            let _ = writeln!(self.out, "        Ok(__vouch_ret) => {{");
            let _ = writeln!(
                self.out,
                "            {obs_param}.on_event(vouch_rt::WitnessEvent::CandidateAccepted {{"
            );
            let _ = writeln!(self.out, "                candidate: {cand_lit},");
            let _ = writeln!(self.out, "                touched_keys: 0usize,");
            let _ = writeln!(self.out, "            }});");
            let _ = writeln!(self.out, "            return Ok(__vouch_ret);");
            let _ = writeln!(self.out, "        }}");
            let _ = writeln!(
                self.out,
                "        Err((__vouch_reason, __vouch_touched)) => {{"
            );
            let _ = writeln!(
                self.out,
                "            {obs_param}.on_event(vouch_rt::WitnessEvent::CandidateFailed {{"
            );
            let _ = writeln!(self.out, "                candidate: {cand_lit},");
            let _ = writeln!(self.out, "                reason: __vouch_reason,");
            let _ = writeln!(self.out, "                touched_keys: __vouch_touched,");
            let _ = writeln!(self.out, "            }});");
            let _ = writeln!(self.out, "        }}");
            let _ = writeln!(self.out, "    }}");
        }

        // Fallback attempt in a completely fresh isolated scope on untouched caller state.
        let fb_callee = w
            .fallback_staged_fn_name
            .as_deref()
            .unwrap_or(&w.fallback_fn_name);
        let fb_block =
            self.emit_wrapper_attempt_block(w, fb_callee, w.fallback_via.as_ref(), false, 2);
        let _ = writeln!(
            self.out,
            "    let __vouch_fb_res: Result<_, vouch_rt::WitnessFailureReason> = {{\n{fb_block}    }};"
        );

        if has_staged {
            let patch_pats: Vec<String> = (0..w.staged_params.len())
                .map(|i| format!("__vouch_patch_{i}"))
                .collect();
            let commit_pats: Vec<String> = (0..w.staged_params.len())
                .map(|i| format!("__vouch_commit_{i}"))
                .collect();
            let _ = writeln!(self.out, "    match __vouch_fb_res {{");
            let _ = writeln!(
                self.out,
                "        Ok((__vouch_ret, {}, {}, __vouch_touched)) => {{",
                format_tuple_str(&patch_pats),
                format_tuple_str(&commit_pats),
            );
            for (i, sp) in w.staged_params.iter().enumerate() {
                let pname = rust_local_ident(&sp.param_name);
                let _ = writeln!(self.out, "            if __vouch_commit_{i} {{");
                let _ = writeln!(
                    self.out,
                    "                __vouch_patch_{i}.apply_to({pname});"
                );
                let _ = writeln!(self.out, "            }}");
            }
            let _ = writeln!(
                self.out,
                "            {obs_param}.on_event(vouch_rt::WitnessEvent::FallbackSucceeded {{"
            );
            let _ = writeln!(self.out, "                candidate: {cand_lit},");
            let _ = writeln!(self.out, "                fallback: {fb_lit},");
            let _ = writeln!(self.out, "                touched_keys: __vouch_touched,");
            let _ = writeln!(self.out, "            }});");
            let _ = writeln!(self.out, "            Ok(__vouch_ret)");
            let _ = writeln!(self.out, "        }}");
            let _ = writeln!(self.out, "        Err(__vouch_fb_reason) => {{");
            let _ = writeln!(
                self.out,
                "            {obs_param}.on_event(vouch_rt::WitnessEvent::FallbackFailed {{"
            );
            let _ = writeln!(self.out, "                candidate: {cand_lit},");
            let _ = writeln!(self.out, "                fallback: {fb_lit},");
            let _ = writeln!(self.out, "                reason: __vouch_fb_reason,");
            let _ = writeln!(self.out, "            }});");
            let _ = writeln!(
                self.out,
                "            Err(vouch_rt::WitnessRuntimeError::new({cand_lit}, {fb_lit}, __vouch_fb_reason))"
            );
            let _ = writeln!(self.out, "        }}");
            let _ = writeln!(self.out, "    }}");
        } else {
            let _ = writeln!(self.out, "    match __vouch_fb_res {{");
            let _ = writeln!(self.out, "        Ok(__vouch_ret) => {{");
            let _ = writeln!(
                self.out,
                "            {obs_param}.on_event(vouch_rt::WitnessEvent::FallbackSucceeded {{"
            );
            let _ = writeln!(self.out, "                candidate: {cand_lit},");
            let _ = writeln!(self.out, "                fallback: {fb_lit},");
            let _ = writeln!(self.out, "                touched_keys: 0usize,");
            let _ = writeln!(self.out, "            }});");
            let _ = writeln!(self.out, "            Ok(__vouch_ret)");
            let _ = writeln!(self.out, "        }}");
            let _ = writeln!(self.out, "        Err(__vouch_fb_reason) => {{");
            let _ = writeln!(
                self.out,
                "            {obs_param}.on_event(vouch_rt::WitnessEvent::FallbackFailed {{"
            );
            let _ = writeln!(self.out, "                candidate: {cand_lit},");
            let _ = writeln!(self.out, "                fallback: {fb_lit},");
            let _ = writeln!(self.out, "                reason: __vouch_fb_reason,");
            let _ = writeln!(self.out, "            }});");
            let _ = writeln!(
                self.out,
                "            Err(vouch_rt::WitnessRuntimeError::new({cand_lit}, {fb_lit}, __vouch_fb_reason))"
            );
            let _ = writeln!(self.out, "        }}");
            let _ = writeln!(self.out, "    }}");
        }
        self.out.push_str("}\n\n");

        // 2. `<name>_with_observer<__VouchObs: vouch_rt::WitnessObserver>(...) -> R`
        if w.ret_ty == VirType::Unit {
            let _ = writeln!(
                self.out,
                "{vis}fn {with_obs_name}<__VouchObs: vouch_rt::WitnessObserver>({params_sig_with_obs}) {{"
            );
        } else {
            let _ = writeln!(
                self.out,
                "{vis}fn {with_obs_name}<__VouchObs: vouch_rt::WitnessObserver>({params_sig_with_obs}) -> {ret_ty_str} {{"
            );
        }
        let _ = writeln!(self.out, "    match {checked_name}({forward_with_obs}) {{");
        let _ = writeln!(self.out, "        Ok(__vouch_ok) => __vouch_ok,");
        let _ = writeln!(
            self.out,
            "        Err(__vouch_err) => panic!(\"{{__vouch_err}}\"),"
        );
        let _ = writeln!(self.out, "    }}");
        self.out.push_str("}\n\n");

        // 3. `<name>(...) -> R` delegating to `<name>_with_observer(..., &mut vouch_rt::NoopObserver)`
        if w.ret_ty == VirType::Unit {
            let _ = writeln!(self.out, "{vis}fn {fn_name}({params_sig}) {{");
        } else {
            let _ = writeln!(
                self.out,
                "{vis}fn {fn_name}({params_sig}) -> {ret_ty_str} {{"
            );
        }
        let _ = writeln!(self.out, "    {with_obs_name}({forward_with_noop})");
        self.out.push_str("}\n");
    }

    // The raw status leaves the wrapper unchanged, so a fallback must satisfy
    // the public adapter as well as its own before any patch can be published.
    fn emit_via_projection(
        &mut self,
        w: &VirWitnessWrapper,
        via: &VirViaSpec,
        staged_by_name: &BTreeMap<&str, VirIsolationMode>,
        binding: &str,
        indent: usize,
    ) -> String {
        let pad = indent_str(indent);
        let has_staged = !w.staged_params.is_empty();
        let mut buf = String::new();
        self.push_scope();
        for p in &w.params {
            if let Some(&iso) = staged_by_name.get(p.name.as_str()) {
                let kind = match iso {
                    VirIsolationMode::DeltaMap => VarBindingKind::DeltaMapOwned,
                    VirIsolationMode::CowStage => VarBindingKind::CowStageOwned,
                };
                self.bind_var_aliased(&p.name, stage_var_name(&p.name), kind, Some(p.ty.clone()));
            } else {
                let kind = match p.mode {
                    VirPassMode::ByVal => VarBindingKind::Owned,
                    VirPassMode::ByRef => VarBindingKind::SharedRef,
                    VirPassMode::InOutMut => VarBindingKind::MutRef,
                    VirPassMode::DeltaMapMut => VarBindingKind::DeltaMapMutRef,
                    VirPassMode::CowStageMut => VarBindingKind::CowStageMutRef,
                };
                self.bind_var(&p.name, kind, Some(p.ty.clone()));
            }
        }
        if via.ret_binder != "_" {
            self.bind_var_aliased(
                &via.ret_binder,
                "__vouch_ret".to_string(),
                VarBindingKind::Owned,
                Some(w.ret_ty.clone()),
            );
        }

        let scrut = if w.ret_ty.is_copy_scalar() {
            "__vouch_ret".to_string()
        } else {
            "__vouch_ret.clone()".to_string()
        };
        let arm_pad = indent_str(indent + 1);
        let body_pad = indent_str(indent + 2);
        let inner_pad = indent_str(indent + 3);

        let _ = writeln!(buf, "{pad}let {binding} = match {scrut} {{");
        for arm in &via.arms {
            self.push_scope();
            let mut extra_guards = Vec::new();
            let pat_code = self.emit_pattern(&arm.pattern, Some(&w.ret_ty), &mut extra_guards);
            let pat_guard = if extra_guards.is_empty() {
                String::new()
            } else {
                format!(" if {}", extra_guards.join(" && "))
            };

            let mut checks = Vec::new();
            for fp in &arm.frame_preserved_params {
                if staged_by_name.contains_key(fp.as_str()) {
                    checks.push(format!("{}.equals_base()", stage_var_name(fp)));
                }
            }
            if let Some(g) = &arm.guard {
                let gcode = self.emit_expr_owned(g, indent + 2);
                checks.push(format!("({gcode})"));
            }

            let obs_code = self.emit_expr_owned(&arm.obs_expr, indent + 3);
            let some_val = if has_staged {
                let flags: Vec<String> = w
                    .staged_params
                    .iter()
                    .map(|sp| {
                        if arm
                            .exposed_inout_params
                            .iter()
                            .any(|ep| ep == &sp.param_name)
                        {
                            "true".to_string()
                        } else {
                            "false".to_string()
                        }
                    })
                    .collect();
                format!("Some(({obs_code}, {}))", format_tuple_str(&flags))
            } else {
                format!("Some({obs_code})")
            };

            if checks.is_empty() {
                let _ = writeln!(buf, "{arm_pad}{pat_code}{pat_guard} => {some_val},");
            } else {
                let cond = checks.join(" && ");
                let _ = writeln!(buf, "{arm_pad}{pat_code}{pat_guard} => {{");
                let _ = writeln!(buf, "{body_pad}if {cond} {{");
                let _ = writeln!(buf, "{inner_pad}{some_val}");
                let _ = writeln!(buf, "{body_pad}}} else {{");
                let _ = writeln!(buf, "{inner_pad}None");
                let _ = writeln!(buf, "{body_pad}}}");
                let _ = writeln!(buf, "{arm_pad}}},");
            }
            self.pop_scope();
        }
        let _ = writeln!(buf, "{arm_pad}#[allow(unreachable_patterns)]");
        let _ = writeln!(buf, "{arm_pad}_ => None,");
        let _ = writeln!(buf, "{pad}}};");
        self.pop_scope();

        buf
    }

    fn emit_wrapper_attempt_block(
        &mut self,
        w: &VirWitnessWrapper,
        callee_name: &str,
        via_opt: Option<&VirViaSpec>,
        is_candidate: bool,
        indent: usize,
    ) -> String {
        let pad = indent_str(indent);
        let mut buf = String::new();
        let has_staged = !w.staged_params.is_empty();
        let staged_by_name: BTreeMap<&str, VirIsolationMode> = w
            .staged_params
            .iter()
            .map(|sp| (sp.param_name.as_str(), sp.isolation))
            .collect();

        // 1. Open fresh read-only-borrowed isolation stages for every `inout` param.
        for sp in &w.staged_params {
            let sname = stage_var_name(&sp.param_name);
            let pname = rust_local_ident(&sp.param_name);
            match sp.isolation {
                VirIsolationMode::DeltaMap => {
                    let _ = writeln!(
                        buf,
                        "{pad}let mut {sname} = vouch_rt::DeltaMap::new(&*{pname});"
                    );
                }
                VirIsolationMode::CowStage => {
                    let _ = writeln!(
                        buf,
                        "{pad}let mut {sname} = vouch_rt::CowStage::new(&*{pname});"
                    );
                }
            }
        }

        // 2. Call candidate `__raw` or fallback (`__staged` / bare).
        let call_args: Vec<String> = w
            .params
            .iter()
            .map(|p| {
                if staged_by_name.contains_key(p.name.as_str()) {
                    format!("&mut {}", stage_var_name(&p.name))
                } else {
                    rust_local_ident(&p.name)
                }
            })
            .collect();
        let _ = writeln!(
            buf,
            "{pad}let __vouch_ret = {}({});",
            rust_ident(callee_name),
            call_args.join(", ")
        );

        // 3. Record `touched_keys` before consuming stages.
        if has_staged || is_candidate {
            if has_staged {
                let terms: Vec<String> = w
                    .staged_params
                    .iter()
                    .map(|sp| {
                        let sname = stage_var_name(&sp.param_name);
                        match sp.isolation {
                            VirIsolationMode::DeltaMap => format!("{sname}.touched_keys()"),
                            VirIsolationMode::CowStage => {
                                format!("usize::from({sname}.is_modified())")
                            }
                        }
                    })
                    .collect();
                let _ = writeln!(
                    buf,
                    "{pad}let __vouch_touched: usize = {};",
                    terms.join(" + ")
                );
            } else {
                let _ = writeln!(buf, "{pad}let __vouch_touched: usize = 0usize;");
            }
        }

        // Helper closures for Ok / Err expressions inside this attempt block.
        let err_expr = |reason: &str| {
            if is_candidate {
                format!("Err((vouch_rt::WitnessFailureReason::{reason}, __vouch_touched))")
            } else {
                format!("Err(vouch_rt::WitnessFailureReason::{reason})")
            }
        };
        let patches_tuple = if has_staged {
            let patches: Vec<String> = w
                .staged_params
                .iter()
                .map(|sp| format!("{}.into_patch()", stage_var_name(&sp.param_name)))
                .collect();
            format_tuple_str(&patches)
        } else {
            String::new()
        };
        let ok_expr = |commit_flags_expr: &str| {
            if has_staged {
                format!("Ok((__vouch_ret, {patches_tuple}, {commit_flags_expr}, __vouch_touched))")
            } else {
                "Ok(__vouch_ret)".to_string()
            }
        };

        // 4. Compute witness argument list in contract parameter order.
        let param_order: Vec<usize> = match via_opt {
            Some(via) => via.contract_param_order.clone(),
            None => (0..w.params.len()).collect(),
        };
        let mut witness_args = Vec::with_capacity(param_order.len() + 1);
        for (c_idx, &p_idx) in param_order.iter().enumerate() {
            let p = &w.params[p_idx];
            let w_mode = w
                .witness_param_modes
                .get(c_idx)
                .copied()
                .unwrap_or_else(|| p.ty.default_read_pass_mode());
            if staged_by_name.contains_key(p.name.as_str()) {
                let sname = stage_var_name(&p.name);
                if w_mode == VirPassMode::ByVal {
                    if p.ty.is_copy_scalar() {
                        witness_args.push(format!("(*{sname}.base())"));
                    } else {
                        witness_args.push(format!("{sname}.base().clone()"));
                    }
                } else {
                    // Pass `&base` directly with zero cloning.
                    witness_args.push(format!("{sname}.base()"));
                }
            } else {
                let pname = rust_local_ident(&p.name);
                match (p.mode, w_mode) {
                    (VirPassMode::ByVal, VirPassMode::ByVal) => witness_args.push(pname),
                    (VirPassMode::ByVal, VirPassMode::ByRef) => {
                        witness_args.push(format!("&{pname}"))
                    }
                    (VirPassMode::ByRef, VirPassMode::ByRef) => witness_args.push(pname),
                    (VirPassMode::ByRef, VirPassMode::ByVal) => {
                        if p.ty.is_copy_scalar() {
                            witness_args.push(format!("(*{pname})"));
                        } else {
                            witness_args.push(format!("(*{pname}).clone()"));
                        }
                    }
                    _ => witness_args.push(pname),
                }
            }
        }
        let obs_mode = w
            .witness_param_modes
            .get(param_order.len())
            .copied()
            .unwrap_or(VirPassMode::ByRef);
        if via_opt.is_some() {
            if obs_mode == VirPassMode::ByVal {
                witness_args.push("__vouch_obs".to_string());
            } else {
                witness_args.push("&__vouch_obs".to_string());
            }
        } else if obs_mode == VirPassMode::ByVal {
            if w.ret_ty.is_copy_scalar() {
                witness_args.push("__vouch_ret".to_string());
            } else {
                witness_args.push("__vouch_ret.clone()".to_string());
            }
        } else {
            witness_args.push("&__vouch_ret".to_string());
        }
        let witness_call = format!(
            "{}({})",
            rust_ident(&w.witness_fn_name),
            witness_args.join(", ")
        );

        // 5. Emit AdapterOk (if `via` present) + witness check.
        if let Some(via) = via_opt {
            let arm_pad = indent_str(indent + 1);
            let body_pad = indent_str(indent + 2);
            let inner_pad = indent_str(indent + 3);

            buf.push_str(&self.emit_via_projection(
                w,
                via,
                &staged_by_name,
                "__vouch_via_opt",
                indent,
            ));
            if !is_candidate
                && let Some(public) = &w.candidate_via
                && public != via
            {
                buf.push_str(&self.emit_via_projection(
                    w,
                    public,
                    &staged_by_name,
                    "__vouch_public_via",
                    indent,
                ));
                // Compare both the observed value and the per-parameter commit bits.
                // None on either side takes the existing AdapterOkFailed path.
                let _ = writeln!(
                    buf,
                    "{pad}let __vouch_via_opt = if __vouch_via_opt == __vouch_public_via {{ __vouch_public_via }} else {{ None }};"
                );
            }
            let _ = writeln!(buf, "{pad}match __vouch_via_opt {{");
            let _ = writeln!(buf, "{arm_pad}None => {},", err_expr("AdapterOkFailed"));
            if has_staged {
                let _ = writeln!(
                    buf,
                    "{arm_pad}Some((__vouch_obs, __vouch_commit_flags)) => {{"
                );
            } else {
                let _ = writeln!(buf, "{arm_pad}Some(__vouch_obs) => {{");
            }
            let _ = writeln!(buf, "{body_pad}if {witness_call} {{");
            let _ = writeln!(buf, "{inner_pad}{}", ok_expr("__vouch_commit_flags"));
            let _ = writeln!(buf, "{body_pad}}} else {{");
            let _ = writeln!(buf, "{inner_pad}{}", err_expr("WitnessRejected"));
            let _ = writeln!(buf, "{body_pad}}}");
            let _ = writeln!(buf, "{arm_pad}}}");
            let _ = writeln!(buf, "{pad}}}");
        } else {
            let all_true = if has_staged {
                let flags = vec!["true".to_string(); w.staged_params.len()];
                format_tuple_str(&flags)
            } else {
                String::new()
            };
            let arm_pad = indent_str(indent + 1);
            let _ = writeln!(buf, "{pad}if {witness_call} {{");
            let _ = writeln!(buf, "{arm_pad}{}", ok_expr(&all_true));
            let _ = writeln!(buf, "{pad}}} else {{");
            let _ = writeln!(buf, "{arm_pad}{}", err_expr("WitnessRejected"));
            let _ = writeln!(buf, "{pad}}}");
        }

        buf
    }

    /// Best-effort type inference from VIR annotations + module declarations.
    /// Used to avoid unnecessary `.clone()` on `Copy` scalars and to assign types to pattern bindings.
    fn infer_expr_ty(&self, expr: &VirExpr) -> Option<VirType> {
        match expr {
            VirExpr::Unit => Some(VirType::Unit),
            VirExpr::BoolLit(_) => Some(VirType::Bool),
            VirExpr::IntLit(_) => Some(VirType::big_int()),
            VirExpr::U64Lit(_) => Some(VirType::u64()),
            VirExpr::U32Lit(_) => Some(VirType::u32()),
            VirExpr::U8Lit(_) => Some(VirType::u8()),
            VirExpr::I64Lit(_) => Some(VirType::i64()),
            VirExpr::I128Lit(_) => Some(VirType::i128()),
            VirExpr::BytesLit(_) => Some(VirType::Bytes),
            VirExpr::IntCast { to_ty, checked, .. } => {
                if *checked {
                    Some(VirType::Option(Box::new(to_ty.clone())))
                } else {
                    Some(to_ty.clone())
                }
            }
            VirExpr::Var(name) | VirExpr::OldBase(name) => {
                self.lookup_var(name).and_then(|v| v.ty.clone())
            }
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
            VirExpr::Call { callee, .. } => self
                .module
                .find_function(callee)
                .map(|f| f.ret_ty.clone())
                .or_else(|| self.module.find_wrapper(callee).map(|w| w.ret_ty.clone())),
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
                VirContainerOp::BytesEmpty | VirContainerOp::BytesFromList(_) => {
                    Some(VirType::Bytes)
                }
                VirContainerOp::BytesLen(_) => Some(VirType::big_int()),
                VirContainerOp::BytesIsEmpty(_) | VirContainerOp::BytesEq { .. } => {
                    Some(VirType::Bool)
                }
                VirContainerOp::BytesGet { .. } => Some(VirType::Option(Box::new(VirType::u8()))),
                VirContainerOp::BytesSlice { .. } => {
                    Some(VirType::Option(Box::new(VirType::Bytes)))
                }
                VirContainerOp::BytesToList(_) => Some(VirType::List(Box::new(VirType::u8()))),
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
            VirExpr::CheckedCheck {
                inner_ty, pred_fn, ..
            } => Some(VirType::Option(Box::new(VirType::Checked {
                inner: Box::new(inner_ty.clone()),
                pred_fn: pred_fn.clone(),
            }))),
            VirExpr::CheckedFromProved {
                inner_ty, pred_fn, ..
            } => Some(VirType::Checked {
                inner: Box::new(inner_ty.clone()),
                pred_fn: pred_fn.clone(),
            }),
            VirExpr::CheckedValue { inner_ty, .. } => Some(inner_ty.clone()),
        }
    }
}

fn stage_var_name(param_name: &str) -> String {
    format!("__vouch_stage_{param_name}")
}

fn format_tuple_str(items: &[String]) -> String {
    if items.is_empty() {
        "()".to_string()
    } else if items.len() == 1 {
        format!("({},)", items[0])
    } else {
        format!("({})", items.join(", "))
    }
}

fn format_wrapper_params(params: &[vouch_vir::VirParam]) -> String {
    let mut parts = Vec::with_capacity(params.len());
    for p in params {
        let pname = rust_local_ident(&p.name);
        let pty = format_type(&p.ty);
        match p.mode {
            VirPassMode::ByVal => parts.push(format!("{pname}: {pty}")),
            VirPassMode::ByRef => parts.push(format!("{pname}: &{pty}")),
            VirPassMode::InOutMut => parts.push(format!("{pname}: &mut {pty}")),
            VirPassMode::DeltaMapMut => {
                if let VirType::Map(k, v) = &p.ty {
                    parts.push(format!(
                        "{pname}: &mut vouch_rt::DeltaMap<'_, {}, {}>",
                        format_type(k),
                        format_type(v)
                    ));
                } else {
                    parts.push(format!("{pname}: &mut {pty}"));
                }
            }
            VirPassMode::CowStageMut => {
                parts.push(format!("{pname}: &mut vouch_rt::CowStage<'_, {pty}>"));
            }
        }
    }
    parts.join(", ")
}

fn format_type(ty: &VirType) -> String {
    match ty {
        VirType::Unit => "()".to_string(),
        VirType::Bool => "bool".to_string(),
        VirType::Int(VirIntRepr::BigInt) => "vouch_rt::Int".to_string(),
        VirType::Int(VirIntRepr::CheckedU64) => "u64".to_string(),
        VirType::Int(VirIntRepr::CheckedU32) => "u32".to_string(),
        VirType::Int(VirIntRepr::CheckedU8) => "u8".to_string(),
        VirType::Int(VirIntRepr::CheckedI64) => "i64".to_string(),
        VirType::Int(VirIntRepr::CheckedI128) => "i128".to_string(),
        VirType::Bytes => "vouch_rt::Bytes".to_string(),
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
        VirType::Checked { inner, pred_fn } => format!(
            "__vouch_checked::Checked<{}, {}>",
            format_type(inner),
            pred_marker_ident(pred_fn)
        ),
    }
}

fn pred_marker_ident(pred_fn: &str) -> String {
    let mut out = String::from("__VouchPred_");
    for ch in pred_fn.chars() {
        if ch.is_ascii_alphanumeric() || ch == '_' {
            out.push(ch);
        } else {
            let _ = write!(out, "_x{:02x}_", ch as u32);
        }
    }
    out
}

fn collect_checked_preds_in_module(module: &VirModule) -> Vec<(String, VirType, bool)> {
    let mut map: BTreeMap<String, (VirType, bool)> = BTreeMap::new();

    for s in &module.structs {
        for (_, fty) in &s.fields {
            collect_checked_in_vir_type(fty, &mut map);
        }
    }
    for e in &module.enums {
        for (_, payload) in &e.variants {
            if let Some(pty) = payload {
                collect_checked_in_vir_type(pty, &mut map);
            }
        }
    }
    for f in &module.functions {
        for p in &f.params {
            collect_checked_in_vir_type(&p.ty, &mut map);
        }
        collect_checked_in_vir_type(&f.ret_ty, &mut map);
        collect_checked_in_vir_expr(&f.body, &mut map);
    }
    for w in &module.wrappers {
        for p in &w.params {
            collect_checked_in_vir_type(&p.ty, &mut map);
        }
        collect_checked_in_vir_type(&w.ret_ty, &mut map);
        for sp in &w.staged_params {
            collect_checked_in_vir_type(&sp.ty, &mut map);
        }
        for via in [&w.candidate_via, &w.fallback_via].into_iter().flatten() {
            for arm in &via.arms {
                if let Some(g) = &arm.guard {
                    collect_checked_in_vir_expr(g, &mut map);
                }
                collect_checked_in_vir_expr(&arm.obs_expr, &mut map);
            }
        }
    }

    map.into_iter()
        .map(|(pred_fn, (inner_ty, has_check))| (pred_fn, inner_ty, has_check))
        .collect()
}

fn record_checked_pred(
    map: &mut BTreeMap<String, (VirType, bool)>,
    pred_fn: &str,
    inner_ty: &VirType,
    is_check_call: bool,
) {
    let entry = map
        .entry(pred_fn.to_string())
        .or_insert_with(|| (inner_ty.clone(), false));
    if is_check_call {
        entry.1 = true;
    }
}

fn rust_int_cast_helper(from_ty: &VirType, to_ty: &VirType, checked: bool) -> &'static str {
    let from_slug = match from_ty {
        VirType::Int(VirIntRepr::BigInt) => "int",
        VirType::Int(VirIntRepr::CheckedI64) => "i64",
        VirType::Int(VirIntRepr::CheckedU64) => "u64",
        VirType::Int(VirIntRepr::CheckedU32) => "u32",
        VirType::Int(VirIntRepr::CheckedU8) => "u8",
        other => panic!("unexpected IntCast source type in Rust codegen: {other:?}"),
    };
    let to_slug = match to_ty {
        VirType::Int(VirIntRepr::BigInt) => "int",
        VirType::Int(VirIntRepr::CheckedI64) => "i64",
        VirType::Int(VirIntRepr::CheckedU64) => "u64",
        VirType::Int(VirIntRepr::CheckedU32) => "u32",
        VirType::Int(VirIntRepr::CheckedU8) => "u8",
        other => panic!("unexpected IntCast target type in Rust codegen: {other:?}"),
    };
    match (from_slug, to_slug, checked) {
        ("u8", "u32", false) => "u8_to_u32",
        ("u8", "u64", false) => "u8_to_u64",
        ("u8", "i64", false) => "u8_to_i64",
        ("u8", "int", false) => "u8_to_int",
        ("u32", "u64", false) => "u32_to_u64",
        ("u32", "i64", false) => "u32_to_i64",
        ("u32", "int", false) => "u32_to_int",
        ("u64", "int", false) => "u64_to_int",
        ("i64", "int", false) => "i64_to_int",
        ("int", "i64", true) => "int_try_to_i64",
        ("int", "u64", true) => "int_try_to_u64",
        ("int", "u32", true) => "int_try_to_u32",
        ("int", "u8", true) => "int_try_to_u8",
        ("i64", "u64", true) => "i64_try_to_u64",
        ("i64", "u32", true) => "i64_try_to_u32",
        ("i64", "u8", true) => "i64_try_to_u8",
        ("u64", "i64", true) => "u64_try_to_i64",
        ("u64", "u32", true) => "u64_try_to_u32",
        ("u64", "u8", true) => "u64_try_to_u8",
        ("u32", "u8", true) => "u32_try_to_u8",
        _ => {
            panic!("unsupported IntCast pair in Rust codegen: ({from_slug}, {to_slug}, {checked})")
        }
    }
}

fn collect_checked_in_vir_type(ty: &VirType, map: &mut BTreeMap<String, (VirType, bool)>) {
    match ty {
        VirType::Unit
        | VirType::Bool
        | VirType::Bytes
        | VirType::Int(_)
        | VirType::Struct(_)
        | VirType::Enum(_) => {}
        VirType::Tuple(elems) => {
            for e in elems {
                collect_checked_in_vir_type(e, map);
            }
        }
        VirType::Option(inner) | VirType::List(inner) => {
            collect_checked_in_vir_type(inner, map);
        }
        VirType::Map(k, v) => {
            collect_checked_in_vir_type(k, map);
            collect_checked_in_vir_type(v, map);
        }
        VirType::Checked { inner, pred_fn } => {
            record_checked_pred(map, pred_fn, inner, false);
            collect_checked_in_vir_type(inner, map);
        }
    }
}

fn collect_checked_in_vir_stmt(stmt: &VirStmt, acc: &mut BTreeMap<String, (VirType, bool)>) {
    match stmt {
        VirStmt::Let { ty, value, .. } => {
            collect_checked_in_vir_type(ty, acc);
            collect_checked_in_vir_expr(value, acc);
        }
        VirStmt::Assign { value, .. } | VirStmt::Expr(value) => {
            collect_checked_in_vir_expr(value, acc);
        }
        VirStmt::MapSet { key, val, .. } => {
            collect_checked_in_vir_expr(key, acc);
            collect_checked_in_vir_expr(val, acc);
        }
        VirStmt::MapRemove { key, .. } => collect_checked_in_vir_expr(key, acc),
        VirStmt::ListPush { elem, .. } => collect_checked_in_vir_expr(elem, acc),
        VirStmt::ForList { list, body, .. } => {
            collect_checked_in_vir_expr(list, acc);
            for s in body {
                collect_checked_in_vir_stmt(s, acc);
            }
        }
        VirStmt::ForBytes { bytes, body, .. } => {
            collect_checked_in_vir_expr(bytes, acc);
            for s in body {
                collect_checked_in_vir_stmt(s, acc);
            }
        }
        VirStmt::ForMap { map, body, .. } => {
            collect_checked_in_vir_expr(map, acc);
            for s in body {
                collect_checked_in_vir_stmt(s, acc);
            }
        }
        VirStmt::Break | VirStmt::Continue => {}
    }
}

fn collect_checked_in_vir_expr(expr: &VirExpr, acc: &mut BTreeMap<String, (VirType, bool)>) {
    match expr {
        VirExpr::Unit
        | VirExpr::BoolLit(_)
        | VirExpr::IntLit(_)
        | VirExpr::U64Lit(_)
        | VirExpr::U32Lit(_)
        | VirExpr::U8Lit(_)
        | VirExpr::I64Lit(_)
        | VirExpr::I128Lit(_)
        | VirExpr::BytesLit(_)
        | VirExpr::Var(_)
        | VirExpr::OldBase(_) => {}
        VirExpr::IntCast {
            from_ty,
            to_ty,
            expr: inner,
            ..
        } => {
            collect_checked_in_vir_type(from_ty, acc);
            collect_checked_in_vir_type(to_ty, acc);
            collect_checked_in_vir_expr(inner, acc);
        }
        VirExpr::OptionNone { elem_ty } => collect_checked_in_vir_type(elem_ty, acc),
        VirExpr::OptionSome(inner)
        | VirExpr::TupleProj { tuple: inner, .. }
        | VirExpr::FieldAccess { base: inner, .. }
        | VirExpr::Return(inner) => collect_checked_in_vir_expr(inner, acc),
        VirExpr::Unary {
            operand_ty,
            expr: inner,
            ..
        } => {
            collect_checked_in_vir_type(operand_ty, acc);
            collect_checked_in_vir_expr(inner, acc);
        }
        VirExpr::Binary {
            operand_ty,
            lhs,
            rhs,
            ..
        } => {
            collect_checked_in_vir_type(operand_ty, acc);
            collect_checked_in_vir_expr(lhs, acc);
            collect_checked_in_vir_expr(rhs, acc);
        }
        VirExpr::TupleLit(items) => {
            for it in items {
                collect_checked_in_vir_expr(it, acc);
            }
        }
        VirExpr::ListLit { elem_ty, items } => {
            collect_checked_in_vir_type(elem_ty, acc);
            for it in items {
                collect_checked_in_vir_expr(it, acc);
            }
        }
        VirExpr::MapLit {
            key_ty,
            val_ty,
            entries,
        } => {
            collect_checked_in_vir_type(key_ty, acc);
            collect_checked_in_vir_type(val_ty, acc);
            for (k, v) in entries {
                collect_checked_in_vir_expr(k, acc);
                collect_checked_in_vir_expr(v, acc);
            }
        }
        VirExpr::StructLit { fields, .. } => {
            for (_, v) in fields {
                collect_checked_in_vir_expr(v, acc);
            }
        }
        VirExpr::EnumVariant { payload, .. } => {
            if let Some(p) = payload {
                collect_checked_in_vir_expr(p, acc);
            }
        }
        VirExpr::Call { args, .. } => {
            for a in args {
                collect_checked_in_vir_expr(&a.expr, acc);
            }
        }
        VirExpr::If {
            cond,
            then_branch,
            else_branch,
        } => {
            collect_checked_in_vir_expr(cond, acc);
            collect_checked_in_vir_expr(then_branch, acc);
            if let Some(eb) = else_branch {
                collect_checked_in_vir_expr(eb, acc);
            }
        }
        VirExpr::Match { scrutinee, arms } => {
            collect_checked_in_vir_expr(scrutinee, acc);
            for arm in arms {
                if let Some(g) = &arm.guard {
                    collect_checked_in_vir_expr(g, acc);
                }
                collect_checked_in_vir_expr(&arm.body, acc);
            }
        }
        VirExpr::Block { stmts, tail } => {
            for s in stmts {
                collect_checked_in_vir_stmt(s, acc);
            }
            if let Some(t) = tail {
                collect_checked_in_vir_expr(t, acc);
            }
        }
        VirExpr::ContainerOp(op) => match op {
            VirContainerOp::BytesEmpty => {}
            VirContainerOp::BytesFromList(a)
            | VirContainerOp::BytesLen(a)
            | VirContainerOp::BytesIsEmpty(a)
            | VirContainerOp::BytesToList(a) => collect_checked_in_vir_expr(a, acc),
            VirContainerOp::BytesGet { bytes: a, index: b }
            | VirContainerOp::BytesEq { lhs: a, rhs: b } => {
                collect_checked_in_vir_expr(a, acc);
                collect_checked_in_vir_expr(b, acc);
            }
            VirContainerOp::BytesSlice { bytes, start, end } => {
                collect_checked_in_vir_expr(bytes, acc);
                collect_checked_in_vir_expr(start, acc);
                collect_checked_in_vir_expr(end, acc);
            }
            VirContainerOp::ListConcat { lhs, rhs } => {
                collect_checked_in_vir_expr(lhs, acc);
                collect_checked_in_vir_expr(rhs, acc);
            }
            VirContainerOp::ListLen(a)
            | VirContainerOp::ListIsEmpty(a)
            | VirContainerOp::ListSumInt(a)
            | VirContainerOp::MapLen(a)
            | VirContainerOp::MapIsEmpty(a)
            | VirContainerOp::MapKeys(a)
            | VirContainerOp::MapValues(a) => collect_checked_in_vir_expr(a, acc),
            VirContainerOp::ListGet { list: a, index: b }
            | VirContainerOp::ListContains { list: a, elem: b }
            | VirContainerOp::ListPush { list: a, elem: b }
            | VirContainerOp::MapContains { map: a, key: b }
            | VirContainerOp::MapGet { map: a, key: b }
            | VirContainerOp::MapRemove { map: a, key: b } => {
                collect_checked_in_vir_expr(a, acc);
                collect_checked_in_vir_expr(b, acc);
            }
            VirContainerOp::MapInsert { map, key, val } => {
                collect_checked_in_vir_expr(map, acc);
                collect_checked_in_vir_expr(key, acc);
                collect_checked_in_vir_expr(val, acc);
            }
            VirContainerOp::ListMap {
                list,
                param_ty,
                body,
                ..
            }
            | VirContainerOp::ListFilter {
                list,
                param_ty,
                body,
                ..
            } => {
                collect_checked_in_vir_expr(list, acc);
                collect_checked_in_vir_type(param_ty, acc);
                collect_checked_in_vir_expr(body, acc);
            }
            VirContainerOp::ListFold {
                list,
                init,
                acc_ty,
                elem_ty,
                body,
                ..
            } => {
                collect_checked_in_vir_expr(list, acc);
                collect_checked_in_vir_expr(init, acc);
                collect_checked_in_vir_type(acc_ty, acc);
                collect_checked_in_vir_type(elem_ty, acc);
                collect_checked_in_vir_expr(body, acc);
            }
            VirContainerOp::MapMapValues {
                map,
                key_ty,
                val_ty,
                body,
                ..
            } => {
                collect_checked_in_vir_expr(map, acc);
                collect_checked_in_vir_type(key_ty, acc);
                collect_checked_in_vir_type(val_ty, acc);
                collect_checked_in_vir_expr(body, acc);
            }
        },
        VirExpr::CheckedCheck {
            inner_ty,
            pred_fn,
            expr: inner,
        } => {
            record_checked_pred(acc, pred_fn, inner_ty, true);
            collect_checked_in_vir_type(inner_ty, acc);
            collect_checked_in_vir_expr(inner, acc);
        }
        VirExpr::CheckedFromProved {
            inner_ty,
            pred_fn,
            expr: inner,
        }
        | VirExpr::CheckedValue {
            inner_ty,
            pred_fn,
            expr: inner,
        } => {
            record_checked_pred(acc, pred_fn, inner_ty, false);
            collect_checked_in_vir_type(inner_ty, acc);
            collect_checked_in_vir_expr(inner, acc);
        }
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

// Local names with a double underscore can otherwise capture wrapper bindings,
// stages and expression temporaries. Escape the entire prefix injectively,
// including source names that already look escaped.
fn rust_local_ident(name: &str) -> String {
    if name.starts_with("__") {
        format!("__vouch_user_{name}")
    } else {
        rust_ident(name)
    }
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
        | VirExpr::U32Lit(_)
        | VirExpr::U8Lit(_)
        | VirExpr::I64Lit(_)
        | VirExpr::I128Lit(_)
        | VirExpr::BytesLit(_)
        | VirExpr::Var(_)
        | VirExpr::OldBase(_)
        | VirExpr::OptionNone { .. } => {}
        VirExpr::Unary { expr: inner, .. }
        | VirExpr::IntCast { expr: inner, .. }
        | VirExpr::TupleProj { tuple: inner, .. }
        | VirExpr::OptionSome(inner)
        | VirExpr::FieldAccess { base: inner, .. }
        | VirExpr::Return(inner)
        | VirExpr::CheckedCheck { expr: inner, .. }
        | VirExpr::CheckedFromProved { expr: inner, .. }
        | VirExpr::CheckedValue { expr: inner, .. } => collect_mutated_vars_expr(inner, out),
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
                if (arg.is_inout || arg.pass_mode.is_mut_inout())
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
            VirContainerOp::BytesEmpty => {}
            VirContainerOp::ListConcat { lhs, rhs } | VirContainerOp::BytesEq { lhs, rhs } => {
                collect_mutated_vars_expr(lhs, out);
                collect_mutated_vars_expr(rhs, out);
            }
            VirContainerOp::BytesSlice { bytes, start, end } => {
                collect_mutated_vars_expr(bytes, out);
                collect_mutated_vars_expr(start, out);
                collect_mutated_vars_expr(end, out);
            }
            VirContainerOp::ListLen(e)
            | VirContainerOp::ListIsEmpty(e)
            | VirContainerOp::ListSumInt(e)
            | VirContainerOp::BytesLen(e)
            | VirContainerOp::BytesIsEmpty(e)
            | VirContainerOp::BytesToList(e)
            | VirContainerOp::BytesFromList(e)
            | VirContainerOp::MapLen(e)
            | VirContainerOp::MapIsEmpty(e)
            | VirContainerOp::MapKeys(e)
            | VirContainerOp::MapValues(e) => collect_mutated_vars_expr(e, out),
            VirContainerOp::ListGet { list: a, index: b }
            | VirContainerOp::BytesGet { bytes: a, index: b }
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
        VirStmt::ForBytes { bytes, body, .. } => {
            collect_mutated_vars_expr(bytes, out);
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
        | VirExpr::U32Lit(_)
        | VirExpr::U8Lit(_)
        | VirExpr::I64Lit(_)
        | VirExpr::I128Lit(_)
        | VirExpr::BytesLit(_)
        | VirExpr::OptionNone { .. } => false,
        VirExpr::Var(name) | VirExpr::OldBase(name) => name == var,
        VirExpr::Unary { expr: inner, .. }
        | VirExpr::IntCast { expr: inner, .. }
        | VirExpr::TupleProj { tuple: inner, .. }
        | VirExpr::OptionSome(inner)
        | VirExpr::FieldAccess { base: inner, .. }
        | VirExpr::Return(inner)
        | VirExpr::CheckedCheck { expr: inner, .. }
        | VirExpr::CheckedFromProved { expr: inner, .. }
        | VirExpr::CheckedValue { expr: inner, .. } => expr_mentions_var(inner, var),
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
            VirContainerOp::BytesEmpty => false,
            VirContainerOp::ListConcat { lhs, rhs } | VirContainerOp::BytesEq { lhs, rhs } => {
                expr_mentions_var(lhs, var) || expr_mentions_var(rhs, var)
            }
            VirContainerOp::BytesSlice { bytes, start, end } => {
                expr_mentions_var(bytes, var)
                    || expr_mentions_var(start, var)
                    || expr_mentions_var(end, var)
            }
            VirContainerOp::ListLen(e)
            | VirContainerOp::ListIsEmpty(e)
            | VirContainerOp::ListSumInt(e)
            | VirContainerOp::BytesLen(e)
            | VirContainerOp::BytesIsEmpty(e)
            | VirContainerOp::BytesToList(e)
            | VirContainerOp::BytesFromList(e)
            | VirContainerOp::MapLen(e)
            | VirContainerOp::MapIsEmpty(e)
            | VirContainerOp::MapKeys(e)
            | VirContainerOp::MapValues(e) => expr_mentions_var(e, var),
            VirContainerOp::ListGet { list: a, index: b }
            | VirContainerOp::BytesGet { bytes: a, index: b }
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
        VirStmt::ForBytes { bytes, body, .. } => {
            expr_mentions_var(bytes, var) || body.iter().any(|s| stmt_mentions_var(s, var))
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

    fn build_settle_batch_staged_fn(name: &str, with_rollback: bool) -> VirFn {
        let mut f = build_settle_batch_fn(name, with_rollback);
        f.is_pub = false;
        f.params[0].mode = VirPassMode::DeltaMapMut;
        f
    }

    fn settle_via_spec(ret_binder: &str) -> VirViaSpec {
        VirViaSpec {
            ret_binder: ret_binder.to_string(),
            contract_param_order: vec![0, 1],
            arms: vec![
                vouch_vir::VirViaArmSpec {
                    pattern: VirPattern::EnumVariant {
                        enum_name: "Status".to_string(),
                        variant_name: "Committed".to_string(),
                        payload: None,
                    },
                    guard: None,
                    frame_preserved_params: vec![],
                    exposed_inout_params: vec!["ledger".to_string()],
                    obs_expr: VirExpr::EnumVariant {
                        enum_name: "Outcome".to_string(),
                        variant_name: "Commit".to_string(),
                        payload: Some(Box::new(var("ledger"))),
                    },
                },
                vouch_vir::VirViaArmSpec {
                    pattern: VirPattern::EnumVariant {
                        enum_name: "Status".to_string(),
                        variant_name: "Rejected".to_string(),
                        payload: None,
                    },
                    guard: None,
                    frame_preserved_params: vec!["ledger".to_string()],
                    exposed_inout_params: vec![],
                    obs_expr: VirExpr::EnumVariant {
                        enum_name: "Outcome".to_string(),
                        variant_name: "Reject".to_string(),
                        payload: None,
                    },
                },
            ],
        }
    }

    fn build_settle_witness_fn() -> VirFn {
        VirFn {
            is_pub: true,
            name: "settle_witness_via_model".to_string(),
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
                VirParam {
                    name: "out".to_string(),
                    ty: outcome_ty(),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: VirType::Bool,
            body: VirExpr::Binary {
                op: VirBinOp::Eq,
                operand_ty: outcome_ty(),
                lhs: Box::new(var("out")),
                rhs: Box::new(VirExpr::Call {
                    callee: "settle_model".to_string(),
                    args: vec![
                        VirCallArg::by_ref(var("before")),
                        VirCallArg::by_ref(var("txs")),
                    ],
                }),
            },
        }
    }

    fn build_settle_guarded_module() -> VirModule {
        let base = build_full_test_module();
        let mut fns = base.functions;
        fns.push(build_settle_witness_fn());
        fns.push(build_settle_batch_staged_fn("settle_batch__staged", true));
        fns.push(build_settle_batch_staged_fn(
            "settle_batch_no_rollback__staged",
            false,
        ));
        // `settle_batch_guarded__raw` delegates to `settle_batch_no_rollback__staged`
        fns.push(VirFn {
            is_pub: false,
            name: "settle_batch_guarded__raw".to_string(),
            params: vec![
                VirParam {
                    name: "ledger".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::DeltaMapMut,
                },
                VirParam {
                    name: "txs".to_string(),
                    ty: VirType::List(Box::new(transfer_ty())),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: status_ty(),
            body: VirExpr::Call {
                callee: "settle_batch_no_rollback__staged".to_string(),
                args: vec![
                    VirCallArg::delta_map_mut(var("ledger")),
                    VirCallArg::by_ref(var("txs")),
                ],
            },
        });

        let wrapper = VirWitnessWrapper {
            is_pub: true,
            name: "settle_batch_guarded".to_string(),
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
            raw_fn_name: "settle_batch_guarded__raw".to_string(),
            fallback_fn_name: "settle_batch".to_string(),
            fallback_staged_fn_name: Some("settle_batch__staged".to_string()),
            witness_fn_name: "settle_witness_via_model".to_string(),
            witness_param_modes: vec![VirPassMode::ByRef, VirPassMode::ByRef, VirPassMode::ByRef],
            staged_params: vec![vouch_vir::VirStagedParam {
                param_name: "ledger".to_string(),
                ty: ledger_ty(),
                isolation: VirIsolationMode::DeltaMap,
            }],
            candidate_via: Some(settle_via_spec("status")),
            fallback_via: Some(settle_via_spec("status")),
        };

        VirModule::with_wrappers(base.structs, base.enums, fns, vec![wrapper])
    }

    #[test]
    fn t53_settle_batch_guarded_and_bare_no_rollback_e2e() {
        assert_eq!(vouch_rt::int(0), vouch_rt::Int::from(0));

        let module = build_settle_guarded_module();
        let rust_src = emit_rust(&module);

        assert!(rust_src.starts_with("#![forbid(unsafe_code)]"));
        assert!(!rust_src.contains("HashMap"));
        assert!(rust_src.contains("vouch_rt::DeltaMap::new(&*ledger)"));
        assert!(rust_src.contains("__vouch_stage_ledger.equals_base()"));
        assert!(rust_src.contains("__vouch_stage_ledger.base()"));
        // Verify Status::Rejected branch never materializes `to_btree_map()`
        let rejected_pos = rust_src
            .find("Status::Rejected =>")
            .expect("Status::Rejected arm in wrapper");
        let rejected_slice = &rust_src[rejected_pos..rejected_pos + 220];
        assert!(rejected_slice.contains("equals_base()"));
        assert!(rejected_slice.contains("Outcome::Reject"));
        assert!(!rejected_slice.contains("to_btree_map"));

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
    Transfer { from, to, amount: int(amount) }
}

fn main() {
    // DEC-001: Committed -> CandidateAccepted, ledger updated
    let dec1_txs = vec![tx(2, 3, 1), tx(1, 2, 1)];
    let mut l1 = mk_ledger(&[(1, 1), (2, 0), (3, 0)]);
    let expected1 = mk_ledger(&[(1, 0), (2, 0), (3, 1)]);
    let mut obs = RecordingObserver::new();
    let st1 = settle_batch_guarded_with_observer(&mut l1, &dec1_txs, &mut obs);
    assert_eq!(st1, Status::Committed);
    assert_eq!(l1, expected1);
    assert_eq!(
        obs.events(),
        &[WitnessEvent::CandidateAccepted {
            candidate: "settle_batch_guarded",
            touched_keys: 3,
        }]
    );

    // DEC-002: Committed -> CandidateAccepted, ledger stays {1:0, 2:0}
    let dec2_txs = vec![tx(1, 2, 1), tx(2, 1, 1)];
    let mut l2 = mk_ledger(&[(1, 0), (2, 0)]);
    obs.clear();
    let st2 = settle_batch_guarded_with_observer(&mut l2, &dec2_txs, &mut obs);
    assert_eq!(st2, Status::Committed);
    assert_eq!(l2, mk_ledger(&[(1, 0), (2, 0)]));
    assert_eq!(
        obs.events(),
        &[WitnessEvent::CandidateAccepted {
            candidate: "settle_batch_guarded",
            touched_keys: 2,
        }]
    );

    // DEC-003: Candidate leaves dirty overlay on Rejected -> AdapterOkFailed + FallbackSucceeded,
    // original caller ledger is NEVER mutated!
    let dec3_txs = vec![tx(1, 2, 1), tx(1, 1, 1)];
    let dec3_init = mk_ledger(&[(1, 1), (2, 0)]);
    let mut l3 = dec3_init.clone();
    obs.clear();
    let res3 = settle_batch_guarded_checked(&mut l3, &dec3_txs, &mut obs);
    assert_eq!(res3, Ok(Status::Rejected));
    assert_eq!(l3, dec3_init);
    assert_eq!(
        obs.events(),
        &[
            WitnessEvent::CandidateFailed {
                candidate: "settle_batch_guarded",
                reason: WitnessFailureReason::AdapterOkFailed,
                touched_keys: 2,
            },
            WitnessEvent::FallbackSucceeded {
                candidate: "settle_batch_guarded",
                fallback: "settle_batch",
                touched_keys: 2,
            },
        ]
    );

    // Default NoopObserver wrapper also succeeds cleanly on DEC-003
    let mut l3_noop = dec3_init.clone();
    assert_eq!(settle_batch_guarded(&mut l3_noop, &dec3_txs), Status::Rejected);
    assert_eq!(l3_noop, dec3_init);

    // Unwrapped `settle_batch_no_rollback` STILL reproduces dirty ledger faithfully on DEC-003!
    let mut l3_dirty = dec3_init.clone();
    assert_eq!(settle_batch_no_rollback(&mut l3_dirty, &dec3_txs), Status::Rejected);
    assert_eq!(l3_dirty, mk_ledger(&[(1, 0), (2, 1)]));

    println!("T53_PASSED");
}
"#;

        let run = compile_and_run_rust_harness(&rust_src, harness)
            .unwrap_or_else(|e| panic!("T53 failed:\n{e}\n--- Source ---\n{rust_src}"));
        assert_eq!(run.exit_code, 0, "stderr:\n{}", run.stderr);
        assert!(run.stdout.contains("T53_PASSED"));
    }

    #[test]
    fn t54_double_failure_leaves_caller_state_untouched_e2e() {
        assert_eq!(vouch_rt::int(0), vouch_rt::Int::from(0));

        let mut base = build_settle_guarded_module();

        // Double-failure A: BOTH candidate AND fallback fail `AdapterOk` (both forget rollback!)
        base.functions.push(VirFn {
            is_pub: false,
            name: "double_adapter_fail__raw".to_string(),
            params: vec![
                VirParam {
                    name: "ledger".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::DeltaMapMut,
                },
                VirParam {
                    name: "txs".to_string(),
                    ty: VirType::List(Box::new(transfer_ty())),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: status_ty(),
            body: VirExpr::Call {
                callee: "settle_batch_no_rollback__staged".to_string(),
                args: vec![
                    VirCallArg::delta_map_mut(var("ledger")),
                    VirCallArg::by_ref(var("txs")),
                ],
            },
        });
        base.wrappers.push(VirWitnessWrapper {
            is_pub: true,
            name: "double_adapter_fail".to_string(),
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
            raw_fn_name: "double_adapter_fail__raw".to_string(),
            fallback_fn_name: "settle_batch_no_rollback".to_string(),
            fallback_staged_fn_name: Some("settle_batch_no_rollback__staged".to_string()),
            witness_fn_name: "settle_witness_via_model".to_string(),
            witness_param_modes: vec![VirPassMode::ByRef, VirPassMode::ByRef, VirPassMode::ByRef],
            staged_params: vec![vouch_vir::VirStagedParam {
                param_name: "ledger".to_string(),
                ty: ledger_ty(),
                isolation: VirIsolationMode::DeltaMap,
            }],
            candidate_via: Some(settle_via_spec("status")),
            fallback_via: Some(settle_via_spec("status")),
        });

        // Double-failure B: BOTH candidate AND fallback pass `AdapterOk` (Committed)
        // but corrupt account 1 to 999 -> rejected by `witness` (`WitnessRejected`)!
        let bad_commit_body = VirExpr::Block {
            stmts: vec![VirStmt::MapSet {
                target: "ledger".to_string(),
                key: VirExpr::U64Lit(1),
                val: VirExpr::IntLit("999".to_string()),
            }],
            tail: Some(Box::new(status_lit("Committed"))),
        };
        base.functions.push(VirFn {
            is_pub: false,
            name: "bad_commit_fb__staged".to_string(),
            params: vec![
                VirParam {
                    name: "ledger".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::DeltaMapMut,
                },
                VirParam {
                    name: "txs".to_string(),
                    ty: VirType::List(Box::new(transfer_ty())),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: status_ty(),
            body: bad_commit_body.clone(),
        });
        base.functions.push(VirFn {
            is_pub: false,
            name: "double_witness_fail__raw".to_string(),
            params: vec![
                VirParam {
                    name: "ledger".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::DeltaMapMut,
                },
                VirParam {
                    name: "txs".to_string(),
                    ty: VirType::List(Box::new(transfer_ty())),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: status_ty(),
            body: bad_commit_body,
        });
        base.wrappers.push(VirWitnessWrapper {
            is_pub: true,
            name: "double_witness_fail".to_string(),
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
            raw_fn_name: "double_witness_fail__raw".to_string(),
            fallback_fn_name: "bad_commit_fb".to_string(),
            fallback_staged_fn_name: Some("bad_commit_fb__staged".to_string()),
            witness_fn_name: "settle_witness_via_model".to_string(),
            witness_param_modes: vec![VirPassMode::ByRef, VirPassMode::ByRef, VirPassMode::ByRef],
            staged_params: vec![vouch_vir::VirStagedParam {
                param_name: "ledger".to_string(),
                ty: ledger_ty(),
                isolation: VirIsolationMode::DeltaMap,
            }],
            candidate_via: Some(settle_via_spec("status")),
            fallback_via: Some(settle_via_spec("status")),
        });

        let rust_src = emit_rust(&base);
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
    Transfer { from, to, amount: int(amount) }
}

fn main() {
    let dec3_txs = vec![tx(1, 2, 1), tx(1, 1, 1)];
    let init = mk_ledger(&[(1, 1), (2, 0)]);

    // Case A: double AdapterOkFailed
    let mut l_a = init.clone();
    let mut obs = RecordingObserver::new();
    let res_a = double_adapter_fail_checked(&mut l_a, &dec3_txs, &mut obs);
    assert_eq!(
        res_a,
        Err(WitnessRuntimeError::new(
            "double_adapter_fail",
            "settle_batch_no_rollback",
            WitnessFailureReason::AdapterOkFailed,
        ))
    );
    assert_eq!(l_a, init, "caller ledger must remain byte-for-byte unchanged on double AdapterOkFailed");
    assert_eq!(
        obs.events(),
        &[
            WitnessEvent::CandidateFailed {
                candidate: "double_adapter_fail",
                reason: WitnessFailureReason::AdapterOkFailed,
                touched_keys: 2,
            },
            WitnessEvent::FallbackFailed {
                candidate: "double_adapter_fail",
                fallback: "settle_batch_no_rollback",
                reason: WitnessFailureReason::AdapterOkFailed,
            },
        ]
    );

    // Non-checked wrapper panics explicitly and still leaves ledger untouched
    let mut l_panic = init.clone();
    let panic_res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        let _ = double_adapter_fail(&mut l_panic, &dec3_txs);
    }));
    assert!(panic_res.is_err());
    assert_eq!(l_panic, init);

    // Case B: double WitnessRejected
    let dec1_txs = vec![tx(1, 2, 1)];
    let mut l_b = init.clone();
    obs.clear();
    let res_b = double_witness_fail_checked(&mut l_b, &dec1_txs, &mut obs);
    assert_eq!(
        res_b,
        Err(WitnessRuntimeError::new(
            "double_witness_fail",
            "bad_commit_fb",
            WitnessFailureReason::WitnessRejected,
        ))
    );
    assert_eq!(l_b, init, "caller ledger must remain byte-for-byte unchanged on double WitnessRejected");
    assert_eq!(
        obs.events(),
        &[
            WitnessEvent::CandidateFailed {
                candidate: "double_witness_fail",
                reason: WitnessFailureReason::WitnessRejected,
                touched_keys: 1,
            },
            WitnessEvent::FallbackFailed {
                candidate: "double_witness_fail",
                fallback: "bad_commit_fb",
                reason: WitnessFailureReason::WitnessRejected,
            },
        ]
    );

    println!("T54_PASSED");
}
"#;

        let run = compile_and_run_rust_harness(&rust_src, harness)
            .unwrap_or_else(|e| panic!("T54 failed:\n{e}\n--- Source ---\n{rust_src}"));
        assert_eq!(run.exit_code, 0, "stderr:\n{}", run.stderr);
        assert!(run.stdout.contains("T54_PASSED"));
    }

    #[test]
    fn t56_plan_buggy_overdraft_nondet_wrapper_e2e() {
        assert_eq!(vouch_rt::int(0), vouch_rt::Int::from(0));

        let tx_list_ty = VirType::List(Box::new(transfer_ty()));

        let mk_tx = |from: u64, to: u64, amt: &str| VirExpr::StructLit {
            struct_name: "Transfer".to_string(),
            fields: vec![
                ("from".to_string(), VirExpr::U64Lit(from)),
                ("to".to_string(), VirExpr::U64Lit(to)),
                ("amount".to_string(), VirExpr::IntLit(amt.to_string())),
            ],
        };

        // `executes_to(before: Ledger, target: Ledger, steps: List<Transfer>) -> bool`
        let executes_to_fn = VirFn {
            is_pub: true,
            name: "executes_to".to_string(),
            params: vec![
                VirParam {
                    name: "before".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::ByRef,
                },
                VirParam {
                    name: "target".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::ByRef,
                },
                VirParam {
                    name: "steps".to_string(),
                    ty: tx_list_ty.clone(),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: VirType::Bool,
            body: VirExpr::Block {
                stmts: vec![
                    VirStmt::Let {
                        name: "cur".to_string(),
                        mutable: true,
                        ty: ledger_ty(),
                        value: var("before"),
                    },
                    VirStmt::ForList {
                        elem_pat: VirPattern::Bind("t".to_string()),
                        list: var("steps"),
                        body: vec![
                            VirStmt::Expr(VirExpr::If {
                                cond: Box::new(VirExpr::Binary {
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
                                then_branch: Box::new(VirExpr::Return(Box::new(VirExpr::BoolLit(
                                    false,
                                )))),
                                else_branch: None,
                            }),
                            VirStmt::Expr(VirExpr::Match {
                                scrutinee: Box::new(VirExpr::TupleLit(vec![
                                    VirExpr::ContainerOp(VirContainerOp::MapGet {
                                        map: Box::new(var("cur")),
                                        key: Box::new(field(var("t"), "from")),
                                    }),
                                    VirExpr::ContainerOp(VirContainerOp::MapGet {
                                        map: Box::new(var("cur")),
                                        key: Box::new(field(var("t"), "to")),
                                    }),
                                ])),
                                arms: vec![
                                    VirMatchArm {
                                        pattern: VirPattern::Tuple(vec![
                                            VirPattern::OptionSome(Box::new(VirPattern::Bind(
                                                "avail".to_string(),
                                            ))),
                                            VirPattern::OptionSome(Box::new(VirPattern::Bind(
                                                "recv".to_string(),
                                            ))),
                                        ]),
                                        guard: Some(VirExpr::Binary {
                                            op: VirBinOp::Ge,
                                            operand_ty: VirType::big_int(),
                                            lhs: Box::new(var("avail")),
                                            rhs: Box::new(field(var("t"), "amount")),
                                        }),
                                        body: VirExpr::Block {
                                            stmts: vec![
                                                VirStmt::MapSet {
                                                    target: "cur".to_string(),
                                                    key: field(var("t"), "from"),
                                                    val: VirExpr::Binary {
                                                        op: VirBinOp::Sub,
                                                        operand_ty: VirType::big_int(),
                                                        lhs: Box::new(var("avail")),
                                                        rhs: Box::new(field(var("t"), "amount")),
                                                    },
                                                },
                                                VirStmt::MapSet {
                                                    target: "cur".to_string(),
                                                    key: field(var("t"), "to"),
                                                    val: VirExpr::Binary {
                                                        op: VirBinOp::Add,
                                                        operand_ty: VirType::big_int(),
                                                        lhs: Box::new(var("recv")),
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
                                        body: VirExpr::Return(Box::new(VirExpr::BoolLit(false))),
                                    },
                                ],
                            }),
                        ],
                    },
                ],
                tail: Some(Box::new(VirExpr::Binary {
                    op: VirBinOp::Eq,
                    operand_ty: ledger_ty(),
                    lhs: Box::new(var("cur")),
                    rhs: Box::new(var("target")),
                })),
            },
        };

        // `plan_canonical(before: Ledger, target: Ledger) -> List<Transfer>`
        let plan_canonical_fn = VirFn {
            is_pub: true,
            name: "plan_canonical".to_string(),
            params: vec![
                VirParam {
                    name: "before".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::ByRef,
                },
                VirParam {
                    name: "target".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: tx_list_ty.clone(),
            body: VirExpr::Block {
                stmts: vec![
                    VirStmt::Let {
                        name: "cur".to_string(),
                        mutable: true,
                        ty: ledger_ty(),
                        value: var("before"),
                    },
                    VirStmt::Let {
                        name: "steps".to_string(),
                        mutable: true,
                        ty: tx_list_ty.clone(),
                        value: VirExpr::ListLit {
                            elem_ty: transfer_ty(),
                            items: vec![],
                        },
                    },
                    VirStmt::ForList {
                        elem_pat: VirPattern::Bind("p".to_string()),
                        list: VirExpr::ContainerOp(VirContainerOp::MapKeys(Box::new(var(
                            "before",
                        )))),
                        body: vec![VirStmt::ForList {
                            elem_pat: VirPattern::Bind("r".to_string()),
                            list: VirExpr::ContainerOp(VirContainerOp::MapKeys(Box::new(var(
                                "before",
                            )))),
                            body: vec![VirStmt::Expr(VirExpr::Match {
                                scrutinee: Box::new(VirExpr::TupleLit(vec![
                                    VirExpr::ContainerOp(VirContainerOp::MapGet {
                                        map: Box::new(var("cur")),
                                        key: Box::new(var("p")),
                                    }),
                                    VirExpr::ContainerOp(VirContainerOp::MapGet {
                                        map: Box::new(var("target")),
                                        key: Box::new(var("p")),
                                    }),
                                    VirExpr::ContainerOp(VirContainerOp::MapGet {
                                        map: Box::new(var("cur")),
                                        key: Box::new(var("r")),
                                    }),
                                    VirExpr::ContainerOp(VirContainerOp::MapGet {
                                        map: Box::new(var("target")),
                                        key: Box::new(var("r")),
                                    }),
                                ])),
                                arms: vec![
                                    VirMatchArm {
                                        pattern: VirPattern::Tuple(vec![
                                            VirPattern::OptionSome(Box::new(VirPattern::Bind(
                                                "cp".to_string(),
                                            ))),
                                            VirPattern::OptionSome(Box::new(VirPattern::Bind(
                                                "tp".to_string(),
                                            ))),
                                            VirPattern::OptionSome(Box::new(VirPattern::Bind(
                                                "cr".to_string(),
                                            ))),
                                            VirPattern::OptionSome(Box::new(VirPattern::Bind(
                                                "tr".to_string(),
                                            ))),
                                        ]),
                                        guard: Some(VirExpr::Binary {
                                            op: VirBinOp::And,
                                            operand_ty: VirType::Bool,
                                            lhs: Box::new(VirExpr::Binary {
                                                op: VirBinOp::Gt,
                                                operand_ty: VirType::big_int(),
                                                lhs: Box::new(var("cp")),
                                                rhs: Box::new(var("tp")),
                                            }),
                                            rhs: Box::new(VirExpr::Binary {
                                                op: VirBinOp::Lt,
                                                operand_ty: VirType::big_int(),
                                                lhs: Box::new(var("cr")),
                                                rhs: Box::new(var("tr")),
                                            }),
                                        }),
                                        body: VirExpr::Block {
                                            stmts: vec![
                                                VirStmt::Let {
                                                    name: "surplus".to_string(),
                                                    mutable: false,
                                                    ty: VirType::big_int(),
                                                    value: VirExpr::Binary {
                                                        op: VirBinOp::Sub,
                                                        operand_ty: VirType::big_int(),
                                                        lhs: Box::new(var("cp")),
                                                        rhs: Box::new(var("tp")),
                                                    },
                                                },
                                                VirStmt::Let {
                                                    name: "deficit".to_string(),
                                                    mutable: false,
                                                    ty: VirType::big_int(),
                                                    value: VirExpr::Binary {
                                                        op: VirBinOp::Sub,
                                                        operand_ty: VirType::big_int(),
                                                        lhs: Box::new(var("tr")),
                                                        rhs: Box::new(var("cr")),
                                                    },
                                                },
                                                VirStmt::Let {
                                                    name: "amt".to_string(),
                                                    mutable: false,
                                                    ty: VirType::big_int(),
                                                    value: VirExpr::If {
                                                        cond: Box::new(VirExpr::Binary {
                                                            op: VirBinOp::Le,
                                                            operand_ty: VirType::big_int(),
                                                            lhs: Box::new(var("surplus")),
                                                            rhs: Box::new(var("deficit")),
                                                        }),
                                                        then_branch: Box::new(var("surplus")),
                                                        else_branch: Some(Box::new(var("deficit"))),
                                                    },
                                                },
                                                VirStmt::MapSet {
                                                    target: "cur".to_string(),
                                                    key: var("p"),
                                                    val: VirExpr::Binary {
                                                        op: VirBinOp::Sub,
                                                        operand_ty: VirType::big_int(),
                                                        lhs: Box::new(var("cp")),
                                                        rhs: Box::new(var("amt")),
                                                    },
                                                },
                                                VirStmt::MapSet {
                                                    target: "cur".to_string(),
                                                    key: var("r"),
                                                    val: VirExpr::Binary {
                                                        op: VirBinOp::Add,
                                                        operand_ty: VirType::big_int(),
                                                        lhs: Box::new(var("cr")),
                                                        rhs: Box::new(var("amt")),
                                                    },
                                                },
                                                VirStmt::ListPush {
                                                    target: "steps".to_string(),
                                                    elem: VirExpr::StructLit {
                                                        struct_name: "Transfer".to_string(),
                                                        fields: vec![
                                                            ("from".to_string(), var("p")),
                                                            ("to".to_string(), var("r")),
                                                            ("amount".to_string(), var("amt")),
                                                        ],
                                                    },
                                                },
                                            ],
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
                        }],
                    },
                ],
                tail: Some(Box::new(var("steps"))),
            },
        };

        // `plan_buggy_overdraft__raw`: returns `[]` if before == target, else returns an
        // overdrafting plan `[1->3: 80, 1->4: 21, 2->4: 49, 2->1: 1]` (step 2 overdrafts account 1!).
        let plan_buggy_raw = VirFn {
            is_pub: false,
            name: "plan_buggy_overdraft__raw".to_string(),
            params: vec![
                VirParam {
                    name: "before".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::ByRef,
                },
                VirParam {
                    name: "target".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: tx_list_ty.clone(),
            body: VirExpr::If {
                cond: Box::new(VirExpr::Binary {
                    op: VirBinOp::Eq,
                    operand_ty: ledger_ty(),
                    lhs: Box::new(var("before")),
                    rhs: Box::new(var("target")),
                }),
                then_branch: Box::new(VirExpr::ListLit {
                    elem_ty: transfer_ty(),
                    items: vec![],
                }),
                else_branch: Some(Box::new(VirExpr::ListLit {
                    elem_ty: transfer_ty(),
                    items: vec![
                        mk_tx(1, 3, "80"),
                        mk_tx(1, 4, "21"),
                        mk_tx(2, 4, "49"),
                        mk_tx(2, 1, "1"),
                    ],
                })),
            },
        };

        let wrapper = VirWitnessWrapper {
            is_pub: true,
            name: "plan_buggy_overdraft".to_string(),
            params: vec![
                VirParam {
                    name: "before".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::ByRef,
                },
                VirParam {
                    name: "target".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: tx_list_ty,
            raw_fn_name: "plan_buggy_overdraft__raw".to_string(),
            fallback_fn_name: "plan_canonical".to_string(),
            fallback_staged_fn_name: None,
            witness_fn_name: "executes_to".to_string(),
            witness_param_modes: vec![VirPassMode::ByRef, VirPassMode::ByRef, VirPassMode::ByRef],
            staged_params: vec![],
            candidate_via: None,
            fallback_via: None,
        };

        let module = VirModule::with_wrappers(
            vec![VirStructDecl {
                is_pub: true,
                name: "Transfer".to_string(),
                fields: vec![
                    ("from".to_string(), VirType::u64()),
                    ("to".to_string(), VirType::u64()),
                    ("amount".to_string(), VirType::big_int()),
                ],
            }],
            vec![],
            vec![executes_to_fn, plan_canonical_fn, plan_buggy_raw],
            vec![wrapper],
        );

        let rust_src = emit_rust(&module);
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

fn main() {
    let before = mk_ledger(&[(1, 100), (2, 50), (3, 0), (4, 0)]);
    let target = mk_ledger(&[(1, 0), (2, 0), (3, 80), (4, 70)]);
    let mut obs = RecordingObserver::new();

    // Overdraft caught by `executes_to`, falls back to `plan_canonical`, re-verified!
    let plan = plan_buggy_overdraft_with_observer(&before, &target, &mut obs);
    assert!(executes_to(&before, &target, &plan));
    assert_eq!(plan, plan_canonical(&before, &target));
    assert_eq!(plan.len(), 3);
    assert_eq!(
        obs.events(),
        &[
            WitnessEvent::CandidateFailed {
                candidate: "plan_buggy_overdraft",
                reason: WitnessFailureReason::WitnessRejected,
                touched_keys: 0,
            },
            WitnessEvent::FallbackSucceeded {
                candidate: "plan_buggy_overdraft",
                fallback: "plan_canonical",
                touched_keys: 0,
            },
        ]
    );

    // Trivial case accepted directly by candidate
    let same = mk_ledger(&[(1, 50), (2, 50)]);
    obs.clear();
    let empty_plan = plan_buggy_overdraft_checked(&same, &same, &mut obs).unwrap();
    assert!(empty_plan.is_empty());
    assert!(executes_to(&same, &same, &empty_plan));
    assert_eq!(
        obs.events(),
        &[WitnessEvent::CandidateAccepted {
            candidate: "plan_buggy_overdraft",
            touched_keys: 0,
        }]
    );

    println!("T56_PASSED");
}
"#;

        let run = compile_and_run_rust_harness(&rust_src, harness)
            .unwrap_or_else(|e| panic!("T56 failed:\n{e}\n--- Source ---\n{rust_src}"));
        assert_eq!(run.exit_code, 0, "stderr:\n{}", run.stderr);
        assert!(run.stdout.contains("T56_PASSED"));
    }

    #[test]
    fn scale_test_settle_batch_guarded_10000_accounts_10_transfers() {
        assert_eq!(vouch_rt::int(0), vouch_rt::Int::from(0));

        let module = build_settle_guarded_module();
        let rust_src = emit_rust(&module);

        let harness = r#"
#![forbid(unsafe_code)]

use vouch_gen::*;
use vouch_rt::*;

fn tx(from: u64, to: u64, amount: i64) -> Transfer {
    Transfer { from, to, amount: int(amount) }
}

fn main() {
    let mut base = BTreeMap::new();
    for id in 1u64..=10_000u64 {
        base.insert(id, int(1000));
    }

    // 1. Commit path: 10 valid transfers touching 20 distinct accounts out of 10,000
    let mut commit_txs = Vec::new();
    for i in 0u64..10u64 {
        commit_txs.push(tx(1 + i * 2, 2 + i * 2, 25));
    }
    let mut l_commit = base.clone();
    let mut obs = RecordingObserver::new();
    let res = settle_batch_guarded_checked(&mut l_commit, &commit_txs, &mut obs);
    assert_eq!(res, Ok(Status::Committed));
    assert_eq!(obs.events().len(), 1);
    match &obs.events()[0] {
        WitnessEvent::CandidateAccepted { candidate, touched_keys } => {
            assert_eq!(*candidate, "settle_batch_guarded");
            assert!(*touched_keys <= 20, "expected touched_keys <= 20, got {touched_keys}");
            assert_eq!(*touched_keys, 20);
        }
        other => panic!("expected CandidateAccepted, got {other:?}"),
    }
    for i in 0u64..10u64 {
        assert_eq!(l_commit.get(&(1 + i * 2)), Some(&int(975)));
        assert_eq!(l_commit.get(&(2 + i * 2)), Some(&int(1025)));
    }
    assert_eq!(l_commit.get(&5000), Some(&int(1000)));
    assert_eq!(l_commit.len(), 10_000);

    // 2. DEC-003 reject path: 9 valid transfers + 1 invalid self-transfer on N = 10,000
    let mut reject_txs = Vec::new();
    for i in 0u64..9u64 {
        reject_txs.push(tx(100 + i * 2, 101 + i * 2, 10));
    }
    reject_txs.push(tx(100, 100, 1));
    let mut l_reject = base.clone();
    obs.clear();
    let res_rej = settle_batch_guarded_checked(&mut l_reject, &reject_txs, &mut obs);
    assert_eq!(res_rej, Ok(Status::Rejected));
    assert_eq!(l_reject, base, "10,000-account ledger must be completely untouched on reject");
    assert_eq!(obs.events().len(), 2);
    match (&obs.events()[0], &obs.events()[1]) {
        (
            WitnessEvent::CandidateFailed {
                candidate,
                reason: WitnessFailureReason::AdapterOkFailed,
                touched_keys: cand_touched,
            },
            WitnessEvent::FallbackSucceeded {
                candidate: fb_cand,
                fallback,
                touched_keys: fb_touched,
            },
        ) => {
            assert_eq!(*candidate, "settle_batch_guarded");
            assert_eq!(*fb_cand, "settle_batch_guarded");
            assert_eq!(*fallback, "settle_batch");
            assert!(*cand_touched <= 20, "expected cand_touched <= 20, got {cand_touched}");
            assert!(*fb_touched <= 20, "expected fb_touched <= 20, got {fb_touched}");
        }
        other => panic!("unexpected events: {other:?}"),
    }

    println!("SCALE_TEST_PASSED");
}
"#;

        let run = compile_and_run_rust_harness(&rust_src, harness)
            .unwrap_or_else(|e| panic!("scale test failed:\n{e}\n--- Source ---\n{rust_src}"));
        assert_eq!(run.exit_code, 0, "stderr:\n{}", run.stderr);
        assert!(run.stdout.contains("SCALE_TEST_PASSED"));
    }

    #[test]
    fn cow_stage_reordered_params_and_old_base_guard_e2e() {
        assert_eq!(vouch_rt::int(0), vouch_rt::Int::from(0));

        // Exercises:
        // - `CowStage` (`inout xs: List<Int>`) + `DeltaMap` (`inout m: Ledger`) together
        // - Reordered `contract_param_order: [1, 0]` (`witness(m, xs, obs)`)
        // - Explicit `OldBase` guard (`xs == old(xs)`) optimized to `equals_base()`
        // - Partial commit: arm 1 commits `m` (Exposed) and preserves `xs` (PreservedByFrame)
        // - Whole-map `Assign` on `DeltaMapMut` and `ListPush` + `Assign` on `CowStageMut`
        let int_list_ty = VirType::List(Box::new(VirType::big_int()));
        let obs_ty = VirType::Option(Box::new(ledger_ty()));

        let witness_fn = VirFn {
            is_pub: true,
            name: "check_update".to_string(),
            params: vec![
                VirParam {
                    name: "m".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::ByRef,
                },
                VirParam {
                    name: "xs".to_string(),
                    ty: int_list_ty.clone(),
                    mode: VirPassMode::ByRef,
                },
                VirParam {
                    name: "obs".to_string(),
                    ty: obs_ty.clone(),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: VirType::Bool,
            body: VirExpr::Match {
                scrutinee: Box::new(var("obs")),
                arms: vec![
                    VirMatchArm {
                        pattern: VirPattern::OptionSome(Box::new(VirPattern::Bind(
                            "after".to_string(),
                        ))),
                        guard: None,
                        body: VirExpr::Binary {
                            op: VirBinOp::Eq,
                            operand_ty: VirType::Option(Box::new(VirType::big_int())),
                            lhs: Box::new(VirExpr::ContainerOp(VirContainerOp::MapGet {
                                map: Box::new(var("after")),
                                key: Box::new(VirExpr::U64Lit(1)),
                            })),
                            rhs: Box::new(VirExpr::OptionSome(Box::new(VirExpr::ContainerOp(
                                VirContainerOp::ListSumInt(Box::new(var("xs"))),
                            )))),
                        },
                    },
                    VirMatchArm {
                        pattern: VirPattern::OptionNone,
                        guard: None,
                        body: VirExpr::ContainerOp(VirContainerOp::MapIsEmpty(Box::new(var("m")))),
                    },
                ],
            },
        };

        // Buggy candidate mutates `xs` via `ListPush` even though `xs` is `PreservedByFrame`!
        let cand_raw = VirFn {
            is_pub: false,
            name: "update_guarded__raw".to_string(),
            params: vec![
                VirParam {
                    name: "xs".to_string(),
                    ty: int_list_ty.clone(),
                    mode: VirPassMode::CowStageMut,
                },
                VirParam {
                    name: "m".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::DeltaMapMut,
                },
            ],
            ret_ty: VirType::Bool,
            body: VirExpr::Block {
                stmts: vec![
                    VirStmt::ListPush {
                        target: "xs".to_string(),
                        elem: VirExpr::IntLit("999".to_string()),
                    },
                    VirStmt::MapSet {
                        target: "m".to_string(),
                        key: VirExpr::U64Lit(1),
                        val: VirExpr::ContainerOp(VirContainerOp::ListSumInt(Box::new(var("xs")))),
                    },
                ],
                tail: Some(Box::new(VirExpr::BoolLit(true))),
            },
        };

        // Clean fallback does NOT mutate `xs`, sets `m[1] = xs.sum()` (or assigns empty map if empty)
        let fb_staged = VirFn {
            is_pub: false,
            name: "update_clean__staged".to_string(),
            params: vec![
                VirParam {
                    name: "xs".to_string(),
                    ty: int_list_ty.clone(),
                    mode: VirPassMode::CowStageMut,
                },
                VirParam {
                    name: "m".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::DeltaMapMut,
                },
            ],
            ret_ty: VirType::Bool,
            body: VirExpr::If {
                cond: Box::new(VirExpr::ContainerOp(VirContainerOp::MapIsEmpty(Box::new(
                    var("m"),
                )))),
                then_branch: Box::new(VirExpr::BoolLit(false)),
                else_branch: Some(Box::new(VirExpr::Block {
                    stmts: vec![VirStmt::MapSet {
                        target: "m".to_string(),
                        key: VirExpr::U64Lit(1),
                        val: VirExpr::ContainerOp(VirContainerOp::ListSumInt(Box::new(var("xs")))),
                    }],
                    tail: Some(Box::new(VirExpr::BoolLit(true))),
                })),
            },
        };

        let via_spec = VirViaSpec {
            ret_binder: "ok".to_string(),
            contract_param_order: vec![1, 0],
            arms: vec![
                vouch_vir::VirViaArmSpec {
                    pattern: VirPattern::BoolLit(true),
                    guard: Some(VirExpr::Binary {
                        op: VirBinOp::Eq,
                        operand_ty: int_list_ty.clone(),
                        lhs: Box::new(var("xs")),
                        rhs: Box::new(VirExpr::OldBase("xs".to_string())),
                    }),
                    frame_preserved_params: vec!["xs".to_string()],
                    exposed_inout_params: vec!["m".to_string()],
                    obs_expr: VirExpr::OptionSome(Box::new(var("m"))),
                },
                vouch_vir::VirViaArmSpec {
                    pattern: VirPattern::BoolLit(false),
                    guard: None,
                    frame_preserved_params: vec!["xs".to_string(), "m".to_string()],
                    exposed_inout_params: vec![],
                    obs_expr: VirExpr::OptionNone {
                        elem_ty: ledger_ty(),
                    },
                },
            ],
        };

        let wrapper = VirWitnessWrapper {
            is_pub: true,
            name: "update_guarded".to_string(),
            params: vec![
                VirParam {
                    name: "xs".to_string(),
                    ty: int_list_ty,
                    mode: VirPassMode::InOutMut,
                },
                VirParam {
                    name: "m".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::InOutMut,
                },
            ],
            ret_ty: VirType::Bool,
            raw_fn_name: "update_guarded__raw".to_string(),
            fallback_fn_name: "update_clean".to_string(),
            fallback_staged_fn_name: Some("update_clean__staged".to_string()),
            witness_fn_name: "check_update".to_string(),
            witness_param_modes: vec![VirPassMode::ByRef, VirPassMode::ByRef, VirPassMode::ByRef],
            staged_params: vec![
                vouch_vir::VirStagedParam {
                    param_name: "xs".to_string(),
                    ty: VirType::List(Box::new(VirType::big_int())),
                    isolation: VirIsolationMode::CowStage,
                },
                vouch_vir::VirStagedParam {
                    param_name: "m".to_string(),
                    ty: ledger_ty(),
                    isolation: VirIsolationMode::DeltaMap,
                },
            ],
            candidate_via: Some(via_spec.clone()),
            fallback_via: Some(via_spec),
        };

        let module = VirModule::with_wrappers(
            vec![],
            vec![],
            vec![witness_fn, cand_raw, fb_staged],
            vec![wrapper],
        );

        let rust_src = emit_rust(&module);
        assert!(rust_src.contains("vouch_rt::CowStage::new(&*xs)"));
        assert!(rust_src.contains("vouch_rt::DeltaMap::new(&*m)"));
        assert!(rust_src.contains("__vouch_stage_xs.equals_base()"));

        let harness = r#"
#![forbid(unsafe_code)]

use vouch_gen::*;
use vouch_rt::*;

fn main() {
    let mut xs = vec![int(10), int(20), int(12)];
    let mut m = BTreeMap::new();
    m.insert(1u64, int(0));
    let mut obs = RecordingObserver::new();

    let ok = update_guarded_with_observer(&mut xs, &mut m, &mut obs);
    assert!(ok);
    assert_eq!(xs, vec![int(10), int(20), int(12)], "xs must not be mutated");
    assert_eq!(m.get(&1), Some(&int(42)), "m must commit fallback update");
    assert_eq!(
        obs.events(),
        &[
            WitnessEvent::CandidateFailed {
                candidate: "update_guarded",
                reason: WitnessFailureReason::AdapterOkFailed,
                touched_keys: 2, // 1 CowStage modified + 1 DeltaMap touched key
            },
            WitnessEvent::FallbackSucceeded {
                candidate: "update_guarded",
                fallback: "update_clean",
                touched_keys: 1, // 0 CowStage modified + 1 DeltaMap touched key
            },
        ]
    );

    println!("COW_STAGE_PASSED");
}
"#;

        let run = compile_and_run_rust_harness(&rust_src, harness)
            .unwrap_or_else(|e| panic!("CowStage test failed:\n{e}\n--- Source ---\n{rust_src}"));
        assert_eq!(run.exit_code, 0, "stderr:\n{}", run.stderr);
        assert!(run.stdout.contains("COW_STAGE_PASSED"));
    }

    #[test]
    fn staged_delta_map_all_ops_and_cow_scalar_e2e() {
        assert_eq!(vouch_rt::int(0), vouch_rt::Int::from(0));

        // Exercises every remaining staged op:
        // - `DeltaMapMut`: `MapSet`, `MapRemove` stmt, whole-map `Assign`, `ForMap`,
        //   `MapLen`, `MapIsEmpty`, `MapContains`, `MapGet`, `MapInsert`/`MapRemove` exprs,
        //   `MapKeys`, `MapValues`, `MapMapValues`, E0502-safe staged helper call
        // - `CowStageMut` on a `Copy` scalar (`u64`) with self-referencing `Assign`
        // - `via` arm with payload pattern binding, `ret_binder` reference, and `OldBase` read
        let res_enum = VirEnumDecl {
            is_pub: true,
            name: "OpRes".to_string(),
            variants: vec![
                ("Applied".to_string(), Some(VirType::big_int())),
                ("Skipped".to_string(), None),
            ],
        };

        let staged_helper = VirFn {
            is_pub: false,
            name: "tag_delta__staged".to_string(),
            params: vec![
                VirParam {
                    name: "m".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::DeltaMapMut,
                },
                VirParam {
                    name: "n".to_string(),
                    ty: VirType::big_int(),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: VirType::Unit,
            body: VirExpr::Block {
                stmts: vec![VirStmt::MapSet {
                    target: "m".to_string(),
                    key: VirExpr::U64Lit(99),
                    val: var("n"),
                }],
                tail: None,
            },
        };

        let witness_fn = VirFn {
            is_pub: true,
            name: "op_witness".to_string(),
            params: vec![
                VirParam {
                    name: "m0".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::ByRef,
                },
                VirParam {
                    name: "c0".to_string(),
                    ty: VirType::u64(),
                    mode: VirPassMode::ByVal,
                },
                VirParam {
                    name: "obs".to_string(),
                    ty: VirType::Tuple(vec![ledger_ty(), VirType::u64(), VirType::big_int()]),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: VirType::Bool,
            body: VirExpr::Binary {
                op: VirBinOp::And,
                operand_ty: VirType::Bool,
                lhs: Box::new(VirExpr::Binary {
                    op: VirBinOp::Eq,
                    operand_ty: VirType::u64(),
                    lhs: Box::new(VirExpr::TupleProj {
                        tuple: Box::new(var("obs")),
                        index: 1,
                    }),
                    rhs: Box::new(VirExpr::Binary {
                        op: VirBinOp::Add,
                        operand_ty: VirType::u64(),
                        lhs: Box::new(var("c0")),
                        rhs: Box::new(VirExpr::U64Lit(1)),
                    }),
                }),
                rhs: Box::new(VirExpr::Binary {
                    op: VirBinOp::Ge,
                    operand_ty: VirType::big_int(),
                    lhs: Box::new(VirExpr::ContainerOp(VirContainerOp::MapLen(Box::new(
                        VirExpr::TupleProj {
                            tuple: Box::new(var("obs")),
                            index: 0,
                        },
                    )))),
                    rhs: Box::new(VirExpr::ContainerOp(VirContainerOp::MapLen(Box::new(var(
                        "m0",
                    ))))),
                }),
            },
        };

        let cand_body = VirExpr::Block {
            stmts: vec![
                // E0502-safe staged helper call passing `m` AND `m.len()`
                VirStmt::Expr(VirExpr::Call {
                    callee: "tag_delta__staged".to_string(),
                    args: vec![
                        VirCallArg::delta_map_mut(var("m")),
                        VirCallArg::by_ref(VirExpr::ContainerOp(VirContainerOp::MapLen(Box::new(
                            var("m"),
                        )))),
                    ],
                }),
                // DeltaMapMapValues + MapInsert + MapRemove exprs + whole-map Assign
                VirStmt::Let {
                    name: "doubled".to_string(),
                    mutable: false,
                    ty: ledger_ty(),
                    value: VirExpr::ContainerOp(VirContainerOp::MapMapValues {
                        map: Box::new(var("m")),
                        key_name: "k".to_string(),
                        key_ty: VirType::u64(),
                        val_name: "v".to_string(),
                        val_ty: VirType::big_int(),
                        body: Box::new(VirExpr::Binary {
                            op: VirBinOp::Mul,
                            operand_ty: VirType::big_int(),
                            lhs: Box::new(var("v")),
                            rhs: Box::new(VirExpr::IntLit("2".to_string())),
                        }),
                    }),
                },
                VirStmt::Assign {
                    target: "m".to_string(),
                    value: var("doubled"),
                },
                VirStmt::MapRemove {
                    target: "m".to_string(),
                    key: VirExpr::U64Lit(99),
                },
                // Exercise MapKeys, MapValues, MapInsert expr, MapRemove expr, ForMap on DeltaMap
                VirStmt::Let {
                    name: "acc".to_string(),
                    mutable: true,
                    ty: VirType::big_int(),
                    value: VirExpr::Binary {
                        op: VirBinOp::Add,
                        operand_ty: VirType::big_int(),
                        lhs: Box::new(VirExpr::ContainerOp(VirContainerOp::ListLen(Box::new(
                            VirExpr::ContainerOp(VirContainerOp::MapKeys(Box::new(var("m")))),
                        )))),
                        rhs: Box::new(VirExpr::ContainerOp(VirContainerOp::ListSumInt(Box::new(
                            VirExpr::ContainerOp(VirContainerOp::MapValues(Box::new(var("m")))),
                        )))),
                    },
                },
                VirStmt::Let {
                    name: "tmp_ins".to_string(),
                    mutable: false,
                    ty: ledger_ty(),
                    value: VirExpr::ContainerOp(VirContainerOp::MapRemove {
                        map: Box::new(VirExpr::ContainerOp(VirContainerOp::MapInsert {
                            map: Box::new(var("m")),
                            key: VirExpr::U64Lit(77).into(),
                            val: VirExpr::IntLit("5".to_string()).into(),
                        })),
                        key: Box::new(VirExpr::U64Lit(77)),
                    }),
                },
                VirStmt::ForMap {
                    key_pat: VirPattern::Wildcard,
                    val_pat: VirPattern::Bind("val".to_string()),
                    map: var("m"),
                    body: vec![VirStmt::Assign {
                        target: "acc".to_string(),
                        value: VirExpr::Binary {
                            op: VirBinOp::Add,
                            operand_ty: VirType::big_int(),
                            lhs: Box::new(var("acc")),
                            rhs: Box::new(var("val")),
                        },
                    }],
                },
                // CowStage scalar self-referencing Assign
                VirStmt::Assign {
                    target: "c".to_string(),
                    value: VirExpr::Binary {
                        op: VirBinOp::Add,
                        operand_ty: VirType::u64(),
                        lhs: Box::new(var("c")),
                        rhs: Box::new(VirExpr::U64Lit(1)),
                    },
                },
            ],
            tail: Some(Box::new(VirExpr::EnumVariant {
                enum_name: "OpRes".to_string(),
                variant_name: "Applied".to_string(),
                payload: Some(Box::new(VirExpr::Binary {
                    op: VirBinOp::Add,
                    operand_ty: VirType::big_int(),
                    lhs: Box::new(var("acc")),
                    rhs: Box::new(VirExpr::ContainerOp(VirContainerOp::MapLen(Box::new(var(
                        "tmp_ins",
                    ))))),
                })),
            })),
        };

        let cand_raw = VirFn {
            is_pub: false,
            name: "run_ops__raw".to_string(),
            params: vec![
                VirParam {
                    name: "m".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::DeltaMapMut,
                },
                VirParam {
                    name: "c".to_string(),
                    ty: VirType::u64(),
                    mode: VirPassMode::CowStageMut,
                },
            ],
            ret_ty: VirType::Enum("OpRes".to_string()),
            body: cand_body.clone(),
        };

        let fb_staged = VirFn {
            is_pub: false,
            name: "run_ops_fb__staged".to_string(),
            params: cand_raw.params.clone(),
            ret_ty: VirType::Enum("OpRes".to_string()),
            body: cand_body,
        };

        let via_spec = VirViaSpec {
            ret_binder: "ret_val".to_string(),
            contract_param_order: vec![0, 1],
            arms: vec![
                vouch_vir::VirViaArmSpec {
                    pattern: VirPattern::EnumVariant {
                        enum_name: "OpRes".to_string(),
                        variant_name: "Applied".to_string(),
                        payload: Some(Box::new(VirPattern::Bind("total".to_string()))),
                    },
                    // Guard references payload binding `total`, `ret_binder`, and `OldBase("m")`!
                    guard: Some(VirExpr::Binary {
                        op: VirBinOp::And,
                        operand_ty: VirType::Bool,
                        lhs: Box::new(VirExpr::Binary {
                            op: VirBinOp::Gt,
                            operand_ty: VirType::big_int(),
                            lhs: Box::new(var("total")),
                            rhs: Box::new(VirExpr::IntLit("0".to_string())),
                        }),
                        rhs: Box::new(VirExpr::Binary {
                            op: VirBinOp::And,
                            operand_ty: VirType::Bool,
                            lhs: Box::new(VirExpr::ContainerOp(VirContainerOp::MapContains {
                                map: Box::new(VirExpr::OldBase("m".to_string())),
                                key: Box::new(VirExpr::U64Lit(1)),
                            })),
                            rhs: Box::new(VirExpr::Binary {
                                op: VirBinOp::Ne,
                                operand_ty: VirType::Enum("OpRes".to_string()),
                                lhs: Box::new(var("ret_val")),
                                rhs: Box::new(VirExpr::EnumVariant {
                                    enum_name: "OpRes".to_string(),
                                    variant_name: "Skipped".to_string(),
                                    payload: None,
                                }),
                            }),
                        }),
                    }),
                    frame_preserved_params: vec![],
                    exposed_inout_params: vec!["m".to_string(), "c".to_string()],
                    obs_expr: VirExpr::TupleLit(vec![var("m"), var("c"), var("total")]),
                },
                vouch_vir::VirViaArmSpec {
                    pattern: VirPattern::EnumVariant {
                        enum_name: "OpRes".to_string(),
                        variant_name: "Skipped".to_string(),
                        payload: None,
                    },
                    guard: None,
                    frame_preserved_params: vec!["m".to_string(), "c".to_string()],
                    exposed_inout_params: vec![],
                    obs_expr: VirExpr::TupleLit(vec![
                        VirExpr::OldBase("m".to_string()),
                        VirExpr::OldBase("c".to_string()),
                        VirExpr::IntLit("0".to_string()),
                    ]),
                },
            ],
        };

        let wrapper = VirWitnessWrapper {
            is_pub: true,
            name: "run_ops".to_string(),
            params: vec![
                VirParam {
                    name: "m".to_string(),
                    ty: ledger_ty(),
                    mode: VirPassMode::InOutMut,
                },
                VirParam {
                    name: "c".to_string(),
                    ty: VirType::u64(),
                    mode: VirPassMode::InOutMut,
                },
            ],
            ret_ty: VirType::Enum("OpRes".to_string()),
            raw_fn_name: "run_ops__raw".to_string(),
            fallback_fn_name: "run_ops_fb".to_string(),
            fallback_staged_fn_name: Some("run_ops_fb__staged".to_string()),
            witness_fn_name: "op_witness".to_string(),
            witness_param_modes: vec![VirPassMode::ByRef, VirPassMode::ByVal, VirPassMode::ByRef],
            staged_params: vec![
                vouch_vir::VirStagedParam {
                    param_name: "m".to_string(),
                    ty: ledger_ty(),
                    isolation: VirIsolationMode::DeltaMap,
                },
                vouch_vir::VirStagedParam {
                    param_name: "c".to_string(),
                    ty: VirType::u64(),
                    isolation: VirIsolationMode::CowStage,
                },
            ],
            candidate_via: Some(via_spec.clone()),
            fallback_via: Some(via_spec),
        };

        let module = VirModule::with_wrappers(
            vec![],
            vec![res_enum],
            vec![staged_helper, witness_fn, cand_raw, fb_staged],
            vec![wrapper],
        );

        let rust_src = emit_rust(&module);
        let harness = r#"
#![forbid(unsafe_code)]

use vouch_gen::*;
use vouch_rt::*;

fn main() {
    let mut m = BTreeMap::new();
    m.insert(1u64, int(10));
    m.insert(2u64, int(20));
    let mut c = 7u64;
    let mut obs = RecordingObserver::new();

    // After doubling: {1: 20, 2: 40}; keys.len() = 2; sum(vals) = 60;
    // ForMap adds 60 -> acc = 122; tmp_ins.len() = 2 -> Applied(124); c becomes 8.
    let res = run_ops_checked(&mut m, &mut c, &mut obs);
    assert_eq!(res, Ok(OpRes::Applied(int(124))));
    assert_eq!(c, 8u64);
    assert_eq!(m.len(), 2);
    assert_eq!(m.get(&1), Some(&int(20)));
    assert_eq!(m.get(&2), Some(&int(40)));
    assert_eq!(
        obs.events(),
        &[WitnessEvent::CandidateAccepted {
            candidate: "run_ops",
            touched_keys: 3, // 2 DeltaMap keys (key 99 was absent from base and removed) + 1 CowStage
        }]
    );

    println!("STAGED_ALL_OPS_PASSED");
}
"#;

        let run = compile_and_run_rust_harness(&rust_src, harness).unwrap_or_else(|e| {
            panic!("staged all ops test failed:\n{e}\n--- Source ---\n{rust_src}")
        });
        assert_eq!(run.exit_code, 0, "stderr:\n{}", run.stderr);
        assert!(run.stdout.contains("STAGED_ALL_OPS_PASSED"));
    }

    fn build_checked_codegen_test_module() -> VirModule {
        let int_list_ty = VirType::List(Box::new(VirType::big_int()));
        let checked_u64_ty = VirType::Checked {
            inner: Box::new(VirType::u64()),
            pred_fn: "is_nonzero_u64".to_string(),
        };
        let checked_int_ty = VirType::Checked {
            inner: Box::new(VirType::big_int()),
            pred_fn: "is_nonneg".to_string(),
        };
        let checked_sorted_ty = VirType::Checked {
            inner: Box::new(int_list_ty.clone()),
            pred_fn: "is_sorted".to_string(),
        };
        let checked_ledger_ty = VirType::Checked {
            inner: Box::new(ledger_ty()),
            pred_fn: "nonnegative_ledger".to_string(),
        };

        // 1. Predicate: `is_nonzero_u64(x: u64) -> bool` (ByVal Copy scalar)
        let is_nonzero_u64_fn = VirFn {
            is_pub: true,
            name: "is_nonzero_u64".to_string(),
            params: vec![VirParam {
                name: "x".to_string(),
                ty: VirType::u64(),
                mode: VirPassMode::ByVal,
            }],
            ret_ty: VirType::Bool,
            body: VirExpr::Binary {
                op: VirBinOp::Ne,
                operand_ty: VirType::u64(),
                lhs: Box::new(var("x")),
                rhs: Box::new(VirExpr::U64Lit(0)),
            },
        };

        // 2. Predicate: `is_nonneg(x: &Int) -> bool` (ByRef BigInt)
        let is_nonneg_fn = VirFn {
            is_pub: true,
            name: "is_nonneg".to_string(),
            params: vec![VirParam {
                name: "x".to_string(),
                ty: VirType::big_int(),
                mode: VirPassMode::ByRef,
            }],
            ret_ty: VirType::Bool,
            body: VirExpr::Binary {
                op: VirBinOp::Ge,
                operand_ty: VirType::big_int(),
                lhs: Box::new(var("x")),
                rhs: Box::new(VirExpr::IntLit("0".to_string())),
            },
        };

        // 3. Predicate: `is_sorted(xs: &Vec<Int>) -> bool` (ByRef Vec)
        let is_sorted_fn = VirFn {
            is_pub: true,
            name: "is_sorted".to_string(),
            params: vec![VirParam {
                name: "xs".to_string(),
                ty: int_list_ty.clone(),
                mode: VirPassMode::ByRef,
            }],
            ret_ty: VirType::Bool,
            body: VirExpr::Block {
                stmts: vec![
                    VirStmt::Let {
                        name: "i".to_string(),
                        mutable: true,
                        ty: VirType::big_int(),
                        value: VirExpr::IntLit("0".to_string()),
                    },
                    VirStmt::ForList {
                        elem_pat: VirPattern::Wildcard,
                        list: var("xs"),
                        body: vec![
                            VirStmt::Expr(VirExpr::If {
                                cond: Box::new(VirExpr::Binary {
                                    op: VirBinOp::Lt,
                                    operand_ty: VirType::big_int(),
                                    lhs: Box::new(VirExpr::Binary {
                                        op: VirBinOp::Add,
                                        operand_ty: VirType::big_int(),
                                        lhs: Box::new(var("i")),
                                        rhs: Box::new(VirExpr::IntLit("1".to_string())),
                                    }),
                                    rhs: Box::new(VirExpr::ContainerOp(VirContainerOp::ListLen(
                                        Box::new(var("xs")),
                                    ))),
                                }),
                                then_branch: Box::new(VirExpr::Match {
                                    scrutinee: Box::new(VirExpr::TupleLit(vec![
                                        VirExpr::ContainerOp(VirContainerOp::ListGet {
                                            list: Box::new(var("xs")),
                                            index: Box::new(var("i")),
                                        }),
                                        VirExpr::ContainerOp(VirContainerOp::ListGet {
                                            list: Box::new(var("xs")),
                                            index: Box::new(VirExpr::Binary {
                                                op: VirBinOp::Add,
                                                operand_ty: VirType::big_int(),
                                                lhs: Box::new(var("i")),
                                                rhs: Box::new(VirExpr::IntLit("1".to_string())),
                                            }),
                                        }),
                                    ])),
                                    arms: vec![
                                        VirMatchArm {
                                            pattern: VirPattern::Tuple(vec![
                                                VirPattern::OptionSome(Box::new(VirPattern::Bind(
                                                    "a".to_string(),
                                                ))),
                                                VirPattern::OptionSome(Box::new(VirPattern::Bind(
                                                    "b".to_string(),
                                                ))),
                                            ]),
                                            guard: Some(VirExpr::Binary {
                                                op: VirBinOp::Gt,
                                                operand_ty: VirType::big_int(),
                                                lhs: Box::new(var("a")),
                                                rhs: Box::new(var("b")),
                                            }),
                                            body: VirExpr::Return(Box::new(VirExpr::BoolLit(
                                                false,
                                            ))),
                                        },
                                        VirMatchArm {
                                            pattern: VirPattern::Wildcard,
                                            guard: None,
                                            body: VirExpr::Unit,
                                        },
                                    ],
                                }),
                                else_branch: None,
                            }),
                            VirStmt::Assign {
                                target: "i".to_string(),
                                value: VirExpr::Binary {
                                    op: VirBinOp::Add,
                                    operand_ty: VirType::big_int(),
                                    lhs: Box::new(var("i")),
                                    rhs: Box::new(VirExpr::IntLit("1".to_string())),
                                },
                            },
                        ],
                    },
                ],
                tail: Some(Box::new(VirExpr::BoolLit(true))),
            },
        };

        // 4. Predicate: `nonnegative_ledger(l: &BTreeMap<u64, Int>) -> bool` (ByRef BTreeMap)
        let nonneg_ledger_fn = VirFn {
            is_pub: true,
            name: "nonnegative_ledger".to_string(),
            params: vec![VirParam {
                name: "l".to_string(),
                ty: ledger_ty(),
                mode: VirPassMode::ByRef,
            }],
            ret_ty: VirType::Bool,
            body: VirExpr::Block {
                stmts: vec![
                    VirStmt::Let {
                        name: "ok".to_string(),
                        mutable: true,
                        ty: VirType::Bool,
                        value: VirExpr::BoolLit(true),
                    },
                    VirStmt::ForMap {
                        key_pat: VirPattern::Wildcard,
                        val_pat: VirPattern::Bind("b".to_string()),
                        map: var("l"),
                        body: vec![VirStmt::Expr(VirExpr::If {
                            cond: Box::new(VirExpr::Binary {
                                op: VirBinOp::Lt,
                                operand_ty: VirType::big_int(),
                                lhs: Box::new(var("b")),
                                rhs: Box::new(VirExpr::IntLit("0".to_string())),
                            }),
                            then_branch: Box::new(VirExpr::Block {
                                stmts: vec![
                                    VirStmt::Assign {
                                        target: "ok".to_string(),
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
                tail: Some(Box::new(var("ok"))),
            },
        };

        // `head_if_sorted(xs: &Vec<Int>) -> Option<Int>` using `CheckedCheck` + `CheckedValue`
        let head_if_sorted_fn = VirFn {
            is_pub: true,
            name: "head_if_sorted".to_string(),
            params: vec![VirParam {
                name: "xs".to_string(),
                ty: int_list_ty.clone(),
                mode: VirPassMode::ByRef,
            }],
            ret_ty: VirType::Option(Box::new(VirType::big_int())),
            body: VirExpr::Match {
                scrutinee: Box::new(VirExpr::CheckedCheck {
                    inner_ty: int_list_ty.clone(),
                    pred_fn: "is_sorted".to_string(),
                    expr: Box::new(var("xs")),
                }),
                arms: vec![
                    VirMatchArm {
                        pattern: VirPattern::OptionSome(Box::new(VirPattern::Bind(
                            "s".to_string(),
                        ))),
                        guard: None,
                        body: VirExpr::ContainerOp(VirContainerOp::ListGet {
                            list: Box::new(VirExpr::CheckedValue {
                                inner_ty: int_list_ty.clone(),
                                pred_fn: "is_sorted".to_string(),
                                expr: Box::new(var("s")),
                            }),
                            index: Box::new(VirExpr::IntLit("0".to_string())),
                        }),
                    },
                    VirMatchArm {
                        pattern: VirPattern::OptionNone,
                        guard: None,
                        body: VirExpr::OptionNone {
                            elem_ty: VirType::big_int(),
                        },
                    },
                ],
            },
        };

        // `clamp_nonneg(x: &Int) -> Checked<Int, is_nonneg>` using zero-overhead `CheckedFromProved`
        let clamp_nonneg_fn = VirFn {
            is_pub: true,
            name: "clamp_nonneg".to_string(),
            params: vec![VirParam {
                name: "x".to_string(),
                ty: VirType::big_int(),
                mode: VirPassMode::ByRef,
            }],
            ret_ty: checked_int_ty.clone(),
            body: VirExpr::If {
                cond: Box::new(VirExpr::Binary {
                    op: VirBinOp::Ge,
                    operand_ty: VirType::big_int(),
                    lhs: Box::new(var("x")),
                    rhs: Box::new(VirExpr::IntLit("0".to_string())),
                }),
                then_branch: Box::new(VirExpr::CheckedFromProved {
                    inner_ty: VirType::big_int(),
                    pred_fn: "is_nonneg".to_string(),
                    expr: Box::new(var("x")),
                }),
                else_branch: Some(Box::new(VirExpr::CheckedFromProved {
                    inner_ty: VirType::big_int(),
                    pred_fn: "is_nonneg".to_string(),
                    expr: Box::new(VirExpr::IntLit("0".to_string())),
                })),
            },
        };

        // `add_nonneg(a: &Checked<Int, is_nonneg>, b: &Checked<Int, is_nonneg>) -> Checked<Int, is_nonneg>`
        let add_nonneg_fn = VirFn {
            is_pub: true,
            name: "add_nonneg".to_string(),
            params: vec![
                VirParam {
                    name: "a".to_string(),
                    ty: checked_int_ty.clone(),
                    mode: VirPassMode::ByRef,
                },
                VirParam {
                    name: "b".to_string(),
                    ty: checked_int_ty.clone(),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: checked_int_ty.clone(),
            body: VirExpr::CheckedFromProved {
                inner_ty: VirType::big_int(),
                pred_fn: "is_nonneg".to_string(),
                expr: Box::new(VirExpr::Binary {
                    op: VirBinOp::Add,
                    operand_ty: VirType::big_int(),
                    lhs: Box::new(VirExpr::CheckedValue {
                        inner_ty: VirType::big_int(),
                        pred_fn: "is_nonneg".to_string(),
                        expr: Box::new(var("a")),
                    }),
                    rhs: Box::new(VirExpr::CheckedValue {
                        inner_ty: VirType::big_int(),
                        pred_fn: "is_nonneg".to_string(),
                        expr: Box::new(var("b")),
                    }),
                }),
            },
        };

        // `div_u64_by_checked(n: u64, d: Checked<u64, is_nonzero_u64>) -> u64` (ByVal Copy Checked!)
        let div_u64_fn = VirFn {
            is_pub: true,
            name: "div_u64_by_checked".to_string(),
            params: vec![
                VirParam {
                    name: "n".to_string(),
                    ty: VirType::u64(),
                    mode: VirPassMode::ByVal,
                },
                VirParam {
                    name: "d".to_string(),
                    ty: checked_u64_ty.clone(),
                    mode: VirPassMode::ByVal,
                },
            ],
            ret_ty: VirType::u64(),
            body: VirExpr::Binary {
                op: VirBinOp::Div,
                operand_ty: VirType::u64(),
                lhs: Box::new(var("n")),
                rhs: Box::new(VirExpr::CheckedValue {
                    inner_ty: VirType::u64(),
                    pred_fn: "is_nonzero_u64".to_string(),
                    expr: Box::new(var("d")),
                }),
            },
        };

        // `unwrap_sorted_and_ledger` testing owned `.value()` returns for `Vec` and `BTreeMap`
        let unwrap_containers_fn = VirFn {
            is_pub: true,
            name: "unwrap_sorted_and_ledger".to_string(),
            params: vec![
                VirParam {
                    name: "s".to_string(),
                    ty: checked_sorted_ty,
                    mode: VirPassMode::ByRef,
                },
                VirParam {
                    name: "l".to_string(),
                    ty: checked_ledger_ty.clone(),
                    mode: VirPassMode::ByRef,
                },
            ],
            ret_ty: VirType::Tuple(vec![
                int_list_ty,
                ledger_ty(),
                VirType::Option(Box::new(checked_ledger_ty)),
            ]),
            body: VirExpr::TupleLit(vec![
                VirExpr::CheckedValue {
                    inner_ty: VirType::List(Box::new(VirType::big_int())),
                    pred_fn: "is_sorted".to_string(),
                    expr: Box::new(var("s")),
                },
                VirExpr::CheckedValue {
                    inner_ty: ledger_ty(),
                    pred_fn: "nonnegative_ledger".to_string(),
                    expr: Box::new(var("l")),
                },
                VirExpr::CheckedCheck {
                    inner_ty: ledger_ty(),
                    pred_fn: "nonnegative_ledger".to_string(),
                    expr: Box::new(VirExpr::CheckedValue {
                        inner_ty: ledger_ty(),
                        pred_fn: "nonnegative_ledger".to_string(),
                        expr: Box::new(var("l")),
                    }),
                },
            ]),
        };

        VirModule::new(
            vec![],
            vec![],
            vec![
                is_nonzero_u64_fn,
                is_nonneg_fn,
                is_sorted_fn,
                nonneg_ledger_fn,
                head_if_sorted_fn,
                clamp_nonneg_fn,
                add_nonneg_fn,
                div_u64_fn,
                unwrap_containers_fn,
            ],
        )
    }

    #[test]
    fn emit_compile_and_run_checked_types_and_zero_cost_from_proved_e2e() {
        assert_eq!(vouch_rt::int(0), vouch_rt::Int::from(0));

        let module = build_checked_codegen_test_module();
        let rust_src = emit_rust(&module);

        assert!(rust_src.contains("pub mod __vouch_checked"));
        assert!(rust_src.contains("pub(super) fn __from_proved"));
        assert!(!rust_src.contains("pub fn from_proved"));
        assert!(!rust_src.contains("pub value:"));

        // Verify `clamp_nonneg` emits `__from_proved` directly with zero runtime call to `is_nonneg`!
        let clamp_pos = rust_src
            .find("pub fn clamp_nonneg")
            .expect("expected clamp_nonneg in generated Rust");
        let after_clamp = &rust_src[clamp_pos..];
        let clamp_end = after_clamp.find("\n}\n").expect("end of clamp_nonneg");
        let clamp_body = &after_clamp[..clamp_end];
        assert!(clamp_body.contains("__from_proved"));
        assert!(
            !clamp_body.contains("is_nonneg("),
            "CheckedFromProved must not emit any runtime call to is_nonneg:\n{clamp_body}"
        );

        let harness = r#"
#![forbid(unsafe_code)]

use vouch_gen::*;
use vouch_rt::*;

fn main() {
    // 1. `Checked::check` on Vec<Int> (`is_sorted`) + `head_if_sorted`
    assert_eq!(head_if_sorted(&vec![int(4), int(7), int(9)]), Some(int(4)));
    assert_eq!(head_if_sorted(&vec![int(9), int(2)]), None);
    assert_eq!(head_if_sorted(&vec![]), None);

    let sorted_ok = __vouch_checked::Checked::<Vec<Int>, __VouchPred_is_sorted>::check(
        vec![int(1), int(2), int(3)]
    ).expect("sorted list must pass check");
    assert_eq!(sorted_ok.value(), &vec![int(1), int(2), int(3)]);
    assert!(
        __vouch_checked::Checked::<Vec<Int>, __VouchPred_is_sorted>::check(
            vec![int(3), int(1)]
        ).is_none()
    );

    // 2. `CheckedFromProved` + passing `&Checked<Int, is_nonneg>` across functions
    let c_pos = clamp_nonneg(&int(15));
    let c_neg = clamp_nonneg(&int(-99));
    assert_eq!(c_pos.value(), &int(15));
    assert_eq!(c_neg.value(), &int(0));
    let c_sum = add_nonneg(&c_pos, &c_neg);
    assert_eq!(c_sum.value(), &int(15));
    assert_eq!(c_sum.clone().into_value(), int(15));

    // 3. `Checked<u64, is_nonzero_u64>` implements `Copy` and passes `ByVal`!
    assert!(
        __vouch_checked::Checked::<u64, __VouchPred_is_nonzero_u64>::check(0u64).is_none()
    );
    let nz = __vouch_checked::Checked::<u64, __VouchPred_is_nonzero_u64>::check(5u64)
        .expect("5u64 is nonzero");
    // Use `nz` twice by value WITHOUT `.clone()` to prove `Checked<u64, P>: Copy`!
    assert_eq!(div_u64_by_checked(100u64, nz), 20u64);
    assert_eq!(div_u64_by_checked(35u64, nz), 7u64);
    assert_eq!(*nz.value(), 5u64);

    // 4. `Checked<BTreeMap<u64, Int>, nonnegative_ledger>`
    let mut good_m = BTreeMap::new();
    good_m.insert(1u64, int(10));
    good_m.insert(2u64, int(0));
    let checked_m = __vouch_checked::Checked::<BTreeMap<u64, Int>, __VouchPred_nonnegative_ledger>::check(
        good_m.clone()
    ).expect("nonnegative map must pass check");

    let mut bad_m = good_m.clone();
    bad_m.insert(3u64, int(-1));
    assert!(
        __vouch_checked::Checked::<BTreeMap<u64, Int>, __VouchPred_nonnegative_ledger>::check(
            bad_m
        ).is_none()
    );

    let (unwrapped_s, unwrapped_m, rechecked_m) = unwrap_sorted_and_ledger(&sorted_ok, &checked_m);
    assert_eq!(unwrapped_s, vec![int(1), int(2), int(3)]);
    assert_eq!(unwrapped_m, good_m);
    assert_eq!(rechecked_m, Some(checked_m));

    println!("CHECKED_CODEGEN_E2E_PASSED");
}
"#;

        let run = compile_and_run_rust_harness(&rust_src, harness).unwrap_or_else(|e| {
            panic!("Checked codegen E2E failed:\n{e}\n--- Source ---\n{rust_src}")
        });
        assert_eq!(run.exit_code, 0, "stderr:\n{}", run.stderr);
        assert!(run.stdout.contains("CHECKED_CODEGEN_E2E_PASSED"));
    }

    #[test]
    fn checked_private_field_and_from_proved_encapsulation_rejected_by_rustc() {
        assert_eq!(vouch_rt::int(0), vouch_rt::Int::from(0));

        let module = build_checked_codegen_test_module();
        let rust_src = emit_rust(&module);

        // 1. Forging `__vouch_checked::Checked { value: ..., _pred: ... }` directly MUST fail `rustc`!
        let forge_struct_literal_harness = r#"
#![forbid(unsafe_code)]

use core::marker::PhantomData;
use vouch_gen::*;
use vouch_rt::*;

fn main() {
    let forged: __vouch_checked::Checked<Int, __VouchPred_is_nonneg> =
        __vouch_checked::Checked {
            value: int(-42),
            _pred: PhantomData,
        };
    let _ = forged.value();
}
"#;
        match compile_and_run_rust_harness(&rust_src, forge_struct_literal_harness) {
            Err(RustCompileError::CompileFailed { stage, stderr, .. }) => {
                assert_eq!(stage, "harness compilation");
                assert!(
                    stderr.contains("private"),
                    "expected privacy error on struct literal forgery, got:\n{stderr}"
                );
            }
            other => panic!(
                "expected harness compilation failure for struct literal forgery, got: {other:?}"
            ),
        }

        // 2. Calling `pub(super) __vouch_checked::Checked::__from_proved(...)` externally MUST fail `rustc`!
        let forge_from_proved_harness = r#"
#![forbid(unsafe_code)]

use vouch_gen::*;
use vouch_rt::*;

fn main() {
    let forged = __vouch_checked::Checked::<Int, __VouchPred_is_nonneg>::__from_proved(int(-42));
    let _ = forged.value();
}
"#;
        match compile_and_run_rust_harness(&rust_src, forge_from_proved_harness) {
            Err(RustCompileError::CompileFailed { stage, stderr, .. }) => {
                assert_eq!(stage, "harness compilation");
                assert!(
                    stderr.contains("private"),
                    "expected privacy error on __from_proved call, got:\n{stderr}"
                );
            }
            other => panic!(
                "expected harness compilation failure for external __from_proved call, got: {other:?}"
            ),
        }

        // 3. Mutating `.value` field directly on a valid `Checked` instance MUST fail `rustc`!
        let mutate_private_field_harness = r#"
#![forbid(unsafe_code)]

use vouch_gen::*;
use vouch_rt::*;

fn main() {
    let mut c = clamp_nonneg(&int(10));
    c.value = int(-10);
    let _ = c;
}
"#;
        match compile_and_run_rust_harness(&rust_src, mutate_private_field_harness) {
            Err(RustCompileError::CompileFailed { stage, stderr, .. }) => {
                assert_eq!(stage, "harness compilation");
                assert!(
                    stderr.contains("private"),
                    "expected privacy error on private field mutation, got:\n{stderr}"
                );
            }
            other => panic!(
                "expected harness compilation failure for private field mutation, got: {other:?}"
            ),
        }
    }

    #[test]
    fn emit_rust_module_omits_crate_root_attrs_and_embeds_in_no_std_crate() {
        let module = build_checked_codegen_test_module();
        let crate_src = emit_rust(&module);
        let mod_src = emit_rust_module(&module);

        assert!(crate_src.contains("#![no_std]"));
        assert!(crate_src.contains("extern crate alloc;"));

        assert!(mod_src.starts_with("#![forbid(unsafe_code)]\n"));
        assert!(mod_src.contains("clippy::all"));
        assert!(!mod_src.contains("#![no_std]"));
        assert!(!mod_src.contains("extern crate alloc;"));
        assert!(mod_src.contains("pub fn head_if_sorted"));

        // Wrap `mod_src` inside a `#![no_std]` crate as `pub mod embedded;` and compile via `rustc`.
        let temp_dir = TempDirGuard::new("vouch_codegen_rust_module").unwrap();
        let sub_rs = temp_dir.path().join("embedded.rs");
        let root_rs = temp_dir.path().join("lib.rs");
        let root_rlib = temp_dir.path().join("libvouch_nostd_host.rlib");
        std::fs::write(&sub_rs, &mod_src).unwrap();
        std::fs::write(
            &root_rs,
            "#![forbid(unsafe_code)]\n#![no_std]\nextern crate alloc;\n\npub mod embedded;\n",
        )
        .unwrap();

        let link_info = find_vouch_rt_link_info(None).unwrap();
        let mut cmd = Command::new("rustc");
        cmd.arg("--edition")
            .arg("2024")
            .arg("--crate-type")
            .arg("lib")
            .arg("--crate-name")
            .arg("vouch_nostd_host")
            .arg("-D")
            .arg("warnings")
            .arg("--extern")
            .arg(format!("vouch_rt={}", link_info.rlib_path.display()));
        for dir in &link_info.dep_dirs {
            cmd.arg("-L").arg(format!("dependency={}", dir.display()));
        }
        let out = cmd
            .arg(&root_rs)
            .arg("-o")
            .arg(&root_rlib)
            .output()
            .unwrap();
        assert!(
            out.status.success(),
            "embedding emit_rust_module inside #![no_std] crate failed:\nstderr={}\nsource=\n{}",
            String::from_utf8_lossy(&out.stderr),
            mod_src
        );
    }
}
