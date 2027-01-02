#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::sync::atomic::{AtomicU64, Ordering};

use vouch_codegen_rust::{
    compile_and_run_rust_harness, compile_wasm_cdylib, emit_wasm_rust, inspect_wasm_binary,
    wasm32_target_installed,
};
use vouch_vir::{
    VirBackendTarget, VirBinOp, VirCallArg, VirContainerOp, VirExpr, VirFn, VirModule, VirParam,
    VirPassMode, VirType, VirWitnessWrapper, check_backend_boundary,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct ScratchDir(PathBuf);

impl ScratchDir {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vouch_wasm_test_{tag}_{}_{}",
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }
}

impl Drop for ScratchDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn require_wasm_env() -> bool {
    matches!(std::env::var("VOUCH_REQUIRE_WASM").as_deref(), Ok("1"))
}

fn build_multi_backend_test_module() -> VirModule {
    let checked_nonzero_u64 = VirType::Checked {
        inner: Box::new(VirType::u64()),
        pred_fn: "is_nonzero_u64".to_string(),
    };
    let checked_pos_i64 = VirType::Checked {
        inner: Box::new(VirType::i64()),
        pred_fn: "is_positive_i64".to_string(),
    };
    let checked_true_bool = VirType::Checked {
        inner: Box::new(VirType::Bool),
        pred_fn: "is_true_bool".to_string(),
    };
    let checked_unit = VirType::Checked {
        inner: Box::new(VirType::Unit),
        pred_fn: "is_unit_ok".to_string(),
    };

    VirModule::with_wrappers(
        vec![],
        vec![],
        vec![
            // Private Checked predicate helpers.
            VirFn {
                is_pub: false,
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
                    lhs: Box::new(VirExpr::Var("x".to_string())),
                    rhs: Box::new(VirExpr::U64Lit(0)),
                },
            },
            VirFn {
                is_pub: false,
                name: "is_positive_i64".to_string(),
                params: vec![VirParam {
                    name: "x".to_string(),
                    ty: VirType::i64(),
                    mode: VirPassMode::ByVal,
                }],
                ret_ty: VirType::Bool,
                body: VirExpr::Binary {
                    op: VirBinOp::Gt,
                    operand_ty: VirType::i64(),
                    lhs: Box::new(VirExpr::Var("x".to_string())),
                    rhs: Box::new(VirExpr::I64Lit(0)),
                },
            },
            VirFn {
                is_pub: false,
                name: "is_true_bool".to_string(),
                params: vec![VirParam {
                    name: "b".to_string(),
                    ty: VirType::Bool,
                    mode: VirPassMode::ByVal,
                }],
                ret_ty: VirType::Bool,
                body: VirExpr::Var("b".to_string()),
            },
            VirFn {
                is_pub: false,
                name: "is_unit_ok".to_string(),
                params: vec![VirParam {
                    name: "u".to_string(),
                    ty: VirType::Unit,
                    mode: VirPassMode::ByVal,
                }],
                ret_ty: VirType::Bool,
                body: VirExpr::BoolLit(true),
            },
            // Exportable u64 / i64 / bool / Unit scalar function.
            VirFn {
                is_pub: true,
                name: "scalar_gate".to_string(),
                params: vec![
                    VirParam {
                        name: "a".to_string(),
                        ty: VirType::u64(),
                        mode: VirPassMode::ByVal,
                    },
                    VirParam {
                        name: "b".to_string(),
                        ty: VirType::i64(),
                        mode: VirPassMode::ByVal,
                    },
                    VirParam {
                        name: "flag".to_string(),
                        ty: VirType::Bool,
                        mode: VirPassMode::ByVal,
                    },
                    VirParam {
                        name: "u".to_string(),
                        ty: VirType::Unit,
                        mode: VirPassMode::ByVal,
                    },
                ],
                ret_ty: VirType::Bool,
                body: VirExpr::If {
                    cond: Box::new(VirExpr::Var("flag".to_string())),
                    then_branch: Box::new(VirExpr::Binary {
                        op: VirBinOp::And,
                        operand_ty: VirType::Bool,
                        lhs: Box::new(VirExpr::Binary {
                            op: VirBinOp::Gt,
                            operand_ty: VirType::u64(),
                            lhs: Box::new(VirExpr::Var("a".to_string())),
                            rhs: Box::new(VirExpr::U64Lit(0)),
                        }),
                        rhs: Box::new(VirExpr::Binary {
                            op: VirBinOp::Ge,
                            operand_ty: VirType::i64(),
                            lhs: Box::new(VirExpr::Var("b".to_string())),
                            rhs: Box::new(VirExpr::I64Lit(0)),
                        }),
                    }),
                    else_branch: Some(Box::new(VirExpr::BoolLit(false))),
                },
            },
            // Exportable Checked<u64, is_nonzero_u64> param & return:
            // WASM shim must validate `d` with Checked::check(raw) and trap on 0.
            VirFn {
                is_pub: true,
                name: "checked_div_plus_one".to_string(),
                params: vec![
                    VirParam {
                        name: "num".to_string(),
                        ty: VirType::u64(),
                        mode: VirPassMode::ByVal,
                    },
                    VirParam {
                        name: "denom".to_string(),
                        ty: checked_nonzero_u64.clone(),
                        mode: VirPassMode::ByVal,
                    },
                ],
                ret_ty: checked_nonzero_u64.clone(),
                body: VirExpr::CheckedFromProved {
                    inner_ty: VirType::u64(),
                    pred_fn: "is_nonzero_u64".to_string(),
                    expr: Box::new(VirExpr::Binary {
                        op: VirBinOp::Add,
                        operand_ty: VirType::u64(),
                        lhs: Box::new(VirExpr::Binary {
                            op: VirBinOp::Div,
                            operand_ty: VirType::u64(),
                            lhs: Box::new(VirExpr::Var("num".to_string())),
                            rhs: Box::new(VirExpr::CheckedValue {
                                inner_ty: VirType::u64(),
                                pred_fn: "is_nonzero_u64".to_string(),
                                expr: Box::new(VirExpr::Var("denom".to_string())),
                            }),
                        }),
                        rhs: Box::new(VirExpr::U64Lit(1)),
                    }),
                },
            },
            // Exportable Unit-returning function.
            VirFn {
                is_pub: true,
                name: "noop_unit".to_string(),
                params: vec![VirParam {
                    name: "u".to_string(),
                    ty: VirType::Unit,
                    mode: VirPassMode::ByVal,
                }],
                ret_ty: VirType::Unit,
                body: VirExpr::Unit,
            },
            // Exportable Checked<i64, P>, Checked<bool, P>, and Checked<Unit, P>.
            VirFn {
                is_pub: true,
                name: "checked_all_scalars".to_string(),
                params: vec![
                    VirParam {
                        name: "signed".to_string(),
                        ty: checked_pos_i64,
                        mode: VirPassMode::ByVal,
                    },
                    VirParam {
                        name: "flag".to_string(),
                        ty: checked_true_bool,
                        mode: VirPassMode::ByVal,
                    },
                    VirParam {
                        name: "tok".to_string(),
                        ty: checked_unit,
                        mode: VirPassMode::ByVal,
                    },
                ],
                ret_ty: VirType::i64(),
                body: VirExpr::If {
                    cond: Box::new(VirExpr::CheckedValue {
                        inner_ty: VirType::Bool,
                        pred_fn: "is_true_bool".to_string(),
                        expr: Box::new(VirExpr::Var("flag".to_string())),
                    }),
                    then_branch: Box::new(VirExpr::CheckedValue {
                        inner_ty: VirType::i64(),
                        pred_fn: "is_positive_i64".to_string(),
                        expr: Box::new(VirExpr::Var("signed".to_string())),
                    }),
                    else_branch: Some(Box::new(VirExpr::I64Lit(0))),
                },
            },
            // Non-ABI BigInt + List function: remains inside `vouch_core`, never exported.
            VirFn {
                is_pub: true,
                name: "sum_bigint_list".to_string(),
                params: vec![VirParam {
                    name: "xs".to_string(),
                    ty: VirType::List(Box::new(VirType::big_int())),
                    mode: VirPassMode::ByRef,
                }],
                ret_ty: VirType::big_int(),
                body: VirExpr::ContainerOp(VirContainerOp::ListSumInt(Box::new(VirExpr::Var(
                    "xs".to_string(),
                )))),
            },
            // Non-ABI CheckedI128 function: remains inside `vouch_core`, never exported.
            VirFn {
                is_pub: true,
                name: "add_i128".to_string(),
                params: vec![
                    VirParam {
                        name: "x".to_string(),
                        ty: VirType::i128(),
                        mode: VirPassMode::ByVal,
                    },
                    VirParam {
                        name: "y".to_string(),
                        ty: VirType::i128(),
                        mode: VirPassMode::ByVal,
                    },
                ],
                ret_ty: VirType::i128(),
                body: VirExpr::Binary {
                    op: VirBinOp::Add,
                    operand_ty: VirType::i128(),
                    lhs: Box::new(VirExpr::Var("x".to_string())),
                    rhs: Box::new(VirExpr::Var("y".to_string())),
                },
            },
            // Public raw helper superseded by @verify wrapper below: MUST NOT be exported.
            VirFn {
                is_pub: true,
                name: "guarded_inc__raw".to_string(),
                params: vec![VirParam {
                    name: "x".to_string(),
                    ty: VirType::u64(),
                    mode: VirPassMode::ByVal,
                }],
                ret_ty: VirType::u64(),
                body: VirExpr::If {
                    cond: Box::new(VirExpr::Binary {
                        op: VirBinOp::Eq,
                        operand_ty: VirType::u64(),
                        lhs: Box::new(VirExpr::Var("x".to_string())),
                        rhs: Box::new(VirExpr::U64Lit(99)),
                    }),
                    then_branch: Box::new(VirExpr::U64Lit(0)),
                    else_branch: Some(Box::new(VirExpr::Binary {
                        op: VirBinOp::Add,
                        operand_ty: VirType::u64(),
                        lhs: Box::new(VirExpr::Var("x".to_string())),
                        rhs: Box::new(VirExpr::U64Lit(1)),
                    })),
                },
            },
            VirFn {
                is_pub: false,
                name: "guarded_inc_fb".to_string(),
                params: vec![VirParam {
                    name: "x".to_string(),
                    ty: VirType::u64(),
                    mode: VirPassMode::ByVal,
                }],
                ret_ty: VirType::u64(),
                body: VirExpr::Binary {
                    op: VirBinOp::Add,
                    operand_ty: VirType::u64(),
                    lhs: Box::new(VirExpr::Var("x".to_string())),
                    rhs: Box::new(VirExpr::U64Lit(1)),
                },
            },
            VirFn {
                is_pub: false,
                name: "guarded_inc_witness".to_string(),
                params: vec![
                    VirParam {
                        name: "x".to_string(),
                        ty: VirType::u64(),
                        mode: VirPassMode::ByVal,
                    },
                    VirParam {
                        name: "out".to_string(),
                        ty: VirType::u64(),
                        mode: VirPassMode::ByVal,
                    },
                ],
                ret_ty: VirType::Bool,
                body: VirExpr::Binary {
                    op: VirBinOp::Eq,
                    operand_ty: VirType::u64(),
                    lhs: Box::new(VirExpr::Var("out".to_string())),
                    rhs: Box::new(VirExpr::Call {
                        callee: "guarded_inc_fb".to_string(),
                        args: vec![VirCallArg::by_val(VirExpr::Var("x".to_string()))],
                    }),
                },
            },
        ],
        vec![VirWitnessWrapper {
            is_pub: true,
            name: "guarded_inc".to_string(),
            params: vec![VirParam {
                name: "x".to_string(),
                ty: VirType::u64(),
                mode: VirPassMode::ByVal,
            }],
            ret_ty: VirType::u64(),
            raw_fn_name: "guarded_inc__raw".to_string(),
            fallback_fn_name: "guarded_inc_fb".to_string(),
            fallback_staged_fn_name: None,
            witness_fn_name: "guarded_inc_witness".to_string(),
            witness_param_modes: vec![VirPassMode::ByVal, VirPassMode::ByVal],
            staged_params: vec![],
            candidate_via: None,
            fallback_via: None,
        }],
    )
}

#[test]
fn emit_wasm_rust_compiles_host_and_enforces_checked_guard_and_wrapper_boundary() {
    let module = build_multi_backend_test_module();
    let report = check_backend_boundary(&module, VirBackendTarget::Wasm);

    assert_eq!(
        report
            .wasm_exports
            .iter()
            .map(|e| e.wasm_export_name.as_str())
            .collect::<Vec<_>>(),
        vec![
            "scalar_gate",
            "checked_div_plus_one",
            "noop_unit",
            "checked_all_scalars",
            "guarded_inc"
        ]
    );
    assert!(
        report
            .non_abi_items
            .iter()
            .any(|item| item.name == "sum_bigint_list")
    );
    assert!(
        report
            .non_abi_items
            .iter()
            .any(|item| item.name == "add_i128")
    );
    assert!(
        report
            .non_abi_items
            .iter()
            .any(|item| item.name == "guarded_inc__raw")
    );

    let wasm_rs = emit_wasm_rust(&module);
    assert!(wasm_rs.contains("#![no_std]"));
    assert!(wasm_rs.contains("#![deny(unsafe_code)]"));
    assert!(wasm_rs.contains("#[forbid(unsafe_code)]\npub mod vouch_core"));
    assert!(wasm_rs.contains("#[unsafe(export_name = \"checked_div_plus_one\")]"));
    assert!(wasm_rs.contains("#[unsafe(export_name = \"guarded_inc\")]"));
    assert!(!wasm_rs.contains("#[unsafe(export_name = \"guarded_inc__raw\")]"));
    assert!(!wasm_rs.contains("#[unsafe(export_name = \"sum_bigint_list\")]"));
    assert!(!wasm_rs.contains("#[unsafe(export_name = \"add_i128\")]"));

    // Compile emitted WASM Rust on host (`--crate-type lib`) and run equivalence + trap tests.
    let harness = r#"
use std::process::Command;

fn main() {
    let args: Vec<String> = std::env::args().collect();
    if args.get(1).map(|s| s.as_str()) == Some("--trap-zero") {
        // Must panic/abort because 0 fails `is_nonzero_u64` Checked::check at WASM boundary.
        let _ = vouch_gen::__vouch_wasm_export_checked_div_plus_one(10, 0);
        return;
    }
    if args.get(1).map(|s| s.as_str()) == Some("--trap-neg-i64") {
        let _ = vouch_gen::__vouch_wasm_export_checked_all_scalars(-5, 1);
        return;
    }
    if args.get(1).map(|s| s.as_str()) == Some("--trap-false-bool") {
        let _ = vouch_gen::__vouch_wasm_export_checked_all_scalars(5, 0);
        return;
    }

    // 1. Scalar gate checks u64/i64/bool/() wire conversions.
    assert_eq!(vouch_gen::__vouch_wasm_export_scalar_gate(5, 0, 1), 1);
    assert_eq!(vouch_gen::__vouch_wasm_export_scalar_gate(0, 0, 1), 0);
    assert_eq!(vouch_gen::__vouch_wasm_export_scalar_gate(5, -1, 1), 0);
    assert_eq!(vouch_gen::__vouch_wasm_export_scalar_gate(5, 0, 0), 0);
    vouch_gen::__vouch_wasm_export_noop_unit();

    // 2. Checked<u64, is_nonzero_u64> WASM shim accepts valid `5` and returns `25/5 + 1 = 6`.
    assert_eq!(vouch_gen::__vouch_wasm_export_checked_div_plus_one(25, 5), 6);
    assert_eq!(vouch_gen::__vouch_wasm_export_checked_all_scalars(42, 7), 42);

    // 3. Invalid `0` / `-5` / `false` must trap inside WASM shim (never constructing `Checked` unchecked).
    let exe = std::env::current_exe().unwrap();
    for flag in ["--trap-zero", "--trap-neg-i64", "--trap-false-bool"] {
        let child = Command::new(&exe).arg(flag).output().unwrap();
        assert!(
            !child.status.success(),
            "expected trap on Checked invalid raw arg for {flag}"
        );
        let stderr = String::from_utf8_lossy(&child.stderr);
        assert!(
            stderr.contains("checked precondition"),
            "expected checked precondition panic message for {flag}, got: {stderr}"
        );
    }

    // 4. @verify wrapper exports fallback behavior on buggy candidate input x = 99 -> 100.
    assert_eq!(vouch_gen::__vouch_wasm_export_guarded_inc(41), 42);
    assert_eq!(vouch_gen::__vouch_wasm_export_guarded_inc(99), 100);

    // 5. Non-ABI BigInt + List + i128 stay fully usable inside safe `vouch_core`.
    let xs = vec![vouch_rt::int(10), vouch_rt::int(32)];
    assert_eq!(vouch_gen::vouch_core::sum_bigint_list(&xs), vouch_rt::int(42));
    assert_eq!(vouch_gen::vouch_core::add_i128(100, -58), 42);

    println!("WASM_HOST_HARNESS_OK");
}
"#;

    let run = compile_and_run_rust_harness(&wasm_rs, harness)
        .expect("emit_wasm_rust must compile cleanly on host and pass harness");
    assert_eq!(run.exit_code, 0, "stderr={}", run.stderr);
    assert!(run.stdout.contains("WASM_HOST_HARNESS_OK"));
}

#[test]
fn real_wasm32_cdylib_compilation_and_binary_inspection() {
    if !wasm32_target_installed() {
        if require_wasm_env() {
            panic!("VOUCH_REQUIRE_WASM=1 set, but wasm32-unknown-unknown target is not installed");
        }
        eprintln!("skipping wasm32 cdylib test: wasm32-unknown-unknown target not installed");
        return;
    }

    let module = build_multi_backend_test_module();
    let wasm_rs = emit_wasm_rust(&module);
    let scratch = ScratchDir::new("cdylib");
    let out_wasm = scratch.0.join("vouch_multi.wasm");

    let inspection = compile_wasm_cdylib(&wasm_rs, &out_wasm, None)
        .expect("wasm32-unknown-unknown cdylib compilation must succeed");

    assert!(inspection.magic_ok);
    assert_eq!(inspection.version, 1);
    assert!(inspection.byte_len > 8);
    assert!(
        inspection.imports.is_empty(),
        "standalone wasm32 cdylib must have 0 host/WASI imports, got {:?}",
        inspection.imports
    );

    assert!(inspection.exports.contains(&"scalar_gate".to_string()));
    assert!(
        inspection
            .exports
            .contains(&"checked_div_plus_one".to_string())
    );
    assert!(inspection.exports.contains(&"noop_unit".to_string()));
    assert!(
        inspection
            .exports
            .contains(&"checked_all_scalars".to_string())
    );
    assert!(inspection.exports.contains(&"guarded_inc".to_string()));

    // Raw superseded helpers and non-ABI functions must NOT be exported.
    assert!(!inspection.exports.contains(&"guarded_inc__raw".to_string()));
    assert!(!inspection.exports.contains(&"sum_bigint_list".to_string()));
    assert!(!inspection.exports.contains(&"add_i128".to_string()));
    assert!(!inspection.exports.contains(&"is_nonzero_u64".to_string()));
}

#[test]
fn inspect_wasm_binary_parses_sections_and_rejects_malformed_inputs() {
    // Reject truncated, wrong magic, wrong version, truncated section, invalid UTF-8.
    assert!(inspect_wasm_binary(&[]).is_err());
    assert!(inspect_wasm_binary(b"\0asm\x01\0\0").is_err());
    assert!(inspect_wasm_binary(b"bad!\x01\0\0\0").is_err());
    assert!(inspect_wasm_binary(b"\0asm\x02\0\0\0").is_err());
    assert!(inspect_wasm_binary(b"\0asm\x01\0\0\0\x07\x05\x01").is_err());

    // Valid minimal WASM binary with Import (id=2) and Export (id=7).
    let mut bin = Vec::new();
    bin.extend_from_slice(b"\0asm\x01\x00\x00\x00");
    // Import section (id=2): 1 func import ("env", "abort", kind=0x00, typeidx=0)
    let mut import_sec = Vec::new();
    import_sec.push(1); // count = 1
    import_sec.push(3);
    import_sec.extend_from_slice(b"env");
    import_sec.push(5);
    import_sec.extend_from_slice(b"abort");
    import_sec.push(0x00); // func
    import_sec.push(0x00); // typeidx = 0
    bin.push(2);
    bin.push(import_sec.len() as u8);
    bin.extend_from_slice(&import_sec);

    // Export section (id=7): 1 func export ("calc", kind=0x00, idx=1)
    let mut export_sec = Vec::new();
    export_sec.push(1); // count = 1
    export_sec.push(4);
    export_sec.extend_from_slice(b"calc");
    export_sec.push(0x00); // func
    export_sec.push(0x01); // idx = 1
    bin.push(7);
    bin.push(export_sec.len() as u8);
    bin.extend_from_slice(&export_sec);

    let parsed = inspect_wasm_binary(&bin).expect("synthetic WASM binary must parse");
    assert!(parsed.magic_ok);
    assert_eq!(parsed.version, 1);
    assert_eq!(
        parsed.imports,
        vec![("env".to_string(), "abort".to_string())]
    );
    assert_eq!(parsed.exports, vec!["calc".to_string()]);
    assert_eq!(parsed.byte_len, bin.len());
}
