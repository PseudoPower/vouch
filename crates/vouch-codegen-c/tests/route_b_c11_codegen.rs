#![forbid(unsafe_code)]
//! Route B v0 (`emit_c11_header`) verification suite:
//! - RB-02: Complete fail-closed rejection matrix across all unsupported VIR constructs.
//! - RB-04: Strict warnings (`-std=c11 -Wall -Wextra -Werror -Wshadow -Wconversion -Wpedantic`
//!   + `-O2 -Wframe-larger-than=512`) & full-feature compile/run test (`clang` + GNU `gcc`).
//! - RB-05: CheckedU64 & safety-boundary trap tests (all 7 classes via custom `longjmp`
//!   `VOUCH_C11_TRAP()`, plus default `abort()` subprocess `SIGABRT` verification).

use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use vouch_codegen_c::{C11_ABI_VERSION, C11CodegenError, C11CodegenOptions, emit_c11_header};
use vouch_sir::compile_single;
use vouch_vir::{
    VirBinOp, VirCallArg, VirContainerOp, VirEnumDecl, VirExpr, VirFn, VirModule, VirParam,
    VirPassMode, VirPattern, VirStmt, VirStructDecl, VirType, VirUnaryOp, VirWitnessWrapper,
    lower_sir_to_vir,
};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vouch_route_b_c11_{tag}_{}_{}",
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Returns the list of distinct C11 compilers available on this machine (`clang`/`cc` plus real
/// GNU `gcc` when installed and not an Apple clang alias).
fn detect_c11_compilers() -> Vec<String> {
    let mut compilers = Vec::new();
    let mut saw_clang = false;
    let mut saw_gnu_gcc = false;

    for candidate in [
        "clang",
        "cc",
        "gcc",
        "gcc-15",
        "gcc-14",
        "gcc-13",
        "gcc-12",
        "/opt/homebrew/bin/gcc-15",
        "/opt/homebrew/bin/gcc-14",
        "/opt/homebrew/bin/gcc-13",
    ] {
        let Ok(out) = Command::new(candidate).arg("--version").output() else {
            continue;
        };
        if !out.status.success() {
            continue;
        }
        let ver = format!(
            "{}{}",
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr)
        );
        let is_clang = ver.to_ascii_lowercase().contains("clang");
        if is_clang {
            if !saw_clang {
                saw_clang = true;
                compilers.push(candidate.to_string());
            }
        } else if !saw_gnu_gcc {
            saw_gnu_gcc = true;
            compilers.push(candidate.to_string());
        }
    }
    assert!(
        !compilers.is_empty(),
        "expected at least one C11 compiler (`clang`, `cc`, or `gcc`) in PATH"
    );
    compilers
}

fn compile_and_run_strict(
    dir: &Scratch,
    compiler: &str,
    driver_name: &str,
    extra_flags: &[&str],
    c_source: &str,
) -> String {
    let c_path = dir.path(driver_name);
    let bin_path = dir.path(&format!("{driver_name}.bin"));
    fs::write(&c_path, c_source).unwrap();

    let mut cmd = Command::new(compiler);
    cmd.arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-Wshadow")
        .arg("-Wconversion")
        .arg("-Wpedantic");
    for flag in extra_flags {
        cmd.arg(flag);
    }
    cmd.arg("-I")
        .arg(&dir.0)
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path);

    let cc_out = cmd
        .output()
        .unwrap_or_else(|e| panic!("failed to invoke compiler '{compiler}': {e}"));
    assert!(
        cc_out.status.success(),
        "C11 strict compilation with '{compiler}' failed:\nstdout={}\nstderr={}\nsource=\n{}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr),
        c_source
    );

    let run_out = Command::new(&bin_path)
        .output()
        .expect("failed to run compiled C11 binary");
    assert!(
        run_out.status.success(),
        "C11 binary compiled by '{compiler}' exited with {:?}:\nstdout={}\nstderr={}",
        run_out.status.code(),
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    String::from_utf8(run_out.stdout).unwrap()
}

fn single_fn_module(f: VirFn) -> VirModule {
    VirModule::new(vec![], vec![], vec![f])
}

// =============================================================================
// RB-02: Complete fail-closed rejection matrix
// =============================================================================

#[test]
fn rb02_fail_closed_rejection_matrix() {
    let opts = C11CodegenOptions { prefix: "rb" };

    // 1. Unsupported types: BigInt, CheckedI64, CheckedI128, List, Map
    for (name, ty) in [
        ("bigint", VirType::big_int()),
        ("i64", VirType::i64()),
        ("i128", VirType::i128()),
        ("list", VirType::List(Box::new(VirType::u64()))),
        (
            "map",
            VirType::Map(Box::new(VirType::u64()), Box::new(VirType::u64())),
        ),
    ] {
        let m = single_fn_module(VirFn {
            is_pub: true,
            name: format!("f_{name}"),
            params: vec![VirParam {
                name: "x".to_string(),
                ty: ty.clone(),
                mode: ty.default_read_pass_mode(),
            }],
            ret_ty: ty,
            body: VirExpr::Var("x".to_string()),
        });
        let err = emit_c11_header(&m, &opts).unwrap_err();
        assert!(
            matches!(err, C11CodegenError::UnsupportedType { .. }),
            "expected UnsupportedType for {name}, got {err:?}"
        );
    }

    // 2. Unsupported pass modes: InOutMut, DeltaMapMut, CowStageMut
    for mode in [
        VirPassMode::InOutMut,
        VirPassMode::DeltaMapMut,
        VirPassMode::CowStageMut,
    ] {
        let m = single_fn_module(VirFn {
            is_pub: true,
            name: "f_mode".to_string(),
            params: vec![VirParam {
                name: "x".to_string(),
                ty: VirType::u64(),
                mode,
            }],
            ret_ty: VirType::u64(),
            body: VirExpr::Var("x".to_string()),
        });
        let err = emit_c11_header(&m, &opts).unwrap_err();
        assert!(
            matches!(err, C11CodegenError::UnsupportedPassMode { .. }),
            "expected UnsupportedPassMode for {mode:?}, got {err:?}"
        );
    }

    // 3. Unsupported @verify witness wrapper
    let m_wrap = VirModule::with_wrappers(
        vec![],
        vec![],
        vec![VirFn {
            is_pub: false,
            name: "w__raw".to_string(),
            params: vec![VirParam {
                name: "x".to_string(),
                ty: VirType::u64(),
                mode: VirPassMode::ByVal,
            }],
            ret_ty: VirType::u64(),
            body: VirExpr::Var("x".to_string()),
        }],
        vec![VirWitnessWrapper {
            is_pub: true,
            name: "w".to_string(),
            params: vec![VirParam {
                name: "x".to_string(),
                ty: VirType::u64(),
                mode: VirPassMode::ByVal,
            }],
            ret_ty: VirType::u64(),
            raw_fn_name: "w__raw".to_string(),
            fallback_fn_name: "w_fb".to_string(),
            fallback_staged_fn_name: None,
            witness_fn_name: "w_chk".to_string(),
            witness_param_modes: vec![VirPassMode::ByVal, VirPassMode::ByVal],
            staged_params: vec![],
            candidate_via: None,
            fallback_via: None,
        }],
    );
    assert!(matches!(
        emit_c11_header(&m_wrap, &opts).unwrap_err(),
        C11CodegenError::UnsupportedWitnessWrapper { .. }
    ));

    // 4. Unsupported statements: ForList, ForMap, Break, Continue, MapSet, MapRemove, ListPush
    for (label, stmt) in [
        (
            "ForList",
            VirStmt::ForList {
                elem_pat: VirPattern::Wildcard,
                list: VirExpr::U64Lit(0),
                body: vec![],
            },
        ),
        (
            "ForMap",
            VirStmt::ForMap {
                key_pat: VirPattern::Wildcard,
                val_pat: VirPattern::Wildcard,
                map: VirExpr::U64Lit(0),
                body: vec![],
            },
        ),
        ("Break", VirStmt::Break),
        ("Continue", VirStmt::Continue),
        (
            "MapSet",
            VirStmt::MapSet {
                target: "m".to_string(),
                key: VirExpr::U64Lit(0),
                val: VirExpr::U64Lit(1),
            },
        ),
        (
            "MapRemove",
            VirStmt::MapRemove {
                target: "m".to_string(),
                key: VirExpr::U64Lit(0),
            },
        ),
        (
            "ListPush",
            VirStmt::ListPush {
                target: "xs".to_string(),
                elem: VirExpr::U64Lit(0),
            },
        ),
    ] {
        let m = single_fn_module(VirFn {
            is_pub: true,
            name: "f_stmt".to_string(),
            params: vec![],
            ret_ty: VirType::u64(),
            body: VirExpr::Block {
                stmts: vec![stmt],
                tail: Some(Box::new(VirExpr::U64Lit(0))),
            },
        });
        let err = emit_c11_header(&m, &opts).unwrap_err();
        assert!(
            matches!(err, C11CodegenError::UnsupportedStmt { .. }),
            "expected UnsupportedStmt for {label}, got {err:?}"
        );
    }

    // 5. Unsupported expressions: ContainerOp, Unary::Neg, OldBase, IntLit, I64Lit, I128Lit, ListLit, MapLit
    for (label, expr) in [
        (
            "ContainerOp",
            VirExpr::ContainerOp(VirContainerOp::ListIsEmpty(Box::new(VirExpr::U64Lit(0)))),
        ),
        (
            "Unary::Neg",
            VirExpr::Unary {
                op: VirUnaryOp::Neg,
                operand_ty: VirType::u64(),
                expr: Box::new(VirExpr::U64Lit(1)),
            },
        ),
        ("OldBase", VirExpr::OldBase("x".to_string())),
        ("IntLit", VirExpr::IntLit("1".to_string())),
        ("I64Lit", VirExpr::I64Lit(1)),
        ("I128Lit", VirExpr::I128Lit(1)),
        (
            "ListLit",
            VirExpr::ListLit {
                elem_ty: VirType::u64(),
                items: vec![],
            },
        ),
        (
            "MapLit",
            VirExpr::MapLit {
                key_ty: VirType::u64(),
                val_ty: VirType::u64(),
                entries: vec![],
            },
        ),
    ] {
        let m = single_fn_module(VirFn {
            is_pub: true,
            name: "f_expr".to_string(),
            params: vec![],
            ret_ty: VirType::u64(),
            body: expr,
        });
        let err = emit_c11_header(&m, &opts).unwrap_err();
        assert!(
            matches!(err, C11CodegenError::UnsupportedExpr { .. }),
            "expected UnsupportedExpr for {label}, got {err:?}"
        );
    }

    // 6. Unsupported patterns: IntLit, I64Lit, I128Lit
    for (label, pat) in [
        ("PatInt", VirPattern::IntLit("1".to_string())),
        ("PatI64", VirPattern::I64Lit(1)),
        ("PatI128", VirPattern::I128Lit(1)),
    ] {
        let m = single_fn_module(VirFn {
            is_pub: true,
            name: "f_pat".to_string(),
            params: vec![VirParam {
                name: "x".to_string(),
                ty: VirType::u64(),
                mode: VirPassMode::ByVal,
            }],
            ret_ty: VirType::u64(),
            body: VirExpr::Match {
                scrutinee: Box::new(VirExpr::Var("x".to_string())),
                arms: vec![vouch_vir::VirMatchArm {
                    pattern: pat,
                    guard: None,
                    body: VirExpr::U64Lit(1),
                }],
            },
        });
        let err = emit_c11_header(&m, &opts).unwrap_err();
        assert!(
            matches!(err, C11CodegenError::UnsupportedPattern { .. }),
            "expected UnsupportedPattern for {label}, got {err:?}"
        );
    }

    // 7. EmptyEnum
    let m_empty_enum = VirModule::new(
        vec![],
        vec![VirEnumDecl {
            is_pub: true,
            name: "Never".to_string(),
            variants: vec![],
        }],
        vec![],
    );
    assert!(matches!(
        emit_c11_header(&m_empty_enum, &opts).unwrap_err(),
        C11CodegenError::EmptyEnum { .. }
    ));

    // 8. CyclicValueLayout
    let m_cycle = VirModule::new(
        vec![
            VirStructDecl {
                is_pub: true,
                name: "NodeA".to_string(),
                fields: vec![("b".to_string(), VirType::Struct("NodeB".to_string()))],
            },
            VirStructDecl {
                is_pub: true,
                name: "NodeB".to_string(),
                fields: vec![("a".to_string(), VirType::Struct("NodeA".to_string()))],
            },
        ],
        vec![],
        vec![],
    );
    assert!(matches!(
        emit_c11_header(&m_cycle, &opts).unwrap_err(),
        C11CodegenError::CyclicValueLayout { .. }
    ));

    // 9. InvalidPrefix
    let m_ok = VirModule::new(vec![], vec![], vec![]);
    for bad_prefix in [
        "", "1bad", "__bad", "_Bad", "int", "bool", "NULL", "foo-bar",
    ] {
        let err = emit_c11_header(&m_ok, &C11CodegenOptions { prefix: bad_prefix }).unwrap_err();
        assert!(
            matches!(err, C11CodegenError::InvalidPrefix { .. }),
            "expected InvalidPrefix for '{bad_prefix}', got {err:?}"
        );
    }

    // 10. SymbolCollision: public function colliding with a built-in helper or type `_eq_` fn
    let m_collision = VirModule::new(
        vec![VirStructDecl {
            is_pub: true,
            name: "Foo".to_string(),
            fields: vec![("x".to_string(), VirType::u64())],
        }],
        vec![],
        vec![VirFn {
            is_pub: true,
            name: "eq_Foo".to_string(),
            params: vec![],
            ret_ty: VirType::Bool,
            body: VirExpr::BoolLit(true),
        }],
    );
    assert!(matches!(
        emit_c11_header(&m_collision, &opts).unwrap_err(),
        C11CodegenError::SymbolCollision { .. }
    ));

    // 11. UnknownCallee
    let m_unknown_callee = single_fn_module(VirFn {
        is_pub: true,
        name: "caller".to_string(),
        params: vec![],
        ret_ty: VirType::u64(),
        body: VirExpr::Call {
            callee: "missing_fn".to_string(),
            args: vec![],
        },
    });
    assert!(matches!(
        emit_c11_header(&m_unknown_callee, &opts).unwrap_err(),
        C11CodegenError::UnknownCallee { .. }
    ));

    // 12. UnknownCheckedPred
    let m_unknown_pred = single_fn_module(VirFn {
        is_pub: true,
        name: "bad_chk".to_string(),
        params: vec![VirParam {
            name: "x".to_string(),
            ty: VirType::Checked {
                inner: Box::new(VirType::u64()),
                pred_fn: "no_such_pred".to_string(),
            },
            mode: VirPassMode::ByVal,
        }],
        ret_ty: VirType::u64(),
        body: VirExpr::U64Lit(0),
    });
    assert!(matches!(
        emit_c11_header(&m_unknown_pred, &opts).unwrap_err(),
        C11CodegenError::UnknownCheckedPred { .. }
    ));
}

// =============================================================================
// RB-04: Full-feature compile & execute under strict warnings (`clang` + `gcc`)
// =============================================================================

#[test]
fn rb04_full_feature_strict_warnings_shadow_conversion_pedantic_and_frame_size() {
    // Compile a rich Vouch module through front -> SIR -> VIR -> Route B C11.
    let vch_src = r#"
pub struct EmptyRec {}

pub struct Pair {
    flag: bool,
    int: u64,
    default: u64,
}

pub enum Msg {
    Nothing,
    Scalar(u64),
    Nested(Option<(Pair, bool)>),
    default(Pair),
}

spec is_pos_u64(x: u64) -> bool {
    x > 0u64
}

pub total fn valid_pair(p: Pair) -> bool {
    p.flag && p.int > 0u64
}

pub type PosU64 = Checked<u64, is_pos_u64>
pub type ValidPair = Checked<Pair, valid_pair>

pub total fn make_unit(unused_u64: u64, unused_pair: Pair) -> () {
    let _ = 1u64 + 2u64;
    let unused_local: u64 = 99u64;
    ()
}

pub total fn check_pos(x: u64) -> Option<PosU64> {
    PosU64::check(x)
}

pub total fn read_pos(p: PosU64) -> u64 {
    p.value()
}

pub total fn check_valid_pair(p: Pair) -> Option<ValidPair> {
    ValidPair::check(p)
}

pub total fn read_valid_pair_sum(vp: ValidPair) -> u64 {
    let inner = vp.value();
    inner.int + inner.default
}

pub total fn safe_div_or(x: u64) -> bool {
    x == 0u64 || 100u64 / x > 0u64
}

pub total fn safe_and_block(x: u64) -> bool {
    x != 0u64 && {
        let q = 100u64 / x;
        q > 5u64
    }
}

pub total fn expr_pos_control(a: u64, b: bool) -> u64 {
    let v = (if b { a + 10u64 } else { a + 20u64 })
        + match a {
            0u64 => 1u64,
            n if n > 10u64 => n + 2u64,
            n if n > 5u64 => n + 1u64,
            _ => 7u64,
        };
    v
}

pub total fn early_return_in_expr(x: u64) -> u64 {
    let bonus = if x == 0u64 {
        return 777u64;
    } else {
        x * 2u64
    };
    let extra = match x {
        1u64 => return 888u64,
        n => n + 1u64,
    };
    bonus + extra
}

pub total fn nested_match_and_guard(m: Msg, limit: u64) -> u64 {
    match m {
        Msg::Nothing => 0u64,
        Msg::Scalar(v) if v > limit => v - limit,
        Msg::Scalar(v) => v + 100u64,
        Msg::Nested(None) => 1u64,
        Msg::Nested(Some((p, true))) if p.int > limit => p.int + p.default,
        Msg::Nested(Some((p, _))) => p.default,
        Msg::default(p) => p.int * 3u64,
        _ => 999u64,
    }
}

pub total fn forward_even(n: u64) -> bool {
    if n == 0u64 {
        true
    } else {
        forward_odd(n - 1u64)
    }
}

pub total fn forward_odd(n: u64) -> bool {
    if n == 0u64 {
        false
    } else {
        forward_even(n - 1u64)
    }
}

pub total fn structural_eq_test(a: Pair, b: Pair, m1: Msg, m2: Msg) -> bool {
    a == b && m1 == m2 && make_unit(0u64, a) == ()
}
"#;

    let (_sm, sir_res) = compile_single("rb04_full.vch", vch_src);
    let sir = sir_res.expect("rb04_full.vch must compile");
    let mut vir = lower_sir_to_vir(&sir).expect("lower to VIR");

    // Also add a synthetic VIR function explicitly testing:
    //   - `let mut` local passed `ByRef` as arg 0 while arg 1 executes `Assign` mutating that local!
    //   - `let mut` scalar passed `ByVal` as arg 0 while arg 1 executes `Assign` mutating that local!
    //   - `CheckedFromProved` zero-overhead wrap!
    //   - Diverging `return` inside a `Call` argument list (after an earlier temp-allocating arg)!
    vir.functions.push(VirFn {
        is_pub: true,
        name: "pair_diff_byref".to_string(),
        params: vec![
            VirParam {
                name: "first".to_string(),
                ty: VirType::Struct("Pair".to_string()),
                mode: VirPassMode::ByRef,
            },
            VirParam {
                name: "second".to_string(),
                ty: VirType::Struct("Pair".to_string()),
                mode: VirPassMode::ByRef,
            },
        ],
        ret_ty: VirType::u64(),
        body: VirExpr::Binary {
            op: VirBinOp::Add,
            operand_ty: VirType::u64(),
            lhs: Box::new(VirExpr::Binary {
                op: VirBinOp::Mul,
                operand_ty: VirType::u64(),
                lhs: Box::new(VirExpr::FieldAccess {
                    base: Box::new(VirExpr::Var("first".to_string())),
                    field: "int".to_string(),
                }),
                rhs: Box::new(VirExpr::U64Lit(100)),
            }),
            rhs: Box::new(VirExpr::FieldAccess {
                base: Box::new(VirExpr::Var("second".to_string())),
                field: "int".to_string(),
            }),
        },
    });
    vir.functions.push(VirFn {
        is_pub: true,
        name: "mut_alias_snapshot_test".to_string(),
        params: vec![],
        ret_ty: VirType::u64(),
        body: VirExpr::Block {
            stmts: vec![
                VirStmt::Let {
                    name: "p".to_string(),
                    mutable: true,
                    ty: VirType::Struct("Pair".to_string()),
                    value: VirExpr::StructLit {
                        struct_name: "Pair".to_string(),
                        fields: vec![
                            ("flag".to_string(), VirExpr::BoolLit(true)),
                            ("int".to_string(), VirExpr::U64Lit(11)),
                            ("default".to_string(), VirExpr::U64Lit(0)),
                        ],
                    },
                },
                VirStmt::Let {
                    name: "x".to_string(),
                    mutable: true,
                    ty: VirType::u64(),
                    value: VirExpr::U64Lit(5),
                },
                VirStmt::Let {
                    name: "scalar_sum".to_string(),
                    mutable: false,
                    ty: VirType::u64(),
                    value: VirExpr::Binary {
                        op: VirBinOp::Add,
                        operand_ty: VirType::u64(),
                        lhs: Box::new(VirExpr::Var("x".to_string())),
                        rhs: Box::new(VirExpr::Block {
                            stmts: vec![VirStmt::Assign {
                                target: "x".to_string(),
                                value: VirExpr::U64Lit(50),
                            }],
                            tail: Some(Box::new(VirExpr::Var("x".to_string()))),
                        }),
                    },
                },
                // Unused let-mut that is assigned once (tests `-Wunused-but-set-variable` hygiene).
                VirStmt::Let {
                    name: "write_only".to_string(),
                    mutable: true,
                    ty: VirType::u64(),
                    value: VirExpr::U64Lit(1),
                },
                VirStmt::Assign {
                    target: "write_only".to_string(),
                    value: VirExpr::U64Lit(2),
                },
            ],
            tail: Some(Box::new(VirExpr::Binary {
                op: VirBinOp::Add,
                operand_ty: VirType::u64(),
                lhs: Box::new(VirExpr::Call {
                    callee: "pair_diff_byref".to_string(),
                    args: vec![
                        VirCallArg::by_ref(VirExpr::Var("p".to_string())),
                        VirCallArg::by_ref(VirExpr::Block {
                            stmts: vec![VirStmt::Assign {
                                target: "p".to_string(),
                                value: VirExpr::StructLit {
                                    struct_name: "Pair".to_string(),
                                    fields: vec![
                                        ("flag".to_string(), VirExpr::BoolLit(true)),
                                        ("int".to_string(), VirExpr::U64Lit(22)),
                                        ("default".to_string(), VirExpr::U64Lit(0)),
                                    ],
                                },
                            }],
                            tail: Some(Box::new(VirExpr::Var("p".to_string()))),
                        }),
                    ],
                }),
                rhs: Box::new(VirExpr::Var("scalar_sum".to_string())),
            })),
        },
    });
    vir.functions.push(VirFn {
        is_pub: true,
        name: "diverging_call_arg_test".to_string(),
        params: vec![VirParam {
            name: "flag".to_string(),
            ty: VirType::Bool,
            mode: VirPassMode::ByVal,
        }],
        ret_ty: VirType::u64(),
        body: VirExpr::If {
            cond: Box::new(VirExpr::Var("flag".to_string())),
            then_branch: Box::new(VirExpr::Call {
                callee: "pair_diff_byref".to_string(),
                args: vec![
                    VirCallArg::by_ref(VirExpr::StructLit {
                        struct_name: "Pair".to_string(),
                        fields: vec![
                            ("flag".to_string(), VirExpr::BoolLit(true)),
                            ("int".to_string(), VirExpr::U64Lit(1)),
                            ("default".to_string(), VirExpr::U64Lit(2)),
                        ],
                    }),
                    VirCallArg::by_ref(VirExpr::Return(Box::new(VirExpr::U64Lit(321)))),
                ],
            }),
            else_branch: Some(Box::new(VirExpr::U64Lit(123))),
        },
    });

    let out = emit_c11_header(&vir, &C11CodegenOptions { prefix: "full" })
        .expect("RB-04 Route B header generation must succeed");
    assert_eq!(out.abi_version, C11_ABI_VERSION);
    assert_eq!(out.prefix, "full");
    // Verify `spec is_pos_u64` normalized its Checked slug to `checked_is_pos_u64_u64` (not `__body`).
    assert!(
        out.header.contains("full_checked_is_pos_u64_u64_t"),
        "expected normalized spec predicate slug in header:\n{}",
        out.header
    );
    assert!(
        out.header.contains("full_checked_is_pos_u64_u64_check"),
        "expected Checked constructor helper in header"
    );
    assert!(
        out.header.contains("Security boundary: C11 Checked<T, P>"),
        "expected Checked encapsulation boundary notice in header"
    );
    // Ensure zero GCC statement-expressions `({`.
    assert!(
        !out.header.contains("({"),
        "Route B ISO C11 header must never emit GNU statement-expressions"
    );

    let dir = Scratch::new("rb04");
    fs::write(dir.path("full_prod.h"), &out.header).unwrap();

    // Pre-declare conflicting file-scope globals AND `#include <math.h>` to prove `-Wshadow` never fires!
    let c_driver = r#"
#include <math.h>

static int a = 1;
static int b = 2;
static int s = 3;
static int r = 4;
static int set = 5;
static int c = 6;
static int w = 7;
static int h = 8;
static int i = 9;
/* `y1` is declared by POSIX `<math.h>` on macOS/Linux; test no shadow against it too. */

#include "full_prod.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

int main(void) {
    assert(a + b + s + r + set + c + w + h + i == 45);
    (void)sin(0.0);

    // 1. Unit & unused params/locals
    full_Pair_t p1 = { .flag = true, .int_ = UINT64_C(7), .default_ = UINT64_C(3) };
    full_unit_t u = full_make_unit(UINT64_C(123), &p1);
    full_unit_t u2 = { ._unit = (uint8_t)0u };
    assert(full_eq_unit(&u, &u2));

    // 2. Checked<u64, spec is_pos_u64> and Checked<Pair, valid_pair>
    full_opt_checked_is_pos_u64_u64_t c0 = full_check_pos(UINT64_C(0));
    assert(!c0.is_some);
    full_opt_checked_is_pos_u64_u64_t c5 = full_check_pos(UINT64_C(5));
    assert(c5.is_some);
    assert(full_read_pos(c5.value) == UINT64_C(5));
    // Direct external helper call:
    full_opt_checked_is_pos_u64_u64_t ext_c = full_checked_is_pos_u64_u64_check(UINT64_C(9));
    assert(ext_c.is_some && ext_c.value.value == UINT64_C(9));

    full_Pair_t bad_p = { .flag = false, .int_ = UINT64_C(7), .default_ = UINT64_C(3) };
    full_opt_checked_valid_pair_Pair_t vp_bad = full_check_valid_pair(&bad_p);
    assert(!vp_bad.is_some);
    full_opt_checked_valid_pair_Pair_t vp_ok = full_check_valid_pair(&p1);
    assert(vp_ok.is_some);
    assert(full_read_valid_pair_sum(&vp_ok.value) == UINT64_C(10));

    // 3. Short-circuit `||` and `&&` (must NOT trap on div-by-zero when x == 0!)
    assert(full_safe_div_or(UINT64_C(0)) == true);
    assert(full_safe_div_or(UINT64_C(50)) == true);
    assert(full_safe_div_or(UINT64_C(200)) == false);
    assert(full_safe_and_block(UINT64_C(0)) == false);
    assert(full_safe_and_block(UINT64_C(10)) == true);
    assert(full_safe_and_block(UINT64_C(50)) == false);

    // 4. Expression-position if/else & guarded match with fallback
    assert(full_expr_pos_control(UINT64_C(0), true) == UINT64_C(11));   // 10 + 1
    assert(full_expr_pos_control(UINT64_C(12), true) == UINT64_C(36));  // 22 + 14
    assert(full_expr_pos_control(UINT64_C(8), false) == UINT64_C(37));  // 28 + 9
    assert(full_expr_pos_control(UINT64_C(3), false) == UINT64_C(30));  // 23 + 7

    // 5. Early return inside subexpressions
    assert(full_early_return_in_expr(UINT64_C(0)) == UINT64_C(777));
    assert(full_early_return_in_expr(UINT64_C(1)) == UINT64_C(888));
    assert(full_early_return_in_expr(UINT64_C(4)) == UINT64_C(13)); // 8 + 5

    // 6. Nested Enum/Option/Tuple match + guards + inactive union safety
    full_Msg_t m_nothing = { .tag = FULL_MSG_NOTHING, .data = { .Scalar = UINT64_C(0) } };
    full_Msg_t m_sc_hi = { .tag = FULL_MSG_SCALAR, .data = { .Scalar = UINT64_C(25) } };
    full_Msg_t m_sc_lo = { .tag = FULL_MSG_SCALAR, .data = { .Scalar = UINT64_C(5) } };
    full_Msg_t m_nest_none = {
        .tag = FULL_MSG_NESTED,
        .data = { .Nested = { .is_some = false, .value = { .f0 = p1, .f1 = false } } }
    };
    full_Msg_t m_nest_hi = {
        .tag = FULL_MSG_NESTED,
        .data = { .Nested = { .is_some = true, .value = { .f0 = p1, .f1 = true } } }
    };
    full_Msg_t m_nest_lo = {
        .tag = FULL_MSG_NESTED,
        .data = { .Nested = { .is_some = true, .value = { .f0 = p1, .f1 = false } } }
    };
    full_Msg_t m_def = { .tag = FULL_MSG_DEFAULT, .data = { .default_ = p1 } };

    assert(full_nested_match_and_guard(&m_nothing, UINT64_C(10)) == UINT64_C(0));
    assert(full_nested_match_and_guard(&m_sc_hi, UINT64_C(10)) == UINT64_C(15));
    assert(full_nested_match_and_guard(&m_sc_lo, UINT64_C(10)) == UINT64_C(105));
    assert(full_nested_match_and_guard(&m_nest_none, UINT64_C(5)) == UINT64_C(1));
    assert(full_nested_match_and_guard(&m_nest_hi, UINT64_C(5)) == UINT64_C(10));
    assert(full_nested_match_and_guard(&m_nest_hi, UINT64_C(10)) == UINT64_C(3)); // guard fails -> falls back!
    assert(full_nested_match_and_guard(&m_nest_lo, UINT64_C(5)) == UINT64_C(3));
    assert(full_nested_match_and_guard(&m_def, UINT64_C(5)) == UINT64_C(21));

    // 7. Forward mutual recursion
    assert(full_forward_even(UINT64_C(6)) == true);
    assert(full_forward_even(UINT64_C(7)) == false);
    assert(full_forward_odd(UINT64_C(7)) == true);

    // 8. Structural equality ignores struct padding and inactive union bytes!
    full_Pair_t pad_a;
    full_Pair_t pad_b;
    memset(&pad_a, 0xAA, sizeof(pad_a));
    memset(&pad_b, 0x55, sizeof(pad_b));
    pad_a.flag = true; pad_a.int_ = UINT64_C(42); pad_a.default_ = UINT64_C(9);
    pad_b.flag = true; pad_b.int_ = UINT64_C(42); pad_b.default_ = UINT64_C(9);

    full_Msg_t union_a;
    full_Msg_t union_b;
    memset(&union_a, 0xAA, sizeof(union_a));
    memset(&union_b, 0x55, sizeof(union_b));
    union_a.tag = FULL_MSG_NOTHING;
    union_b.tag = FULL_MSG_NOTHING;
    assert(full_structural_eq_test(&pad_a, &pad_b, &union_a, &union_b) == true);

    // 9. `let mut` ByRef + ByVal snapshot protection when a later arg assigns!
    // first.int = 11, second.int = 22 => 11*100 + 22 = 1122; scalar_sum = 5 + 50 = 55 => total 1177!
    assert(full_mut_alias_snapshot_test() == UINT64_C(1177));

    // 10. Diverging Call argument
    assert(full_diverging_call_arg_test(true) == UINT64_C(321));
    assert(full_diverging_call_arg_test(false) == UINT64_C(123));

    printf("RB04_FULL_FEATURE_OK\n");
    return 0;
}
"#;

    for (idx, compiler) in detect_c11_compilers().iter().enumerate() {
        let out_o0 =
            compile_and_run_strict(&dir, compiler, &format!("driver_o0_{idx}.c"), &[], c_driver);
        assert!(out_o0.contains("RB04_FULL_FEATURE_OK"));

        let out_o2 = compile_and_run_strict(
            &dir,
            compiler,
            &format!("driver_o2_{idx}.c"),
            &["-O2", "-Wframe-larger-than=512"],
            c_driver,
        );
        assert!(out_o2.contains("RB04_FULL_FEATURE_OK"));
    }
}

// =============================================================================
// RB-05: CheckedU64 & safety-boundary traps (all 7 classes + default abort())
// =============================================================================

#[test]
fn rb05_checked_u64_and_safety_boundary_traps() {
    let vch_src = r#"
pub struct BoxU64 {
    val: u64,
}

pub enum Tag2 {
    Alpha,
    Beta(u64),
}

pub total fn is_ok_box(b: BoxU64) -> bool {
    b.val > 0u64
}

pub type OkBox = Checked<BoxU64, is_ok_box>

pub total fn add_u64(a: u64, b: u64) -> u64 { a + b }
pub total fn sub_u64(a: u64, b: u64) -> u64 { a - b }
pub total fn mul_u64(a: u64, b: u64) -> u64 { a * b }
pub total fn div_u64(a: u64, b: u64) -> u64 { a / b }
pub total fn rem_u64(a: u64, b: u64) -> u64 { a % b }
pub total fn read_box(b: BoxU64) -> u64 { b.val }
pub total fn check_box(b: BoxU64) -> Option<OkBox> { OkBox::check(b) }
pub total fn match_tag(t: Tag2) -> u64 {
    match t {
        Tag2::Alpha => 1u64,
        Tag2::Beta(v) => v,
    }
}
"#;

    let (_sm, sir_res) = compile_single("rb05_traps.vch", vch_src);
    let sir = sir_res.expect("rb05_traps.vch must compile");
    let vir = lower_sir_to_vir(&sir).expect("lower to VIR");
    let out = emit_c11_header(&vir, &C11CodegenOptions { prefix: "trap" })
        .expect("RB-05 header emission must succeed");

    let dir = Scratch::new("rb05");
    fs::write(dir.path("trap_prod.h"), &out.header).unwrap();

    // Part 1: Override `VOUCH_C11_TRAP()` with `longjmp` and catch ALL 7 trap classes cleanly
    // in a single process (note: zero `<stdlib.h>` needed when VOUCH_C11_TRAP is overridden!).
    let longjmp_driver = r#"
#include <setjmp.h>

static jmp_buf g_trap_env;
static int g_trap_count = 0;

#define VOUCH_C11_TRAP() do { ++g_trap_count; longjmp(g_trap_env, 1); } while (0)

#include "trap_prod.h"
#include <assert.h>
#include <stdio.h>

#define EXPECT_TRAP(expr) do { \
    int prev = g_trap_count; \
    if (setjmp(g_trap_env) == 0) { \
        (void)(expr); \
        assert(0); \
    } \
    assert(g_trap_count == prev + 1); \
} while (0)

int main(void) {
    // 1. u64 addition overflow
    EXPECT_TRAP(trap_add_u64(UINT64_MAX, UINT64_C(1)));

    // 2. u64 subtraction underflow
    EXPECT_TRAP(trap_sub_u64(UINT64_C(0), UINT64_C(1)));

    // 3. u64 multiplication overflow
    EXPECT_TRAP(trap_mul_u64(UINT64_MAX, UINT64_C(2)));

    // 4. u64 division by zero
    EXPECT_TRAP(trap_div_u64(UINT64_C(10), UINT64_C(0)));

    // 5. u64 remainder by zero
    EXPECT_TRAP(trap_rem_u64(UINT64_C(10), UINT64_C(0)));

    // 6. ByRef NULL pointer input (both normal function and Checked helper)
    EXPECT_TRAP(trap_read_box(NULL));
    EXPECT_TRAP(trap_checked_is_ok_box_BoxU64_check(NULL));

    // 7. External caller constructing invalid Enum.tag
    trap_Tag2_t bogus = { .tag = (trap_Tag2_tag_t)99, .data = { .Beta = UINT64_C(0) } };
    EXPECT_TRAP(trap_match_tag(&bogus));

    // Verify normal non-trapping boundary values succeed cleanly!
    assert(trap_add_u64(UINT64_MAX, UINT64_C(0)) == UINT64_MAX);
    assert(trap_sub_u64(UINT64_C(5), UINT64_C(5)) == UINT64_C(0));
    assert(trap_mul_u64(UINT64_MAX, UINT64_C(1)) == UINT64_MAX);
    assert(trap_mul_u64(UINT64_MAX, UINT64_C(0)) == UINT64_C(0));
    assert(trap_div_u64(UINT64_C(10), UINT64_C(3)) == UINT64_C(3));
    assert(trap_rem_u64(UINT64_C(10), UINT64_C(3)) == UINT64_C(1));

    assert(g_trap_count == 8);
    printf("RB05_LONGJMP_TRAPS_OK count=%d\n", g_trap_count);
    return 0;
}
"#;

    let compilers = detect_c11_compilers();
    let stdout =
        compile_and_run_strict(&dir, &compilers[0], "longjmp_driver.c", &[], longjmp_driver);
    assert!(stdout.contains("RB05_LONGJMP_TRAPS_OK count=8"));

    // Part 2: Default `VOUCH_C11_TRAP()` (`abort()`) in subprocess must terminate via SIGABRT!
    let abort_driver = r#"
#include "trap_prod.h"
#include <string.h>

int main(int argc, char **argv) {
    if (argc < 2) {
        return 0;
    }
    if (strcmp(argv[1], "overflow") == 0) {
        volatile uint64_t r = trap_add_u64(UINT64_MAX, UINT64_C(1));
        (void)r;
    } else if (strcmp(argv[1], "divzero") == 0) {
        volatile uint64_t r = trap_div_u64(UINT64_C(42), UINT64_C(0));
        (void)r;
    }
    return 0;
}
"#;
    let c_path = dir.path("abort_driver.c");
    let bin_path = dir.path("abort_driver_bin");
    fs::write(&c_path, abort_driver).unwrap();
    let cc_out = Command::new(&compilers[0])
        .args([
            "-std=c11",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-Wshadow",
            "-Wconversion",
            "-Wpedantic",
            "-I",
        ])
        .arg(&dir.0)
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("compile abort driver");
    assert!(
        cc_out.status.success(),
        "abort driver failed to compile: {}",
        String::from_utf8_lossy(&cc_out.stderr)
    );

    for mode in ["overflow", "divzero"] {
        let res = Command::new(&bin_path)
            .arg(mode)
            .output()
            .expect("run abort driver");
        assert!(
            !res.status.success(),
            "expected default VOUCH_C11_TRAP() ({mode}) to abort process"
        );
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            assert_eq!(
                res.status.signal(),
                Some(6),
                "expected SIGABRT (6) for {mode}, got status={:?}",
                res.status
            );
        }
    }
}
