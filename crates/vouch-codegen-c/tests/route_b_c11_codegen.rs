#![forbid(unsafe_code)]
//! Route B v0/v1 (`emit_c11_header`) verification suite:
//! - RB-02: Complete fail-closed rejection matrix across all unsupported Route B v1 / v2-deferred VIR constructs.
//! - RB-04: Strict warnings (`-std=c11 -Wall -Wextra -Werror -Wshadow -Wconversion -Wpedantic`
//!   + `-O2 -Wframe-larger-than=512`) & full-feature compile/run test (`clang` + GNU `gcc`).
//! - RB-05: CheckedU64 & safety-boundary trap tests (all 7 classes via custom `longjmp`
//!   `VOUCH_C11_TRAP()`, plus default `abort()` subprocess `SIGABRT` verification).
//! - RB-08: Checked `Int` (`i64`) arithmetic, all signed trap classes (`+`, `-`, `*`, `/`, `%`, unary `-`),
//!   folded `-9223372036854775808`, patterns, and `IntOutOfI64Range` fail-closed compile errors.
//! - RB-09: Read-only `List<T>` slices (`len`, `is_empty`, `get`, `contains`, `sum`, empty `[]`, `==`),
//!   bounded `for` loops with `break`/`continue`/nested loops/`forall`/`exists`, NULL-`data` traps,
//!   and mini `ui_layout` Flex 1D solver under `-Wframe-larger-than=512`.
//! - RB-10: Fixed-value `inout` (`InOutMut -> T *`), nested `inout` forwarding, local `let mut` passed `inout`,
//!   aliasing snapshot safety, NULL `inout` pointer trap, and fail-closed rejection of `inout List<T>` /
//!   `DeltaMapMut` / `CowStageMut` / `@verify`.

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

    // 1. Unsupported types in Route B v1: CheckedI128, Map<K, V>
    for (name, ty) in [
        ("i128", VirType::i128()),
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

    // 2. Unsupported pass modes: DeltaMapMut, CowStageMut, and InOutMut on List/Map
    for (label, ty, mode) in [
        ("DeltaMapMut", VirType::u64(), VirPassMode::DeltaMapMut),
        ("CowStageMut", VirType::u64(), VirPassMode::CowStageMut),
        (
            "InOutMut_List",
            VirType::List(Box::new(VirType::u64())),
            VirPassMode::InOutMut,
        ),
        (
            "InOutMut_Map",
            VirType::Map(Box::new(VirType::u64()), Box::new(VirType::u64())),
            VirPassMode::InOutMut,
        ),
    ] {
        let m = single_fn_module(VirFn {
            is_pub: true,
            name: "f_mode".to_string(),
            params: vec![VirParam {
                name: "x".to_string(),
                ty: ty.clone(),
                mode,
            }],
            ret_ty: VirType::u64(),
            body: VirExpr::U64Lit(0),
        });
        let err = emit_c11_header(&m, &opts).unwrap_err();
        assert!(
            matches!(err, C11CodegenError::UnsupportedPassMode { .. }),
            "expected UnsupportedPassMode for {label}, got {err:?}"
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

    // 4. Unsupported statements: ForMap, MapSet, MapRemove, ListPush, Break/Continue outside loop
    for (label, stmt) in [
        (
            "ForMap",
            VirStmt::ForMap {
                key_pat: VirPattern::Wildcard,
                val_pat: VirPattern::Wildcard,
                map: VirExpr::U64Lit(0),
                body: vec![],
            },
        ),
        ("Break_outside_loop", VirStmt::Break),
        ("Continue_outside_loop", VirStmt::Continue),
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

    // 5. Unsupported expressions: allocating/closure/map ContainerOps, Unary::Neg on u64,
    //    OldBase, I128Lit, non-empty ListLit, MapLit
    for (label, expr) in [
        (
            "ContainerOp::ListConcat",
            VirExpr::ContainerOp(VirContainerOp::ListConcat {
                lhs: Box::new(VirExpr::ListLit {
                    elem_ty: VirType::u64(),
                    items: vec![],
                }),
                rhs: Box::new(VirExpr::ListLit {
                    elem_ty: VirType::u64(),
                    items: vec![],
                }),
            }),
        ),
        (
            "ContainerOp::ListPush",
            VirExpr::ContainerOp(VirContainerOp::ListPush {
                list: Box::new(VirExpr::ListLit {
                    elem_ty: VirType::u64(),
                    items: vec![],
                }),
                elem: Box::new(VirExpr::U64Lit(1)),
            }),
        ),
        (
            "ContainerOp::ListMap",
            VirExpr::ContainerOp(VirContainerOp::ListMap {
                list: Box::new(VirExpr::ListLit {
                    elem_ty: VirType::u64(),
                    items: vec![],
                }),
                param_name: "x".to_string(),
                param_ty: VirType::u64(),
                body: Box::new(VirExpr::Var("x".to_string())),
            }),
        ),
        (
            "ContainerOp::ListFilter",
            VirExpr::ContainerOp(VirContainerOp::ListFilter {
                list: Box::new(VirExpr::ListLit {
                    elem_ty: VirType::u64(),
                    items: vec![],
                }),
                param_name: "x".to_string(),
                param_ty: VirType::u64(),
                body: Box::new(VirExpr::BoolLit(true)),
            }),
        ),
        (
            "ContainerOp::ListFold",
            VirExpr::ContainerOp(VirContainerOp::ListFold {
                list: Box::new(VirExpr::ListLit {
                    elem_ty: VirType::u64(),
                    items: vec![],
                }),
                init: Box::new(VirExpr::U64Lit(0)),
                acc_name: "acc".to_string(),
                acc_ty: VirType::u64(),
                elem_name: "x".to_string(),
                elem_ty: VirType::u64(),
                body: Box::new(VirExpr::Var("acc".to_string())),
            }),
        ),
        (
            "ContainerOp::MapIsEmpty",
            VirExpr::ContainerOp(VirContainerOp::MapIsEmpty(Box::new(VirExpr::U64Lit(0)))),
        ),
        (
            "Unary::Neg_u64",
            VirExpr::Unary {
                op: VirUnaryOp::Neg,
                operand_ty: VirType::u64(),
                expr: Box::new(VirExpr::U64Lit(1)),
            },
        ),
        ("OldBase", VirExpr::OldBase("x".to_string())),
        ("I128Lit", VirExpr::I128Lit(1)),
        (
            "NonEmptyListLit",
            VirExpr::ListLit {
                elem_ty: VirType::u64(),
                items: vec![VirExpr::U64Lit(1)],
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

    // 6. Unsupported patterns: I128Lit
    let m_pat_i128 = single_fn_module(VirFn {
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
                pattern: VirPattern::I128Lit(1),
                guard: None,
                body: VirExpr::U64Lit(1),
            }],
        },
    });
    assert!(matches!(
        emit_c11_header(&m_pat_i128, &opts).unwrap_err(),
        C11CodegenError::UnsupportedPattern { .. }
    ));

    // 6b. Out-of-i64-range IntLit expression & pattern -> IntOutOfI64Range
    for bad_lit in ["9223372036854775808", "-9223372036854775809"] {
        let m_oob_expr = single_fn_module(VirFn {
            is_pub: true,
            name: "f_oob".to_string(),
            params: vec![],
            ret_ty: VirType::big_int(),
            body: VirExpr::IntLit(bad_lit.to_string()),
        });
        assert!(matches!(
            emit_c11_header(&m_oob_expr, &opts).unwrap_err(),
            C11CodegenError::IntOutOfI64Range { .. }
        ));

        let m_oob_pat = single_fn_module(VirFn {
            is_pub: true,
            name: "f_oob_pat".to_string(),
            params: vec![VirParam {
                name: "x".to_string(),
                ty: VirType::big_int(),
                mode: VirPassMode::ByRef,
            }],
            ret_ty: VirType::big_int(),
            body: VirExpr::Match {
                scrutinee: Box::new(VirExpr::Var("x".to_string())),
                arms: vec![vouch_vir::VirMatchArm {
                    pattern: VirPattern::IntLit(bad_lit.to_string()),
                    guard: None,
                    body: VirExpr::IntLit("0".to_string()),
                }],
            },
        });
        assert!(matches!(
            emit_c11_header(&m_oob_pat, &opts).unwrap_err(),
            C11CodegenError::IntOutOfI64Range { .. }
        ));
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

// =============================================================================
// RB-08: Checked `Int` (`i64`) arithmetic, all 6 signed trap classes, patterns,
//        folded `INT64_MIN`, & `IntOutOfI64Range` fail-closed compile error
// =============================================================================

#[test]
fn rb08_checked_i64_arithmetic_all_signed_traps_and_range_fail_closed() {
    let vch_src = r#"
pub total fn add_i(a: Int, b: Int) -> Int { a + b }
pub total fn sub_i(a: Int, b: Int) -> Int { a - b }
pub total fn mul_i(a: Int, b: Int) -> Int { a * b }
pub total fn div_i(a: Int, b: Int) -> Int { a / b }
pub total fn rem_i(a: Int, b: Int) -> Int { a % b }
pub total fn neg_i(a: Int) -> Int { -a }

pub total fn cmp_order(a: Int, b: Int) -> Int {
    if a < b { -1 } else if a > b { 1 } else { 0 }
}

pub total fn cmp_le_ge_eq_ne(a: Int, b: Int) -> bool {
    (a <= b || a >= b) && (a == b || a != b)
}

pub total fn min_i64_const() -> Int {
    -9223372036854775808
}

pub total fn max_i64_const() -> Int {
    9223372036854775807
}

pub total fn match_signed(x: Int) -> Int {
    match x {
        -9223372036854775808 => -100,
        -1 => -10,
        0 => 0,
        9223372036854775807 => 100,
        n => n,
    }
}
"#;

    let (_sm, sir_res) = compile_single("rb08_signed.vch", vch_src);
    let sir = sir_res.expect("rb08_signed.vch must compile");
    let mut vir = lower_sir_to_vir(&sir).expect("lower to VIR");

    // Also add a synthetic `VirIntRepr::CheckedI64` function + `VirPattern::I64Lit` to prove
    // both `BigInt` and `CheckedI64` lower identically to `<prefix>_int_t` ByVal with checked ops.
    vir.functions.push(VirFn {
        is_pub: true,
        name: "checked_i64_repr_fn".to_string(),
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
        body: VirExpr::Match {
            scrutinee: Box::new(VirExpr::Var("a".to_string())),
            arms: vec![
                vouch_vir::VirMatchArm {
                    pattern: VirPattern::I64Lit(i64::MIN),
                    guard: None,
                    body: VirExpr::I64Lit(-7),
                },
                vouch_vir::VirMatchArm {
                    pattern: VirPattern::Wildcard,
                    guard: None,
                    body: VirExpr::Binary {
                        op: VirBinOp::Sub,
                        operand_ty: VirType::i64(),
                        lhs: Box::new(VirExpr::Unary {
                            op: VirUnaryOp::Neg,
                            operand_ty: VirType::i64(),
                            expr: Box::new(VirExpr::Var("a".to_string())),
                        }),
                        rhs: Box::new(VirExpr::Var("b".to_string())),
                    },
                },
            ],
        },
    });

    let out = emit_c11_header(&vir, &C11CodegenOptions { prefix: "s64" })
        .expect("RB-08 header emission must succeed");
    assert!(out.header.contains("Route B v1"));
    assert!(out.header.contains("Finite-width boundary"));
    assert!(out.header.contains("S64_I64_CHECKED_ARITH_DEFINED"));
    assert!(out.header.contains("typedef int64_t s64_int_t;"));
    assert!(
        out.header
            .contains("(-INT64_C(9223372036854775807) - INT64_C(1))")
    );
    // Verify ByVal calling convention for Int params (not `const s64_int_t *`).
    assert!(
        out.header
            .contains("s64_int_t s64_add_i(s64_int_t _vouch_p_a, s64_int_t _vouch_p_b)")
    );

    // Fail-closed compile errors for out-of-range Int literals (including negated overflow).
    for bad_src in [
        "pub total fn too_big() -> Int { 9223372036854775808 }",
        "pub total fn too_small() -> Int { -9223372036854775809 }",
    ] {
        let (_sm2, sr2) = compile_single("oob.vch", bad_src);
        let v2 = lower_sir_to_vir(&sr2.unwrap()).unwrap();
        let err = emit_c11_header(&v2, &C11CodegenOptions { prefix: "s64" }).unwrap_err();
        assert!(
            matches!(err, C11CodegenError::IntOutOfI64Range { .. }),
            "expected IntOutOfI64Range for `{bad_src}`, got {err:?}"
        );
    }

    let dir = Scratch::new("rb08");
    fs::write(dir.path("s64_prod.h"), &out.header).unwrap();

    let longjmp_driver = r#"
#include <setjmp.h>

static jmp_buf g_trap_env;
static int g_trap_count = 0;

#define VOUCH_C11_TRAP() do { ++g_trap_count; longjmp(g_trap_env, 1); } while (0)

#include "s64_prod.h"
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
    const s64_int_t i_min = s64_min_i64_const();
    const s64_int_t i_max = s64_max_i64_const();
    assert(i_min == INT64_MIN);
    assert(i_max == INT64_MAX);

    // 1. Addition traps (overflow & underflow) + boundary passes
    EXPECT_TRAP(s64_add_i(i_max, INT64_C(1)));
    EXPECT_TRAP(s64_add_i(i_min, -INT64_C(1)));
    EXPECT_TRAP(s64_add_i(i_min, i_min));
    assert(s64_add_i(i_max, INT64_C(0)) == i_max);
    assert(s64_add_i(i_min, INT64_C(0)) == i_min);
    assert(s64_add_i(INT64_C(0), i_min) == i_min);
    assert(s64_add_i(i_min, i_max) == -INT64_C(1));

    // 2. Subtraction traps (underflow & overflow) + boundary passes
    EXPECT_TRAP(s64_sub_i(i_min, INT64_C(1)));
    EXPECT_TRAP(s64_sub_i(i_max, -INT64_C(1)));
    EXPECT_TRAP(s64_sub_i(INT64_C(0), i_min));
    EXPECT_TRAP(s64_sub_i(-INT64_C(2), i_max));
    assert(s64_sub_i(-INT64_C(1), i_min) == i_max);
    assert(s64_sub_i(-INT64_C(1), i_max) == i_min);
    assert(s64_sub_i(i_min, i_min) == INT64_C(0));

    // 3. Multiplication traps (all 4 sign quadrants + INT64_MIN * -1 & -1 * INT64_MIN)
    EXPECT_TRAP(s64_mul_i(i_min, -INT64_C(1)));
    EXPECT_TRAP(s64_mul_i(-INT64_C(1), i_min));
    EXPECT_TRAP(s64_mul_i(i_max, INT64_C(2)));
    EXPECT_TRAP(s64_mul_i(i_min, INT64_C(2)));
    EXPECT_TRAP(s64_mul_i(INT64_C(2), i_min));
    EXPECT_TRAP(s64_mul_i(-INT64_C(3), -INT64_C(3074457345618258603)));
    EXPECT_TRAP(s64_mul_i(INT64_C(3), -INT64_C(3074457345618258603)));
    EXPECT_TRAP(s64_mul_i(i_min, i_min));
    assert(s64_mul_i(i_min, INT64_C(1)) == i_min);
    assert(s64_mul_i(INT64_C(1), i_min) == i_min);
    assert(s64_mul_i(i_min, INT64_C(0)) == INT64_C(0));
    assert(s64_mul_i(INT64_C(0), i_min) == INT64_C(0));
    assert(s64_mul_i(INT64_C(2), -INT64_C(4611686018427387904)) == i_min);
    assert(s64_mul_i(-i_max, -INT64_C(1)) == i_max);
    assert(s64_mul_i(INT64_C(3), -INT64_C(3074457345618258602)) == -INT64_C(9223372036854775806));

    // 4. Division traps (INT64_MIN / -1 and div by 0) + truncated-toward-zero semantics
    EXPECT_TRAP(s64_div_i(i_min, -INT64_C(1)));
    EXPECT_TRAP(s64_div_i(INT64_C(42), INT64_C(0)));
    assert(s64_div_i(INT64_C(7), INT64_C(3)) == INT64_C(2));
    assert(s64_div_i(-INT64_C(7), INT64_C(3)) == -INT64_C(2));
    assert(s64_div_i(INT64_C(7), -INT64_C(3)) == -INT64_C(2));
    assert(s64_div_i(-INT64_C(7), -INT64_C(3)) == INT64_C(2));
    assert(s64_div_i(i_min, INT64_C(1)) == i_min);

    // 5. Remainder traps (INT64_MIN % -1 and rem by 0) + truncated-toward-zero semantics
    EXPECT_TRAP(s64_rem_i(i_min, -INT64_C(1)));
    EXPECT_TRAP(s64_rem_i(INT64_C(42), INT64_C(0)));
    assert(s64_rem_i(INT64_C(7), INT64_C(3)) == INT64_C(1));
    assert(s64_rem_i(-INT64_C(7), INT64_C(3)) == -INT64_C(1));
    assert(s64_rem_i(INT64_C(7), -INT64_C(3)) == INT64_C(1));
    assert(s64_rem_i(-INT64_C(7), -INT64_C(3)) == -INT64_C(1));

    // 6. Unary negation trap (-INT64_MIN)
    EXPECT_TRAP(s64_neg_i(i_min));
    assert(s64_neg_i(i_max) == -i_max);
    assert(s64_neg_i(-i_max) == i_max);
    assert(s64_neg_i(INT64_C(0)) == INT64_C(0));

    // 7. Comparisons, pattern matching, and CheckedI64 VIR repr
    assert(s64_cmp_order(-INT64_C(5), INT64_C(3)) == -INT64_C(1));
    assert(s64_cmp_order(INT64_C(3), -INT64_C(5)) == INT64_C(1));
    assert(s64_cmp_order(INT64_C(7), INT64_C(7)) == INT64_C(0));
    assert(s64_cmp_le_ge_eq_ne(i_min, i_max));
    assert(s64_match_signed(i_min) == -INT64_C(100));
    assert(s64_match_signed(-INT64_C(1)) == -INT64_C(10));
    assert(s64_match_signed(INT64_C(0)) == INT64_C(0));
    assert(s64_match_signed(i_max) == INT64_C(100));
    assert(s64_match_signed(INT64_C(19)) == INT64_C(19));
    assert(s64_checked_i64_repr_fn(i_min, INT64_C(0)) == -INT64_C(7));
    assert(s64_checked_i64_repr_fn(INT64_C(10), INT64_C(3)) == -INT64_C(13));

    assert(g_trap_count == 20);
    printf("RB08_SIGNED_TRAPS_OK count=%d\n", g_trap_count);
    return 0;
}
"#;

    for (idx, compiler) in detect_c11_compilers().iter().enumerate() {
        let out_o2 = compile_and_run_strict(
            &dir,
            compiler,
            &format!("rb08_driver_{idx}.c"),
            &["-O2", "-Wframe-larger-than=512"],
            longjmp_driver,
        );
        assert!(out_o2.contains("RB08_SIGNED_TRAPS_OK count=20"));
    }

    // Default `VOUCH_C11_TRAP()` (`abort()`) must raise SIGABRT on signed overflow / -INT64_MIN.
    let abort_driver = r#"
#include "s64_prod.h"
#include <string.h>

int main(int argc, char **argv) {
    if (argc < 2) { return 0; }
    if (strcmp(argv[1], "neg_min") == 0) {
        volatile s64_int_t r = s64_neg_i(INT64_MIN);
        (void)r;
    } else if (strcmp(argv[1], "div_min") == 0) {
        volatile s64_int_t r = s64_div_i(INT64_MIN, -INT64_C(1));
        (void)r;
    }
    return 0;
}
"#;
    let compilers = detect_c11_compilers();
    let c_path = dir.path("rb08_abort.c");
    let bin_path = dir.path("rb08_abort_bin");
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
        .expect("compile rb08 abort driver");
    assert!(
        cc_out.status.success(),
        "rb08 abort driver failed: {}",
        String::from_utf8_lossy(&cc_out.stderr)
    );
    for mode in ["neg_min", "div_min"] {
        let res = Command::new(&bin_path).arg(mode).output().unwrap();
        assert!(!res.status.success());
        #[cfg(unix)]
        {
            use std::os::unix::process::ExitStatusExt;
            assert_eq!(res.status.signal(), Some(6));
        }
    }
}

// =============================================================================
// RB-09: Read-only `List<T>` slices, bounded loops (`break`/`continue`/nested),
//        NULL `data` with `len > 0` traps, & mini `ui_layout` Flex 1D solver
// =============================================================================

#[test]
fn rb09_readonly_slices_bounded_loops_null_data_traps_and_ui_layout_flex_1d() {
    let vch_src = r#"
pub struct LayoutItem {
    min_w: Int,
    max_w: Int,
    basis: Int,
    grow: Int,
    visible: bool,
}

pub struct FlexSummary {
    visible_count: Int,
    total_used: Int,
    remaining: Int,
    overflowed: bool,
    first_visible_basis: Option<Int>,
}

pub total fn clamp_i(v: Int, lo: Int, hi: Int) -> Int {
    if v < lo {
        lo
    } else if v > hi {
        hi
    } else {
        v
    }
}

pub total fn empty_ints() -> List<Int> {
    []
}

pub total fn list_len_i(xs: List<Int>) -> Int {
    xs.len()
}

pub total fn list_empty_i(xs: List<Int>) -> bool {
    xs.is_empty()
}

pub total fn list_get_i(xs: List<Int>, idx: Int) -> Option<Int> {
    xs.get(idx)
}

pub total fn list_contains_i(xs: List<Int>, needle: Int) -> bool {
    xs.contains(needle)
}

pub total fn list_contains_item(items: List<LayoutItem>, needle: LayoutItem) -> bool {
    items.contains(needle)
}

pub total fn list_sum_i(xs: List<Int>) -> Int {
    xs.sum()
}

pub total fn lists_equal(a: List<Int>, b: List<Int>) -> bool {
    a == b
}

pub total fn all_positive(xs: List<Int>) -> bool {
    forall x in xs: x > 0
}

pub total fn any_negative(xs: List<Int>) -> bool {
    exists x in xs: x < 0
}

pub total fn count_pairs_with_sum(a: List<Int>, b: List<Int>, target: Int) -> Int {
    let mut hits = 0;
    for x in a {
        for y in b {
            if x + y == target {
                hits = hits + 1;
            }
        }
    }
    hits
}

pub total fn count_items_unused_binder(items: List<LayoutItem>) -> Int {
    let mut n = 0;
    for _unused in items {
        n = n + 1;
    }
    n
}

pub total fn solve_flex_1d(
    items: List<LayoutItem>,
    container_w: Int,
    gap: Int,
    inout cursor_x: Int,
) -> FlexSummary {
    let mut visible_count = 0;
    let mut base_sum = 0;
    let mut total_grow = 0;
    let mut first_basis: Option<Int> = None;

    for it in items {
        if it.visible {
            let clamped = clamp_i(it.basis, it.min_w, it.max_w);
            visible_count = visible_count + 1;
            base_sum = base_sum + clamped;
            if it.grow > 0 {
                total_grow = total_grow + it.grow;
            }
            match first_basis {
                None => {
                    first_basis = Some(clamped);
                }
                Some(_) => {}
            }
        }
    }

    let total_gaps = if visible_count > 1 { (visible_count - 1) * gap } else { 0 };
    let free_space = container_w - base_sum - total_gaps;
    let extra_space = if free_space > 0 && total_grow > 0 { free_space } else { 0 };

    let mut used = 0;
    let mut seen = 0;
    for it in items {
        if it.visible {
            let clamped = clamp_i(it.basis, it.min_w, it.max_w);
            let share = if extra_space > 0 && it.grow > 0 {
                (extra_space * it.grow) / total_grow
            } else {
                0
            };
            let final_w = clamp_i(clamped + share, it.min_w, it.max_w);
            if seen > 0 {
                cursor_x = cursor_x + gap;
                used = used + gap;
            }
            cursor_x = cursor_x + final_w;
            used = used + final_w;
            seen = seen + 1;
        }
    }

    FlexSummary {
        visible_count: visible_count,
        total_used: used,
        remaining: container_w - used,
        overflowed: used > container_w,
        first_visible_basis: first_basis,
    }
}
"#;

    let (_sm, sir_res) = compile_single("rb09_slices.vch", vch_src);
    let sir = sir_res.expect("rb09_slices.vch must compile");
    let mut vir = lower_sir_to_vir(&sir).expect("lower to VIR");

    // Add a synthetic VIR function explicitly exercising BOTH `VirStmt::Continue` and `VirStmt::Break`
    // inside nested `ForList` loops (including `Break` inside a `Match` inside a loop!).
    vir.functions.push(VirFn {
        is_pub: true,
        name: "nested_break_continue_sum".to_string(),
        params: vec![
            VirParam {
                name: "rows".to_string(),
                ty: VirType::List(Box::new(VirType::big_int())),
                mode: VirPassMode::ByRef,
            },
            VirParam {
                name: "cols".to_string(),
                ty: VirType::List(Box::new(VirType::big_int())),
                mode: VirPassMode::ByRef,
            },
        ],
        ret_ty: VirType::big_int(),
        body: VirExpr::Block {
            stmts: vec![
                VirStmt::Let {
                    name: "acc".to_string(),
                    mutable: true,
                    ty: VirType::big_int(),
                    value: VirExpr::IntLit("0".to_string()),
                },
                VirStmt::ForList {
                    elem_pat: VirPattern::Bind("r".to_string()),
                    list: VirExpr::Var("rows".to_string()),
                    body: vec![
                        // Skip negative rows via `continue`.
                        VirStmt::Expr(VirExpr::If {
                            cond: Box::new(VirExpr::Binary {
                                op: VirBinOp::Lt,
                                operand_ty: VirType::big_int(),
                                lhs: Box::new(VirExpr::Var("r".to_string())),
                                rhs: Box::new(VirExpr::IntLit("0".to_string())),
                            }),
                            then_branch: Box::new(VirExpr::Block {
                                stmts: vec![VirStmt::Continue],
                                tail: None,
                            }),
                            else_branch: None,
                        }),
                        // Stop outer loop if r == 99 via `break` inside a `match`!
                        VirStmt::Expr(VirExpr::Match {
                            scrutinee: Box::new(VirExpr::Var("r".to_string())),
                            arms: vec![
                                vouch_vir::VirMatchArm {
                                    pattern: VirPattern::IntLit("99".to_string()),
                                    guard: None,
                                    body: VirExpr::Block {
                                        stmts: vec![VirStmt::Break],
                                        tail: None,
                                    },
                                },
                                vouch_vir::VirMatchArm {
                                    pattern: VirPattern::Wildcard,
                                    guard: None,
                                    body: VirExpr::Unit,
                                },
                            ],
                        }),
                        // Inner loop with its own `continue` (skip 0) and `break` (stop at 50).
                        VirStmt::ForList {
                            elem_pat: VirPattern::Bind("c".to_string()),
                            list: VirExpr::Var("cols".to_string()),
                            body: vec![
                                VirStmt::Expr(VirExpr::If {
                                    cond: Box::new(VirExpr::Binary {
                                        op: VirBinOp::Eq,
                                        operand_ty: VirType::big_int(),
                                        lhs: Box::new(VirExpr::Var("c".to_string())),
                                        rhs: Box::new(VirExpr::IntLit("0".to_string())),
                                    }),
                                    then_branch: Box::new(VirExpr::Block {
                                        stmts: vec![VirStmt::Continue],
                                        tail: None,
                                    }),
                                    else_branch: None,
                                }),
                                VirStmt::Expr(VirExpr::If {
                                    cond: Box::new(VirExpr::Binary {
                                        op: VirBinOp::Eq,
                                        operand_ty: VirType::big_int(),
                                        lhs: Box::new(VirExpr::Var("c".to_string())),
                                        rhs: Box::new(VirExpr::IntLit("50".to_string())),
                                    }),
                                    then_branch: Box::new(VirExpr::Block {
                                        stmts: vec![VirStmt::Break],
                                        tail: None,
                                    }),
                                    else_branch: None,
                                }),
                                VirStmt::Assign {
                                    target: "acc".to_string(),
                                    value: VirExpr::Binary {
                                        op: VirBinOp::Add,
                                        operand_ty: VirType::big_int(),
                                        lhs: Box::new(VirExpr::Var("acc".to_string())),
                                        rhs: Box::new(VirExpr::Binary {
                                            op: VirBinOp::Mul,
                                            operand_ty: VirType::big_int(),
                                            lhs: Box::new(VirExpr::Var("r".to_string())),
                                            rhs: Box::new(VirExpr::Var("c".to_string())),
                                        }),
                                    },
                                },
                            ],
                        },
                    ],
                },
            ],
            tail: Some(Box::new(VirExpr::Var("acc".to_string()))),
        },
    });

    let out = emit_c11_header(&vir, &C11CodegenOptions { prefix: "lay" })
        .expect("RB-09 header emission must succeed");
    assert!(out.header.contains("Route B v1"));
    assert!(out.header.contains("lay_slice_LayoutItem_t"));
    assert!(out.header.contains("lay_slice_int_t"));
    assert!(!out.header.contains("({"));

    let dir = Scratch::new("rb09");
    fs::write(dir.path("lay_prod.h"), &out.header).unwrap();

    let driver = r#"
#include <setjmp.h>

static jmp_buf g_trap_env;
static int g_trap_count = 0;

#define VOUCH_C11_TRAP() do { ++g_trap_count; longjmp(g_trap_env, 1); } while (0)

#include "lay_prod.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

#define EXPECT_TRAP(expr) do { \
    int prev = g_trap_count; \
    if (setjmp(g_trap_env) == 0) { \
        (void)(expr); \
        assert(0); \
    } \
    assert(g_trap_count == prev + 1); \
} while (0)

int main(void) {
    // 1. Empty slice literal & basic slice ops
    lay_slice_int_t empty = lay_empty_ints();
    assert(empty.data == NULL && empty.len == (size_t)0u);
    assert(lay_list_empty_i(&empty) == true);
    assert(lay_list_len_i(&empty) == INT64_C(0));
    assert(lay_list_sum_i(&empty) == INT64_C(0));
    assert(lay_list_contains_i(&empty, INT64_C(1)) == false);
    assert(!lay_list_get_i(&empty, INT64_C(0)).is_some);

    const lay_int_t arr[] = { INT64_C(10), -INT64_C(5), INT64_C(20) };
    const lay_slice_int_t xs = { .data = arr, .len = (size_t)3u };
    assert(lay_list_empty_i(&xs) == false);
    assert(lay_list_len_i(&xs) == INT64_C(3));
    assert(lay_list_sum_i(&xs) == INT64_C(25));
    assert(lay_list_contains_i(&xs, -INT64_C(5)) == true);
    assert(lay_list_contains_i(&xs, INT64_C(99)) == false);

    // 2. ListGet in-bounds, negative, and OOB
    lay_opt_int_t g0 = lay_list_get_i(&xs, INT64_C(0));
    lay_opt_int_t g2 = lay_list_get_i(&xs, INT64_C(2));
    lay_opt_int_t g_neg = lay_list_get_i(&xs, -INT64_C(1));
    lay_opt_int_t g_oob = lay_list_get_i(&xs, INT64_C(3));
    assert(g0.is_some && g0.value == INT64_C(10));
    assert(g2.is_some && g2.value == INT64_C(20));
    assert(!g_neg.is_some);
    assert(!g_oob.is_some);

    // 3. Slice equality, quantifiers (forall/exists -> ForList + Break), nested loops
    const lay_int_t arr2[] = { INT64_C(10), -INT64_C(5), INT64_C(20) };
    const lay_slice_int_t ys = { .data = arr2, .len = (size_t)3u };
    assert(lay_lists_equal(&xs, &ys) == true);
    assert(lay_lists_equal(&xs, &empty) == false);
    assert(lay_all_positive(&xs) == false);
    assert(lay_any_negative(&xs) == true);

    const lay_int_t pos_arr[] = { INT64_C(1), INT64_C(2), INT64_C(3) };
    const lay_slice_int_t pos = { .data = pos_arr, .len = (size_t)3u };
    assert(lay_all_positive(&pos) == true);
    assert(lay_any_negative(&pos) == false);
    assert(lay_count_pairs_with_sum(&pos, &pos, INT64_C(4)) == INT64_C(3)); // (1,3),(2,2),(3,1)

    // 4. Nested ForList with Break (inside Match) and Continue
    // rows: -2 (skip), 2, 3, 99 (break), 100 (unreached)
    // cols: 0 (skip), 4, 5, 50 (break), 10 (unreached)
    // sum = 2*(4+5) + 3*(4+5) = 18 + 27 = 45
    const lay_int_t rows_a[] = { -INT64_C(2), INT64_C(2), INT64_C(3), INT64_C(99), INT64_C(100) };
    const lay_int_t cols_a[] = { INT64_C(0), INT64_C(4), INT64_C(5), INT64_C(50), INT64_C(10) };
    const lay_slice_int_t rows_s = { .data = rows_a, .len = (size_t)5u };
    const lay_slice_int_t cols_s = { .data = cols_a, .len = (size_t)5u };
    assert(lay_nested_break_continue_sum(&rows_s, &cols_s) == INT64_C(45));

    // 5. List<LayoutItem> contains with dirty padding bytes + mini ui_layout Flex 1D solver
    lay_LayoutItem_t items_a[4];
    memset(items_a, 0xAA, sizeof(items_a));
    items_a[0].min_w = INT64_C(20); items_a[0].max_w = INT64_C(100); items_a[0].basis = INT64_C(30); items_a[0].grow = INT64_C(1); items_a[0].visible = true;
    items_a[1].min_w = INT64_C(10); items_a[1].max_w = INT64_C(80);  items_a[1].basis = INT64_C(50); items_a[1].grow = INT64_C(0); items_a[1].visible = false;
    items_a[2].min_w = INT64_C(40); items_a[2].max_w = INT64_C(200); items_a[2].basis = INT64_C(20); items_a[2].grow = INT64_C(2); items_a[2].visible = true;
    items_a[3].min_w = INT64_C(10); items_a[3].max_w = INT64_C(50);  items_a[3].basis = INT64_C(30); items_a[3].grow = INT64_C(1); items_a[3].visible = true;
    const lay_slice_LayoutItem_t items_s = { .data = items_a, .len = (size_t)4u };

    lay_LayoutItem_t probe;
    memset(&probe, 0x55, sizeof(probe));
    probe.min_w = INT64_C(40); probe.max_w = INT64_C(200); probe.basis = INT64_C(20); probe.grow = INT64_C(2); probe.visible = true;
    assert(lay_list_contains_item(&items_s, &probe) == true);
    assert(lay_count_items_unused_binder(&items_s) == INT64_C(4));

    // Container width = 220, gap = 10, start cursor_x = 12.
    // Visible items:
    //   item 0: clamped basis 30, grow 1
    //   item 2: clamped basis 40 (min_w=40), grow 2
    //   item 3: clamped basis 30, grow 1
    // base_sum = 100, total_gaps = 2*10 = 20, free_space = 100, total_grow = 4
    // shares: item0 += 25 -> 55 (<=100); item2 += 50 -> 90 (<=200); item3 += 25 -> 55 clamped to max_w 50!
    // total_used = 55 + 10 + 90 + 10 + 50 = 215, remaining = 5, cursor_x = 12 + 215 = 227!
    lay_int_t cursor = INT64_C(12);
    lay_FlexSummary_t sum = lay_solve_flex_1d(&items_s, INT64_C(220), INT64_C(10), &cursor);
    assert(sum.visible_count == INT64_C(3));
    assert(sum.total_used == INT64_C(215));
    assert(sum.remaining == INT64_C(5));
    assert(sum.overflowed == false);
    assert(sum.first_visible_basis.is_some && sum.first_visible_basis.value == INT64_C(30));
    assert(cursor == INT64_C(227));

    // 6. Safety traps: NULL slice pointer, NULL data with len > 0 across all deref ops, & sum overflow!
    const lay_slice_int_t bad_slice = { .data = NULL, .len = (size_t)3u };
    EXPECT_TRAP(lay_list_len_i(NULL));
    EXPECT_TRAP(lay_list_get_i(&bad_slice, INT64_C(0)));
    // Out-of-bounds ListGet on bad_slice does not dereference data -> returns None cleanly!
    assert(!lay_list_get_i(&bad_slice, -INT64_C(1)).is_some);
    assert(!lay_list_get_i(&bad_slice, INT64_C(3)).is_some);
    EXPECT_TRAP(lay_list_contains_i(&bad_slice, INT64_C(1)));
    EXPECT_TRAP(lay_list_sum_i(&bad_slice));
    EXPECT_TRAP(lay_all_positive(&bad_slice));
    EXPECT_TRAP(lay_lists_equal(&bad_slice, &xs));

    const lay_int_t ovf_arr[] = { INT64_MAX, INT64_C(1) };
    const lay_slice_int_t ovf_slice = { .data = ovf_arr, .len = (size_t)2u };
    EXPECT_TRAP(lay_list_sum_i(&ovf_slice));

    // ListLen overflow check when size_t is 64-bit: len > INT64_MAX must trap!
    if (sizeof(size_t) >= sizeof(uint64_t)) {
        const lay_slice_int_t huge_len = { .data = arr, .len = (size_t)INT64_MAX + (size_t)1u };
        EXPECT_TRAP(lay_list_len_i(&huge_len));
    }

    printf("RB09_SLICES_AND_FLEX1D_OK traps=%d\n", g_trap_count);
    return 0;
}
"#;

    for (idx, compiler) in detect_c11_compilers().iter().enumerate() {
        let out_o2 = compile_and_run_strict(
            &dir,
            compiler,
            &format!("rb09_driver_{idx}.c"),
            &["-O2", "-Wframe-larger-than=512"],
            driver,
        );
        assert!(out_o2.contains("RB09_SLICES_AND_FLEX1D_OK"));
    }
}

// =============================================================================
// RB-10: Fixed-value `inout` (`InOutMut -> T *`), nested forwarding, local `let mut`,
//        aliasing snapshot safety, NULL pointer trap, & fail-closed rejections
// =============================================================================

#[test]
fn rb10_inout_fixed_value_params_forwarding_null_trap_and_rejections() {
    let vch_src = r#"
pub struct Cursor {
    x: Int,
    y: Int,
    steps: u64,
    active: bool,
}

pub enum Mode {
    Idle,
    Move(Int),
}

pub total fn is_nonneg(v: Int) -> bool {
    v >= 0
}

pub type NonNeg = Checked<Int, is_nonneg>

pub total fn bump_scalar(inout v: Int, delta: Int) -> Int {
    v = v + delta;
    v
}

pub total fn leaf_step(inout c: Cursor, dx: Int, dy: Int) -> u64 {
    c = Cursor {
        x: c.x + dx,
        y: c.y + dy,
        steps: c.steps + 1u64,
        active: c.active,
    };
    c.steps
}

pub total fn mid_step(inout c: Cursor, mode: Mode) -> u64 {
    match mode {
        Mode::Idle => c.steps,
        Mode::Move(d) => leaf_step(inout c, d, -d),
    }
}

pub total fn outer_batch(inout c: Cursor, deltas: List<Int>) -> Int {
    for d in deltas {
        let _ = mid_step(inout c, Mode::Move(d));
    }
    c.x - c.y
}

pub total fn local_mut_to_inout(start: Int, deltas: List<Int>) -> Cursor {
    let mut local_c = Cursor { x: start, y: 0, steps: 0u64, active: true };
    let mut acc = start;
    for d in deltas {
        let _ = bump_scalar(inout acc, d);
        let _ = leaf_step(inout local_c, d, 1);
    }
    Cursor {
        x: local_c.x + acc,
        y: local_c.y,
        steps: local_c.steps,
        active: local_c.active,
    }
}

pub total fn match_and_mutate_inout(inout m: Mode) -> Int {
    match m {
        Mode::Idle => {
            m = Mode::Move(10);
            0
        }
        Mode::Move(v) => {
            m = Mode::Idle;
            v
        }
    }
}

pub total fn update_checked_inout(inout n: NonNeg, next: NonNeg) -> Int {
    let old_v = n.value();
    n = next;
    old_v + n.value()
}

pub total fn read_two_cursors(snap: Cursor, updated: Cursor) -> Int {
    snap.x * 1000 + updated.x
}

pub total fn test_alias_snapshot() -> Int {
    let mut c = Cursor { x: 7, y: 0, steps: 0u64, active: true };
    read_two_cursors(c, {
        let _ = leaf_step(inout c, 100, 0);
        c
    })
}
"#;

    let (_sm, sir_res) = compile_single("rb10_inout.vch", vch_src);
    let sir = sir_res.expect("rb10_inout.vch must compile");
    let vir = lower_sir_to_vir(&sir).expect("lower to VIR");

    let out = emit_c11_header(&vir, &C11CodegenOptions { prefix: "io" })
        .expect("RB-10 header emission must succeed");
    assert!(out.header.contains("Route B v1"));
    assert!(
        out.header
            .contains("io_int_t io_bump_scalar(io_int_t *_vouch_p_v, io_int_t _vouch_p_delta)")
    );
    assert!(out.header.contains(
        "uint64_t io_leaf_step(io_Cursor_t *_vouch_p_c, io_int_t _vouch_p_dx, io_int_t _vouch_p_dy)"
    ));

    // Fail-closed rejections:
    // 1. `inout List<Int>`
    let bad_inout_list = r#"
pub total fn bad_list_mut(inout xs: List<Int>) -> Int {
    xs.len()
}
"#;
    let (_sm2, sr2) = compile_single("bad_inout_list.vch", bad_inout_list);
    let v2 = lower_sir_to_vir(&sr2.unwrap()).unwrap();
    assert!(matches!(
        emit_c11_header(&v2, &C11CodegenOptions { prefix: "io" }).unwrap_err(),
        C11CodegenError::UnsupportedPassMode { .. }
    ));

    // 2. `inout Checked<List<Int>, is_empty_l>`
    let bad_inout_checked_list = r#"
pub total fn is_empty_l(xs: List<Int>) -> bool { xs.is_empty() }
pub type EmptyInts = Checked<List<Int>, is_empty_l>
pub total fn bad_chk_list(inout xs: EmptyInts) -> bool { xs.value().is_empty() }
"#;
    let (_sm3, sr3) = compile_single("bad_chk_list.vch", bad_inout_checked_list);
    let v3 = lower_sir_to_vir(&sr3.unwrap()).unwrap();
    assert!(matches!(
        emit_c11_header(&v3, &C11CodegenOptions { prefix: "io" }).unwrap_err(),
        C11CodegenError::UnsupportedPassMode { .. }
    ));

    // 3. Aliased duplicate `inout` arguments in VIR `Call` (`f(inout x, inout x)`)
    let aliased_call = VirModule::new(
        vec![],
        vec![],
        vec![
            VirFn {
                is_pub: true,
                name: "swap_like".to_string(),
                params: vec![
                    VirParam {
                        name: "a".to_string(),
                        ty: VirType::big_int(),
                        mode: VirPassMode::InOutMut,
                    },
                    VirParam {
                        name: "b".to_string(),
                        ty: VirType::big_int(),
                        mode: VirPassMode::InOutMut,
                    },
                ],
                ret_ty: VirType::Unit,
                body: VirExpr::Unit,
            },
            VirFn {
                is_pub: true,
                name: "caller".to_string(),
                params: vec![VirParam {
                    name: "x".to_string(),
                    ty: VirType::big_int(),
                    mode: VirPassMode::InOutMut,
                }],
                ret_ty: VirType::Unit,
                body: VirExpr::Call {
                    callee: "swap_like".to_string(),
                    args: vec![
                        VirCallArg::inout(VirExpr::Var("x".to_string())),
                        VirCallArg::inout(VirExpr::Var("x".to_string())),
                    ],
                },
            },
        ],
    );
    assert!(matches!(
        emit_c11_header(&aliased_call, &C11CodegenOptions { prefix: "io" }).unwrap_err(),
        C11CodegenError::UnsupportedExpr { .. }
    ));

    let dir = Scratch::new("rb10");
    fs::write(dir.path("io_prod.h"), &out.header).unwrap();

    let driver = r#"
#include <setjmp.h>

static jmp_buf g_trap_env;
static int g_trap_count = 0;

#define VOUCH_C11_TRAP() do { ++g_trap_count; longjmp(g_trap_env, 1); } while (0)

#include "io_prod.h"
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
    // 1. Scalar inout
    io_int_t v = INT64_C(10);
    assert(io_bump_scalar(&v, -INT64_C(3)) == INT64_C(7));
    assert(v == INT64_C(7));

    // 2. Nested inout forwarding (`outer_batch` -> `mid_step` -> `leaf_step`)
    io_Cursor_t c = { .x = INT64_C(1), .y = INT64_C(2), .steps = UINT64_C(0), .active = true };
    const io_int_t ds_arr[] = { INT64_C(5), -INT64_C(2), INT64_C(4) };
    const io_slice_int_t ds = { .data = ds_arr, .len = (size_t)3u };
    // dx sum = 7 -> x = 8, dy sum = -7 -> y = -5, steps = 3, x - y = 13
    assert(io_outer_batch(&c, &ds) == INT64_C(13));
    assert(c.x == INT64_C(8) && c.y == -INT64_C(5) && c.steps == UINT64_C(3));

    // 3. Local `let mut` passed `inout` (both scalar and struct)
    // start = 10; deltas = [5, -2, 4] (sum 7) -> local_c.x = 17, acc = 17 -> x = 34, y = 3, steps = 3
    io_Cursor_t res = io_local_mut_to_inout(INT64_C(10), &ds);
    assert(res.x == INT64_C(34) && res.y == INT64_C(3) && res.steps == UINT64_C(3) && res.active);

    // 4. Match & mutate inout enum safely
    io_Mode_t m = { .tag = IO_MODE_IDLE, .data = { .Move = INT64_C(0) } };
    assert(io_match_and_mutate_inout(&m) == INT64_C(0));
    assert(m.tag == IO_MODE_MOVE && m.data.Move == INT64_C(10));
    assert(io_match_and_mutate_inout(&m) == INT64_C(10));
    assert(m.tag == IO_MODE_IDLE);

    // 5. Checked<Int, is_nonneg> inout
    io_opt_checked_is_nonneg_int_t n1 = io_checked_is_nonneg_int_check(INT64_C(4));
    io_opt_checked_is_nonneg_int_t n2 = io_checked_is_nonneg_int_check(INT64_C(9));
    assert(n1.is_some && n2.is_some);
    io_checked_is_nonneg_int_t slot = n1.value;
    assert(io_update_checked_inout(&slot, n2.value) == INT64_C(13));
    assert(slot.value == INT64_C(9));

    // 6. Aliasing snapshot protection: snap.x = 7, live.x = 107 -> 7107!
    assert(io_test_alias_snapshot() == INT64_C(7107));

    // 7. NULL inout pointer traps
    EXPECT_TRAP(io_bump_scalar(NULL, INT64_C(1)));
    EXPECT_TRAP(io_leaf_step(NULL, INT64_C(1), INT64_C(1)));
    EXPECT_TRAP(io_outer_batch(NULL, &ds));
    EXPECT_TRAP(io_match_and_mutate_inout(NULL));
    EXPECT_TRAP(io_update_checked_inout(NULL, n2.value));

    assert(g_trap_count == 5);
    printf("RB10_INOUT_OK traps=%d\n", g_trap_count);
    return 0;
}
"#;

    for (idx, compiler) in detect_c11_compilers().iter().enumerate() {
        let out_o2 = compile_and_run_strict(
            &dir,
            compiler,
            &format!("rb10_driver_{idx}.c"),
            &["-O2", "-Wframe-larger-than=512"],
            driver,
        );
        assert!(out_o2.contains("RB10_INOUT_OK traps=5"));
    }
}
