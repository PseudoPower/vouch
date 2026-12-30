use std::collections::BTreeMap;
use std::path::PathBuf;
use std::time::Instant;

use num_bigint::BigInt;
use serde_json::Value;

use vouch_cli::{run_from_iter, sir_to_vcl_val, verify_certificate_binding};
use vouch_codegen_rust::compile_and_run_rust_harness;
use vouch_explore::{SirValue, evaluate_candidate_via, evaluate_function};
use vouch_kernel::{VclValue, admit_env, check_eval_eq};
use vouch_lower::{LowerFault, lower_decision_goal, lower_function_env_with_fault};
use vouch_sir::compile;

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn run_json(args: &[&str]) -> (i32, Value) {
    let mut full = vec!["vouch", "--format", "json"];
    full.extend_from_slice(args);
    let out = run_from_iter(full);
    assert!(
        out.stderr.is_empty(),
        "unexpected stderr in JSON mode: {}",
        out.stderr
    );
    let val: Value = serde_json::from_str(&out.stdout)
        .unwrap_or_else(|e| panic!("invalid JSON output ({e}):\n{}", out.stdout));
    (out.exit_code, val)
}

#[test]
fn t11_inout_aliasing_rejection_and_triple_eval_in_place_ops() {
    let tmp_dir = std::env::temp_dir().join("vouch_t11_inout");
    let _ = std::fs::create_dir_all(&tmp_dir);

    // 1. Overlapping `inout` aliasing (`f(inout l, inout l)` and `f(inout l, l)`) MUST fail with E0213 (exit 2).
    let alias_both_inout = r#"
        pub type Ledger = Map<u64, Int>
        pub total fn swap_two(inout a: Ledger, inout b: Ledger) -> Int {
            a.set(1u64, 10);
            b.set(2u64, 20);
            0
        }
        pub total fn bad_caller(inout l: Ledger) -> Int {
            swap_two(inout l, inout l)
        }
    "#;
    let alias_read_write = r#"
        pub type Ledger = Map<u64, Int>
        pub total fn bump(inout a: Ledger, snapshot: Ledger) -> Int {
            a.set(1u64, snapshot.values().sum());
            0
        }
        pub total fn bad_caller(inout l: Ledger) -> Int {
            bump(inout l, l)
        }
    "#;
    let f_both = tmp_dir.join("alias_both.vch");
    let f_rw = tmp_dir.join("alias_rw.vch");
    std::fs::write(&f_both, alias_both_inout).unwrap();
    std::fs::write(&f_rw, alias_read_write).unwrap();

    for (label, path) in [("inout+inout", &f_both), ("inout+read", &f_rw)] {
        let (code_chk, j_chk) =
            run_json(&["check", path.to_str().unwrap(), "--target", "bad_caller"]);
        assert_eq!(
            code_chk, 2,
            "{label} check should fail with exit 2: {j_chk}"
        );
        assert_eq!(j_chk["diagnostics"][0]["code"], "E0213");

        let (code_cg, j_cg) = run_json(&["codegen", path.to_str().unwrap(), "--target", "rust"]);
        assert_eq!(
            code_cg, 2,
            "{label} codegen should fail with exit 2: {j_cg}"
        );
        assert_eq!(j_cg["diagnostics"][0]["code"], "E0213");
    }

    // 2. Valid `set` / `remove` / `push` / `for (k, v) in map` / nested `inout` call agrees across SIR, VCL, and compiled Rust!
    let ops_src = r#"
        pub type Ledger = Map<u64, Int>
        pub struct Summary { keys_seen: List<u64>, sum_val: Int }

        pub total fn remove_zero_entries(inout m: Ledger) -> List<u64> {
            let mut removed: List<u64> = [];
            for (k, v) in m {
                if v == 0 {
                    m.remove(k);
                    removed.push(k);
                }
            }
            removed
        }

        pub total fn compact_and_sum(inout m: Ledger, extra_k: u64, extra_v: Int) -> Summary {
            m.set(extra_k, extra_v);
            let removed = remove_zero_entries(inout m);
            Summary { keys_seen: removed, sum_val: m.values().sum() }
        }
    "#;
    let f_ops = tmp_dir.join("in_place_ops.vch");
    std::fs::write(&f_ops, ops_src).unwrap();

    // SIR evaluation
    let (sm, res) = vouch_sir::compile_single("in_place_ops.vch", ops_src);
    let module = res.unwrap();
    let compact_fn = module.find_function("compact_and_sum").unwrap();
    let mut init_map = BTreeMap::new();
    init_map.insert(SirValue::U64(1), SirValue::Int(BigInt::from(5)));
    init_map.insert(SirValue::U64(2), SirValue::Int(BigInt::from(0)));
    init_map.insert(SirValue::U64(3), SirValue::Int(BigInt::from(7)));
    let sir_res = vouch_explore::evaluate_function_stateful(
        &module,
        compact_fn.id,
        &[
            SirValue::Map(init_map.clone()),
            SirValue::U64(4),
            SirValue::Int(BigInt::from(0)),
        ],
        10_000,
    )
    .unwrap();

    // VCL kernel evaluation
    let lowered =
        lower_function_env_with_fault(&module, &sm, compact_fn.id, LowerFault::None).unwrap();
    let admitted = admit_env(&lowered.env).unwrap();
    let vcl_call = vouch_kernel::VclTerm::Call {
        callee: lowered.target_def,
        args: vec![
            vouch_kernel::VclTerm::Lit {
                value: sir_to_vcl_val(&SirValue::Map(init_map), &compact_fn.params[0].ty),
                origin: None,
            },
            vouch_kernel::VclTerm::Lit {
                value: VclValue::U64(4),
                origin: None,
            },
            vouch_kernel::VclTerm::Lit {
                value: VclValue::Int(BigInt::from(0)),
                origin: None,
            },
        ],
        origin: None,
    };
    let (vcl_out, _) = vouch_kernel::eval_closed(&admitted, &vcl_call, 10_000).unwrap();
    let expected_vcl = VclValue::Tuple(vec![
        sir_to_vcl_val(&sir_res.return_value, &compact_fn.ret_ty),
        sir_to_vcl_val(&sir_res.inout_after["m"], &compact_fn.params[0].ty),
    ]);
    assert_eq!(vcl_out, expected_vcl);

    // Rust codegen via CLI + real `rustc` compile & run
    let gen_rs = tmp_dir.join("in_place_ops_gen.rs");
    let (code_cg, j_cg) = run_json(&[
        "codegen",
        f_ops.to_str().unwrap(),
        "--target",
        "rust",
        "-o",
        gen_rs.to_str().unwrap(),
    ]);
    assert_eq!(code_cg, 0, "codegen failed: {j_cg}");
    let generated_src = std::fs::read_to_string(&gen_rs).unwrap();
    assert!(generated_src.contains("#![forbid(unsafe_code)]"));

    let harness = r#"
        use vouch_gen::*;
        use vouch_rt::*;
        fn main() {
            let mut m = BTreeMap::new();
            m.insert(1u64, int(5));
            m.insert(2u64, int(0));
            m.insert(3u64, int(7));
            let s = compact_and_sum(&mut m, 4u64, &int(0));
            assert_eq!(s.keys_seen, vec![2u64, 4u64]);
            assert_eq!(s.sum_val, int(12));
            let mut expected_m = BTreeMap::new();
            expected_m.insert(1u64, int(5));
            expected_m.insert(3u64, int(7));
            assert_eq!(m, expected_m);
        }
    "#;
    let run_out = compile_and_run_rust_harness(&generated_src, harness)
        .expect("compiled Rust harness must succeed");
    assert_eq!(run_out.exit_code, 0, "stderr: {}", run_out.stderr);
}

#[test]
fn t12_r5_three_guard_variants_catch_unrolled_dec003() {
    let root = repo_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let fast = root.join("examples/settlement/fast.vch");
    let dec_dir = root.join("examples/settlement/decisions");

    // Variant 1: no guard (from `examples/settlement/fast.vch`)
    let (code_none, j_none) = run_json(&[
        "check",
        v1.to_str().unwrap(),
        fast.to_str().unwrap(),
        "--target",
        "settle_batch_no_rollback",
        "--decisions",
        dec_dir.to_str().unwrap(),
        "--kernel",
    ]);
    assert_eq!(
        code_none, 1,
        "no-guard unrolled must fail with exit 1: {j_none}"
    );
    assert_eq!(j_none["finding"], "Falsified");
    assert_eq!(j_none["failure"]["kind"], "AdapterOkViolated");
    assert_eq!(j_none["failure"]["raw_return"], "Rejected");
    assert_eq!(j_none["failure"]["adapter_ok"], false);
    assert_eq!(
        j_none["failure"]["inout_after"]["ledger"],
        serde_json::json!({ "1": 0, "2": 1 })
    );

    // Variant 2 (weak guard `if nonnegative(ledger)`) & Variant 3 (full guard `if ledger == old(ledger)`)
    let fast_src = std::fs::read_to_string(&fast).unwrap();
    let tmp_dir = std::env::temp_dir().join("vouch_t12_guards");
    let _ = std::fs::create_dir_all(&tmp_dir);

    for (name, replacement) in [
        (
            "weak_guard",
            "Status::Rejected if nonnegative(ledger) => Reject,",
        ),
        (
            "full_guard",
            "Status::Rejected if ledger == old(ledger) => Reject,",
        ),
    ] {
        // Replace on `settle_batch_no_rollback` (the second occurrence)
        let idx = fast_src.rfind("Status::Rejected => Reject,").unwrap();
        let mut variant_src = String::new();
        variant_src.push_str(&fast_src[..idx]);
        variant_src.push_str(replacement);
        variant_src.push_str(&fast_src[idx + "Status::Rejected => Reject,".len()..]);

        let variant_path = tmp_dir.join(format!("fast_{name}.vch"));
        std::fs::write(&variant_path, variant_src).unwrap();

        let (code, j) = run_json(&[
            "check",
            v1.to_str().unwrap(),
            variant_path.to_str().unwrap(),
            "--target",
            "settle_batch_no_rollback",
            "--decisions",
            dec_dir.to_str().unwrap(),
            "--kernel",
        ]);
        assert_eq!(code, 1, "{name} unrolled must fail with exit 1: {j}");
        assert_eq!(j["finding"], "Falsified");
        assert_eq!(j["failure"]["kind"], "AdapterOkViolated");
        assert_eq!(j["failure"]["raw_return"], "Rejected");
        assert_eq!(j["failure"]["adapter_ok"], false);
        assert_eq!(
            j["failure"]["inout_after"]["ledger"],
            serde_json::json!({ "1": 0, "2": 1 })
        );
    }
}

#[test]
fn t13_lossy_and_wildcard_via_clauses_rejected_statically() {
    let root = repo_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let tmp_dir = std::env::temp_dir().join("vouch_t13_via");
    let _ = std::fs::create_dir_all(&tmp_dir);

    let cases = [
        (
            "old_in_body",
            r#"
                pub enum Status { Committed, Rejected }
                pub total fn bad_via(inout ledger: Ledger, txs: List<Transfer>) -> Status
                    implements settle(old(ledger), txs) via |status| {
                        Status::Committed => Commit(old(ledger)),
                        Status::Rejected => Reject,
                    }
                { Status::Rejected }
            "#,
        ),
        (
            "lossy_summary",
            r#"
                pub enum Status { Committed, Rejected }
                contract count_c(before: Ledger) -> Int
                pub total fn bad_via(inout ledger: Ledger) -> Status
                    implements count_c(old(ledger)) via |status| {
                        Status::Committed => ledger.len(),
                        Status::Rejected => 0,
                    }
                { Status::Rejected }
            "#,
        ),
        (
            "wildcard_swallow",
            r#"
                pub enum Status { Committed, Rejected }
                pub total fn bad_via(inout ledger: Ledger, txs: List<Transfer>) -> Status
                    implements settle(old(ledger), txs) via |status| {
                        Status::Committed => Commit(ledger),
                        _ => Reject,
                    }
                { Status::Rejected }
            "#,
        ),
    ];

    for (name, src) in cases {
        let fpath = tmp_dir.join(format!("{name}.vch"));
        std::fs::write(&fpath, src).unwrap();
        let (code, j) = run_json(&[
            "check",
            v1.to_str().unwrap(),
            fpath.to_str().unwrap(),
            "--target",
            "bad_via",
        ]);
        assert_eq!(code, 2, "case {name} must fail with exit 2: {j}");
        assert_eq!(j["diagnostics"][0]["code"], "E0215", "case {name}: {j}");
    }
}

#[test]
fn t14_settle_batch_dual_eval_cross_signature_diff_and_audit() {
    let root = repo_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let fast = root.join("examples/settlement/fast.vch");
    let dec_dir = root.join("examples/settlement/decisions");

    // 1. `settle_batch` passes all 3 DECs + cross-input laws + K1.0 kernel dual-evaluation!
    let (code_ok, j_ok) = run_json(&[
        "check",
        v1.to_str().unwrap(),
        fast.to_str().unwrap(),
        "--target",
        "settle_batch",
        "--decisions",
        dec_dir.to_str().unwrap(),
        "--kernel",
        "--show-vcl",
    ]);
    assert_eq!(code_ok, 0, "settle_batch --kernel failed: {j_ok}");
    assert_eq!(j_ok["finding"], "BoundedPassed");
    assert_eq!(j_ok["decisions_checked"], 3);
    let certs = j_ok["kernel_certificates"].as_array().unwrap();
    assert_eq!(certs.len(), 3);
    assert_eq!(certs[0]["vcl_version"], vouch_kernel::VCL_VERSION);
    let dvs = j_ok["decision_verifications"].as_array().unwrap();
    assert_eq!(dvs.len(), 3);
    assert_eq!(dvs[2]["decision"], "DEC_003");
    assert_eq!(dvs[2]["raw_return"], "Rejected");
    assert_eq!(dvs[2]["adapter_ok"], true);
    assert_eq!(
        dvs[2]["inout_after"]["ledger"],
        serde_json::json!({ "1": 1, "2": 0 })
    );
    let vcl_defs = j_ok["vcl_definitions"].as_array().unwrap();
    assert!(
        vcl_defs
            .iter()
            .any(|d| d.as_str().unwrap().contains("settle_batch$adapter_ok")),
        "expected settle_batch$adapter_ok in VCL dump: {vcl_defs:?}"
    );

    // 2. Cross-signature `diff --semantic`: `settle_model` vs `settle_batch` => NoDifferenceInDomain (exit 0)!
    let (code_d1, j_d1) = run_json(&[
        "diff",
        "--semantic",
        v1.to_str().unwrap(),
        fast.to_str().unwrap(),
        "--shared",
        v1.to_str().unwrap(),
        "--target",
        "settle_model",
        "--new-target",
        "settle_batch",
        "--decisions",
        dec_dir.to_str().unwrap(),
    ]);
    assert_eq!(
        code_d1, 0,
        "settle_model vs settle_batch diff failed: {j_d1}"
    );
    assert_eq!(j_d1["finding"], "NoDifferenceInDomain");

    // 3. Cross-signature `diff --semantic`: `settle_model` vs `settle_batch_no_rollback` => DifferenceFound (exit 1)!
    let (code_d2, j_d2) = run_json(&[
        "diff",
        "--semantic",
        v1.to_str().unwrap(),
        fast.to_str().unwrap(),
        "--shared",
        v1.to_str().unwrap(),
        "--target",
        "settle_model",
        "--new-target",
        "settle_batch_no_rollback",
        "--decisions",
        dec_dir.to_str().unwrap(),
    ]);
    assert_eq!(
        code_d2, 1,
        "settle_model vs settle_batch_no_rollback must report DifferenceFound: {j_d2}"
    );
    assert_eq!(j_d2["finding"], "DifferenceFound");
    assert_eq!(j_d2["flipped_decisions"], serde_json::json!(["DEC_003"]));

    // 4. `audit --show settle_batch` reports 3 closed goals, `settle_batch$adapter_ok`, and execution dependencies
    let (code_aud, j_aud) = run_json(&[
        "audit",
        "--show",
        "settle_batch",
        "--decisions",
        dec_dir.to_str().unwrap(),
        v1.to_str().unwrap(),
        fast.to_str().unwrap(),
    ]);
    assert_eq!(code_aud, 0, "audit failed: {j_aud}");
    assert_eq!(j_aud["closed_goals"].as_array().unwrap().len(), 3);
    assert!(
        j_aud["vcl_definitions"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d.as_str().unwrap().contains("settle_batch$adapter_ok"))
    );
    assert!(
        j_aud["execution_dependencies"]
            .as_array()
            .unwrap()
            .iter()
            .any(|d| d.as_str().unwrap().contains("vouch-codegen-rust"))
    );
}

#[test]
fn t15_stateful_lowering_fault_injection_triggers_divergence() {
    let root = repo_root();
    let sources = vec![
        (
            "v1.vch".to_string(),
            std::fs::read_to_string(root.join("examples/settlement/v1.vch")).unwrap(),
        ),
        (
            "fast.vch".to_string(),
            std::fs::read_to_string(root.join("examples/settlement/fast.vch")).unwrap(),
        ),
        (
            "DEC-003.vch".to_string(),
            std::fs::read_to_string(root.join("examples/settlement/decisions/DEC-003.vch"))
                .unwrap(),
        ),
    ];
    let (sm, res) = compile(&sources);
    let module = res.unwrap();
    let bad_fn = module.find_function("settle_batch_no_rollback").unwrap();
    let dec3 = module
        .decisions
        .iter()
        .find(|d| d.name == "DEC_003")
        .unwrap();

    // SIR correctly catches `AdapterOkViolated` on DEC-003
    let empty = BTreeMap::new();
    let x3: Vec<SirValue> = dec3
        .inputs
        .iter()
        .map(|e| {
            vouch_explore::evaluate_expr_with_locals(&module, e, &empty, 10_000, None).unwrap()
        })
        .collect();
    let sir_via = evaluate_candidate_via(&module, bad_fn, &x3, 10_000).unwrap();
    assert!(
        !sir_via.adapter_ok,
        "SIR must catch dirty ledger on DEC-003"
    );

    // Both lowering faults (`DropViaFramePreserve` and `DropInOutFinalBinding`) make VCL falsely prove `(true, Reject)`,
    // which disagrees with SIR (`adapter_ok == false`) -> dual-eval divergence!
    for fault in [
        LowerFault::DropViaFramePreserve,
        LowerFault::DropInOutFinalBinding,
    ] {
        let mut lowered = lower_function_env_with_fault(&module, &sm, bad_fn.id, fault).unwrap();
        let goal3 = lower_decision_goal(&module, &sm, bad_fn, dec3, &mut lowered.env).unwrap();
        let admitted = admit_env(&lowered.env).unwrap();
        let cert = check_eval_eq(&admitted, &goal3, 10_000).unwrap_or_else(|e| {
            panic!("fault {fault:?} should falsely satisfy VCL goal, got {e:?}")
        });

        // VCL returned `(true, Reject)` while SIR returned `adapter_ok == false` -> divergence!
        let VclValue::Tuple(items) = &cert.canonical_value else {
            panic!("expected (Bool, Outcome) tuple");
        };
        assert_eq!(items[0], VclValue::Bool(true));
        assert!(
            !sir_via.adapter_ok,
            "fault {fault:?} must diverge from SIR adapter_ok=false"
        );

        // Also confirm outer binding verification rejects applying this cert to `settle_batch`
        let ok_fn = module.find_function("settle_batch").unwrap();
        let lowered_ok =
            lower_function_env_with_fault(&module, &sm, ok_fn.id, LowerFault::None).unwrap();
        let admitted_ok = admit_env(&lowered_ok.env).unwrap();
        assert!(
            verify_certificate_binding(
                &cert,
                "settle_batch::DEC_003",
                &admitted_ok,
                lowered_ok.via_dec_eval_def.unwrap()
            )
            .is_err()
        );
    }
}

#[test]
fn t16_vir_to_rust_codegen_native_rustc_triple_eval() {
    let root = repo_root();
    let v1 = root.join("examples/settlement/v1.vch");
    let fast = root.join("examples/settlement/fast.vch");
    let tmp_dir = std::env::temp_dir().join("vouch_t16_codegen");
    let _ = std::fs::create_dir_all(&tmp_dir);

    // 1. Emit Rust for `v1.vch` + `fast.vch` via CLI `vouch codegen --target rust -o ...`
    let gen_fast = tmp_dir.join("settlement_fast.rs");
    let (code, j) = run_json(&[
        "codegen",
        v1.to_str().unwrap(),
        fast.to_str().unwrap(),
        "--target",
        "rust",
        "-o",
        gen_fast.to_str().unwrap(),
    ]);
    assert_eq!(code, 0, "codegen failed: {j}");
    assert_eq!(j["target"], "rust");
    assert_eq!(j["vir_version"], vouch_vir::VIR_VERSION);
    let generated_src = std::fs::read_to_string(&gen_fast).unwrap();
    assert!(generated_src.contains("#![forbid(unsafe_code)]"));
    assert!(generated_src.contains("pub fn settle_batch"));
    assert!(generated_src.contains("pub fn settle_batch_no_rollback"));

    // Compile & execute native Rust against DEC-001, DEC-002, DEC-003, negative-balance rollback,
    // and verify `settle_batch_no_rollback` faithfully leaves `&mut ledger` dirty (no silent rollback)!
    let settlement_harness = r#"
        use vouch_gen::*;
        use vouch_rt::*;

        fn mk_ledger(pairs: &[(u64, i64)]) -> BTreeMap<u64, Int> {
            let mut m = BTreeMap::new();
            for &(k, v) in pairs {
                m.insert(k, int(v));
            }
            m
        }

        fn mk_tx(from: u64, to: u64, amount: i64) -> Transfer {
            Transfer { from, to, amount: int(amount) }
        }

        fn main() {
            // DEC-001: (1,0,0), [2->3 (1), 1->2 (1)] => Committed, (0,0,1)
            let mut l1 = mk_ledger(&[(1, 1), (2, 0), (3, 0)]);
            let txs1 = vec![mk_tx(2, 3, 1), mk_tx(1, 2, 1)];
            assert_eq!(settle_batch(&mut l1, &txs1), Status::Committed);
            assert_eq!(l1, mk_ledger(&[(1, 0), (2, 0), (3, 1)]));
            assert_eq!(settle_model(&mk_ledger(&[(1, 1), (2, 0), (3, 0)]), &txs1), Outcome::Commit(l1.clone()));

            // DEC-002: (0,0), [1->2 (1), 2->1 (1)] => Committed, (0,0)
            let mut l2 = mk_ledger(&[(1, 0), (2, 0)]);
            let txs2 = vec![mk_tx(1, 2, 1), mk_tx(2, 1, 1)];
            assert_eq!(settle_batch(&mut l2, &txs2), Status::Committed);
            assert_eq!(l2, mk_ledger(&[(1, 0), (2, 0)]));
            assert_eq!(settle_model(&mk_ledger(&[(1, 0), (2, 0)]), &txs2), Outcome::Commit(l2.clone()));

            // DEC-003: (1,0), [1->2 (1), 1->1 (1)] => Rejected; `settle_batch` restores (1,0),
            // while `settle_batch_no_rollback` MUST expose dirty (0,1)!
            let mut l3_ok = mk_ledger(&[(1, 1), (2, 0)]);
            let txs3 = vec![mk_tx(1, 2, 1), mk_tx(1, 1, 1)];
            assert_eq!(settle_batch(&mut l3_ok, &txs3), Status::Rejected);
            assert_eq!(l3_ok, mk_ledger(&[(1, 1), (2, 0)]));
            assert_eq!(settle_model(&mk_ledger(&[(1, 1), (2, 0)]), &txs3), Outcome::Reject);

            let mut l3_bad = mk_ledger(&[(1, 1), (2, 0)]);
            assert_eq!(settle_batch_no_rollback(&mut l3_bad, &txs3), Status::Rejected);
            assert_eq!(l3_bad, mk_ledger(&[(1, 0), (2, 1)]));

            // Second-loop negative-balance rollback: (1,0), [1->2 (2)] => Rejected & restored to (1,0)
            let mut l4 = mk_ledger(&[(1, 1), (2, 0)]);
            let txs4 = vec![mk_tx(1, 2, 2)];
            assert_eq!(settle_batch(&mut l4, &txs4), Status::Rejected);
            assert_eq!(l4, mk_ledger(&[(1, 1), (2, 0)]));
        }
    "#;
    let out1 = compile_and_run_rust_harness(&generated_src, settlement_harness)
        .expect("settlement_fast.rs must compile and pass native harness");
    assert_eq!(out1.exit_code, 0, "stderr: {}", out1.stderr);

    // 2. Verify >128-bit BigInt exact arithmetic AND checked `u64` overflow panic via `vouch codegen`!
    let arith_src = r#"
        pub total fn big_add_and_div(a: Int, b: Int) -> Int {
            (a + b) / 2
        }
        pub total fn u64_add(x: u64, y: u64) -> u64 {
            x + y
        }
    "#;
    let f_arith = tmp_dir.join("arith.vch");
    let gen_arith = tmp_dir.join("arith_gen.rs");
    std::fs::write(&f_arith, arith_src).unwrap();
    let (code_a, j_a) = run_json(&[
        "codegen",
        f_arith.to_str().unwrap(),
        "--target",
        "rust",
        "-o",
        gen_arith.to_str().unwrap(),
    ]);
    assert_eq!(code_a, 0, "arith codegen failed: {j_a}");
    let arith_rs = std::fs::read_to_string(&gen_arith).unwrap();

    // Cross-check >128-bit BigInt result in SIR & VCL too
    let (sm_a, res_a) = vouch_sir::compile_single("arith.vch", arith_src);
    let mod_a = res_a.unwrap();
    let big_fn = mod_a.find_function("big_add_and_div").unwrap();
    let huge: BigInt = "10000000000000000000000000000000000000000".parse().unwrap();
    let (sir_big, _) = evaluate_function(
        &mod_a,
        big_fn.id,
        &[SirValue::Int(huge.clone()), SirValue::Int(BigInt::from(4))],
        10_000,
    )
    .unwrap();
    let lowered_a =
        lower_function_env_with_fault(&mod_a, &sm_a, big_fn.id, LowerFault::None).unwrap();
    let admitted_a = admit_env(&lowered_a.env).unwrap();
    let vcl_big_call = vouch_kernel::VclTerm::Call {
        callee: lowered_a.target_def,
        args: vec![
            vouch_kernel::VclTerm::Lit {
                value: VclValue::Int(huge),
                origin: None,
            },
            vouch_kernel::VclTerm::Lit {
                value: VclValue::Int(BigInt::from(4)),
                origin: None,
            },
        ],
        origin: None,
    };
    let (vcl_big, _) = vouch_kernel::eval_closed(&admitted_a, &vcl_big_call, 10_000).unwrap();
    assert_eq!(sir_to_vcl_val(&sir_big, &big_fn.ret_ty), vcl_big);
    assert_eq!(
        sir_big.to_string(),
        "5000000000000000000000000000000000000002"
    );

    let arith_harness = r#"
        use vouch_gen::*;
        use vouch_rt::*;
        fn main() {
            let huge = int_from_str("10000000000000000000000000000000000000000");
            let res = big_add_and_div(&huge, &int(4));
            assert_eq!(res, int_from_str("5000000000000000000000000000000000000002"));

            assert_eq!(u64_add(10u64, 20u64), 30u64);
            let panicked = std::panic::catch_unwind(|| {
                let _ = u64_add(u64::MAX, 1u64);
            })
            .is_err();
            assert!(panicked, "u64 addition overflow must explicitly panic");
        }
    "#;
    let out2 = compile_and_run_rust_harness(&arith_rs, arith_harness)
        .expect("arith_gen.rs must compile and pass native harness");
    assert_eq!(out2.exit_code, 0, "stderr: {}", out2.stderr);
}

#[test]
fn t17_extended_97632_stateful_adapter_ok_regression() {
    let start = Instant::now();
    let root = repo_root();
    let v1_src = std::fs::read_to_string(root.join("examples/settlement/v1.vch")).unwrap();
    let fast_src = std::fs::read_to_string(root.join("examples/settlement/fast.vch")).unwrap();
    // Append a weak-guard variant `settle_batch_weak_guard` to verify both no-guard & weak-guard on all 97,632 cases
    let idx = fast_src.rfind("Status::Rejected => Reject,").unwrap();
    let weak_fn_src = fast_src[fast_src
        .find("pub total fn settle_batch_no_rollback")
        .unwrap()..]
        .replace("settle_batch_no_rollback", "settle_batch_no_rollback_weak")
        .replace(
            "Status::Rejected => Reject,",
            "Status::Rejected if nonnegative(ledger) => Reject,",
        );
    let _ = idx;
    let combined_fast = format!("{fast_src}\n{weak_fn_src}");

    let sources = vec![
        ("v1.vch".to_string(), v1_src),
        ("fast.vch".to_string(), combined_fast),
    ];
    let (_, res) = compile(&sources);
    let module = res.unwrap();
    let model_fn = module.find_function("settle_model").unwrap();
    let ok_fn = module.find_function("settle_batch").unwrap();
    let no_rb_fn = module.find_function("settle_batch_no_rollback").unwrap();
    let weak_fn = module
        .find_function("settle_batch_no_rollback_weak")
        .unwrap();
    let transfer_decl = module.find_struct("Transfer").unwrap();

    let make_tx = |from: u64, to: u64, amount: i64| SirValue::Struct {
        id: transfer_decl.id,
        name: "Transfer".to_string(),
        fields: vec![
            ("from".to_string(), SirValue::U64(from)),
            ("to".to_string(), SirValue::U64(to)),
            ("amount".to_string(), SirValue::Int(BigInt::from(amount))),
        ],
    };

    let mut txs_pool = Vec::with_capacity(15);
    for a in 0..3u64 {
        for b in 0..3u64 {
            if a != b {
                for amt in [1i64, 2i64] {
                    txs_pool.push(make_tx(a, b, amt));
                }
            }
        }
    }
    txs_pool.push(make_tx(0, 1, 0));
    txs_pool.push(make_tx(0, 0, 1));
    txs_pool.push(make_tx(0, 3, 1));

    let mut all_batches: Vec<SirValue> = vec![SirValue::List(vec![])];
    let mut cur_lvl: Vec<Vec<SirValue>> = vec![vec![]];
    for _k in 1..=3 {
        let mut next_lvl = Vec::with_capacity(cur_lvl.len() * 15);
        for prefix in &cur_lvl {
            for t in &txs_pool {
                let mut b = prefix.clone();
                b.push(t.clone());
                next_lvl.push(b);
            }
        }
        all_batches.extend(next_lvl.iter().cloned().map(SirValue::List));
        cur_lvl = next_lvl;
    }

    let mut total_inputs = 0usize;
    let mut commits = 0usize;
    let mut dirty_no_guard = 0usize;
    let mut dirty_weak_guard = 0usize;
    let mut nonneg_dirty = 0usize;
    let zero = BigInt::from(0);

    for b0 in 0..=2i64 {
        for b1 in 0..=2i64 {
            for b2 in 0..=2i64 {
                let mut map = BTreeMap::new();
                map.insert(SirValue::U64(0), SirValue::Int(BigInt::from(b0)));
                map.insert(SirValue::U64(1), SirValue::Int(BigInt::from(b1)));
                map.insert(SirValue::U64(2), SirValue::Int(BigInt::from(b2)));
                let before = SirValue::Map(map);

                for batch in &all_batches {
                    total_inputs += 1;
                    let args = [before.clone(), batch.clone()];

                    let (model_out, _) =
                        evaluate_function(&module, model_fn.id, &args, 10_000).unwrap();
                    if matches!(
                        &model_out,
                        SirValue::Enum { variant_name, .. } if variant_name == "Commit"
                    ) {
                        commits += 1;
                    }

                    // 1. Correct `settle_batch`: 0 violations, 100% matches `settle_model`
                    let ok_via = evaluate_candidate_via(&module, ok_fn, &args, 10_000).unwrap();
                    assert!(ok_via.adapter_ok, "settle_batch violated AdapterOk");
                    assert_eq!(ok_via.projected.as_ref(), Some(&model_out));

                    // 2. Defective `settle_batch_no_rollback` (no guard): catches all 62,874 dirty ledgers
                    let bad_via = evaluate_candidate_via(&module, no_rb_fn, &args, 10_000).unwrap();
                    if !bad_via.adapter_ok {
                        dirty_no_guard += 1;
                        if let Some(SirValue::Map(after_m)) = bad_via.inout_after.get("ledger")
                            && after_m
                                .values()
                                .all(|v| matches!(v, SirValue::Int(n) if n >= &zero))
                        {
                            nonneg_dirty += 1;
                        }
                    } else {
                        assert_eq!(bad_via.projected.as_ref(), Some(&model_out));
                    }

                    // 3. Defective `settle_batch_no_rollback_weak` (weak guard): ALSO catches all 62,874!
                    let weak_via = evaluate_candidate_via(&module, weak_fn, &args, 10_000).unwrap();
                    if !weak_via.adapter_ok {
                        dirty_weak_guard += 1;
                    }
                }
            }
        }
    }

    assert_eq!(total_inputs, 97_632);
    assert_eq!(commits, 14_265);
    assert_eq!(dirty_no_guard, 62_874);
    assert_eq!(dirty_weak_guard, 62_874);
    assert_eq!(nonneg_dirty, 10_962);
    eprintln!(
        "[T17 97,632-case S1 stateful regression] passed in {:.2}s (commits={commits}, dirty={dirty_no_guard}, nonneg_dirty={nonneg_dirty})",
        start.elapsed().as_secs_f64()
    );
}
