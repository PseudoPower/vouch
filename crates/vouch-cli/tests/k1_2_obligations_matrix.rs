//! K1.2 Stage C/D/E integration matrix:
//! - Single-mutation tests on independent source obligations (guard, parameter order,
//!   target candidate, contract version, and Law-only helper definition)
//! - Positive alpha-renaming + whitespace/line-shift certificate reuse
//! - Negative legacy `vcl-k1-v1` certificate rejection (no silent upgrade)
//! - `UserTheorem` vs `ContractLaw` obligation accounting
//! - Malformed `ProofModule` JSON decode + kernel re-check consistency

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;

use num_bigint::BigInt;
use serde_json::Value;
use vouch_cli::run_from_iter;
use vouch_kernel::{
    DefId, EnumId, LemmaDecl, MatchSplitArm, ObligationId, ProofModule, ProofObligation, ProofStep,
    PropertyKind, ReduceRule, StructId, TheoremDecl, VCL_VERSION, VarId, VclBinOp, VclDef,
    VclEnumDecl, VclEnv, VclPattern, VclProp, VclStructDecl, VclTerm, VclType, VclValue, admit_env,
    check_proof_against_obligations,
};

struct Scratch(PathBuf);

impl Scratch {
    fn new(case: &str) -> Self {
        let path = std::env::temp_dir().join(format!(
            "vouch-k12-matrix-{case}-{}-{}",
            std::process::id(),
            std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .unwrap()
                .as_nanos()
        ));
        fs::create_dir(&path).unwrap();
        Self(path)
    }

    fn write(&self, name: &str, text: &str) -> String {
        let file = self.0.join(name);
        fs::write(&file, text).unwrap();
        file.to_str().unwrap().to_owned()
    }

    fn path(&self, name: &str) -> String {
        self.0.join(name).to_str().unwrap().to_owned()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn workspace_root() -> PathBuf {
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
    let val: Value = serde_json::from_str(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "expected JSON output for {args:?}, got parse error {e}; stdout={}, stderr={}",
            out.stdout, out.stderr
        )
    });
    (out.exit_code, val)
}

#[test]
fn k1_2_single_mutations_guard_param_order_candidate_version_and_law_helper() {
    let tmp = Scratch::new("single_mutations");

    let base_vch = r#"
total fn law_only_bonus(x: Int) -> Int { x + 1 }
total fn guard_ok(x: Int) -> bool { x >= 0 }

contract add_c@v1(a: Int, b: Int) -> Int
    requires guard_ok(a)

law sum_law(a: Int, b: Int) for add_c
    requires b >= 0
{
    law_only_bonus(add_c(a, b)) == law_only_bonus(a + b)
}

total fn add_impl(a: Int, b: Int) -> Int implements add_c {
    a + b
}
"#;

    let vpf = r#"
proof_module add_proof for add_impl {
    theorem sum_law for add_impl::sum_law (a: Int, b: Int):
        law_only_bonus(add_impl(a, b)) == law_only_bonus(a + b)
    by {
        unfold add_impl(a, b);
        refl;
    }
}
"#;

    let vch_path = tmp.write("add.vch", base_vch);
    let vpf_path = tmp.write("add.vpf", vpf);
    let cert_path = tmp.path("add.vcert");

    // 1. Baseline prove & audit --no-cache --cert succeed with ContractLaw obligation binding.
    let (c_prove, j_prove) = run_json(&[
        "prove",
        &vch_path,
        "--proof",
        &vpf_path,
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(c_prove, 0, "baseline prove failed: {j_prove}");
    assert_eq!(j_prove["vcl_version"], VCL_VERSION);
    assert_eq!(j_prove["certificates"][0]["property_kind"], "ContractLaw");
    assert_eq!(
        j_prove["certificates"][0]["obligation_id"]["contract_version"],
        "v1"
    );
    assert!(j_prove["certificates"][0]["obligation_digest"].is_string());

    let (c_aud, j_aud) = run_json(&[
        "audit",
        "--no-cache",
        "--proof",
        &vpf_path,
        "--cert",
        &cert_path,
        &vch_path,
    ]);
    assert_eq!(c_aud, 0, "baseline audit failed: {j_aud}");
    assert!(
        j_aud["unproved_universal_obligations"]
            .as_array()
            .unwrap()
            .is_empty(),
        "sum_law should be discharged: {j_aud}"
    );
    assert_eq!(j_aud["covered_obligations"].as_array().unwrap().len(), 1);

    // 2. Single-item mutations: EVERY single mutation MUST invalidate the certificate (exit 4)!
    let mutations: Vec<(&str, String, bool)> = vec![
        (
            "law_guard",
            base_vch.replace("requires b >= 0", "requires b > 0"),
            false,
        ),
        (
            "param_order",
            base_vch.replace("law sum_law(a: Int, b: Int)", "law sum_law(b: Int, a: Int)"),
            true,
        ),
        (
            "target_candidate",
            base_vch.replace(
                "total fn add_impl(a: Int, b: Int) -> Int implements add_c {\n    a + b\n}",
                "total fn add_impl(a: Int, b: Int) -> Int implements add_c {\n    b + a\n}",
            ),
            true,
        ),
        (
            "contract_version",
            base_vch.replace("contract add_c@v1", "contract add_c@v2"),
            false,
        ),
        ("law_only_helper", base_vch.replace("x + 1", "x + 2"), false),
    ];

    for (label, mutated_src, expect_no_cert_reject) in mutations {
        assert_ne!(mutated_src, base_vch, "mutation '{label}' was a no-op");
        let mut_path = tmp.write(&format!("{label}.vch"), &mutated_src);

        let (code, doc) = run_json(&[
            "audit",
            "--no-cache",
            "--proof",
            &vpf_path,
            "--cert",
            &cert_path,
            &mut_path,
        ]);
        assert_eq!(
            code, 4,
            "mutation '{label}' must invalidate original certificate with exit 4, got {code}: {doc}"
        );

        if expect_no_cert_reject {
            let (code_no_cert, doc_no_cert) =
                run_json(&["audit", "--no-cache", "--proof", &vpf_path, &mut_path]);
            assert_eq!(
                code_no_cert, 2,
                "mutation '{label}' without cert must reject mismatched proof with exit 2: {doc_no_cert}"
            );
        }
    }
}

#[test]
fn k1_2_alpha_renaming_positive_and_legacy_v1_cert_negative() {
    let tmp = Scratch::new("alpha_and_legacy");
    let root = workspace_root();
    let v1_orig = fs::read_to_string(root.join("examples/settlement/v1.vch")).unwrap();
    let cons_vpf = root.join("examples/settlement/proofs/conservation.vpf");
    let orig_vch_path = tmp.write("v1.vch", &v1_orig);
    let cert_path = tmp.path("conservation.vcert");

    let (c_p, j_p) = run_json(&[
        "prove",
        &orig_vch_path,
        "--proof",
        cons_vpf.to_str().unwrap(),
        "--cert-out",
        &cert_path,
    ]);
    assert_eq!(c_p, 0, "conservation prove failed: {j_p}");
    assert_eq!(
        j_p["certificates"][0]["vcl_version"],
        vouch_kernel::VCL_VERSION
    );
    assert_eq!(j_p["certificates"][0]["property_kind"], "ContractLaw");

    // Verify original audit discharges ONLY `conservation` and keeps the other 3 laws pending.
    let (c_aud, j_aud) = run_json(&[
        "audit",
        "--no-cache",
        "--proof",
        cons_vpf.to_str().unwrap(),
        "--cert",
        &cert_path,
        &orig_vch_path,
    ]);
    assert_eq!(c_aud, 0, "{j_aud}");
    let unproved: Vec<&str> = j_aud["unproved_universal_obligations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v["property"].as_str().unwrap())
        .collect();
    assert!(!unproved.contains(&"law conservation"));
    assert!(unproved.contains(&"law empty_batch"));
    assert!(unproved.contains(&"law swap_neighbors"));
    assert!(unproved.contains(&"law split_two"));

    // Positive alpha-renaming + comments + blank lines in `law conservation`:
    // reusing the exact original `.vcert` MUST still verify with exit 0!
    let alpha_v1 = v1_orig.replacen(
        "law conservation(before: Ledger, txs: List<Transfer>) for settle {\n    match settle(before, txs) {\n        Commit(after) => after.values().sum() == before.values().sum(),\n        Reject => true,\n    }\n}",
        "// Alpha-renamed parameters & shifted source lines\n\nlaw conservation(ledger_in: Ledger, batch_txs: List<Transfer>) for settle {\n    match settle(ledger_in, batch_txs) {\n        Commit(ledger_out) => ledger_out.values().sum() == ledger_in.values().sum(),\n        Reject => true,\n    }\n}",
        1,
    );
    assert_ne!(alpha_v1, v1_orig);
    let alpha_vch_path = tmp.write("v1_alpha.vch", &alpha_v1);
    let (c_alpha, j_alpha) = run_json(&[
        "audit",
        "--no-cache",
        "--proof",
        cons_vpf.to_str().unwrap(),
        "--cert",
        &cert_path,
        &alpha_vch_path,
    ]);
    assert_eq!(
        c_alpha, 0,
        "alpha-renaming law parameters must remain valid with existing cert: {j_alpha}"
    );
    assert_eq!(j_alpha["verified_cert_file"], cert_path);

    // Negative legacy `vcl-k1-v1` `.vcert`: MUST exit 4 without silent upgrade!
    let legacy_cert_path = tmp.write(
        "legacy_v1.vcert",
        r#"[{
  "vcl_version": "vcl-k1-v1",
  "theorem_id": "settle_model::conservation",
  "target_def": 1,
  "target_name": "settle_model",
  "target_version": null,
  "target_digest": "0000",
  "env_digest": "0000",
  "proof_digest": "0000",
  "scope": "UniversalProved",
  "assumptions": [],
  "rules_used": []
}]"#,
    );
    let (c_leg, j_leg) = run_json(&[
        "audit",
        "--no-cache",
        "--proof",
        cons_vpf.to_str().unwrap(),
        "--cert",
        &legacy_cert_path,
        &orig_vch_path,
    ]);
    assert_eq!(c_leg, 4, "legacy vcl-k1-v1 cert must exit 4: {j_leg}");
    let reason = j_leg["reason"].as_str().unwrap_or("");
    assert!(
        reason.contains("vcl-k1-v1") && reason.contains(vouch_kernel::VCL_VERSION),
        "expected legacy migration explanation, got: {reason}"
    );
}

#[test]
fn k1_2_user_theorem_never_discharges_contract_law() {
    let tmp = Scratch::new("user_theorem");
    let root = workspace_root();
    let v1_path = root.join("examples/settlement/v1.vch");

    let user_vpf = tmp.write(
        "standalone_refl.vpf",
        r#"
proof_module standalone for settle_model {
    type Ledger = Map<u64, Int>;
    theorem my_refl for settle_model::my_refl (before: Ledger, txs: List<Transfer>):
        settle_model(before, txs) == settle_model(before, txs)
    by {
        refl;
    }
}
"#,
    );

    let (c_p, j_p) = run_json(&["prove", v1_path.to_str().unwrap(), "--proof", &user_vpf]);
    assert_eq!(c_p, 0, "{j_p}");
    assert_eq!(j_p["certificates"][0]["property_kind"], "UserTheorem");
    assert!(j_p["certificates"][0]["obligation_id"].is_null());
    assert!(j_p["certificates"][0]["obligation_digest"].is_null());

    let (c_a, j_a) = run_json(&[
        "audit",
        "--no-cache",
        "--proof",
        &user_vpf,
        v1_path.to_str().unwrap(),
    ]);
    assert_eq!(c_a, 0, "{j_a}");
    assert!(j_a["covered_obligations"].as_array().unwrap().is_empty());
    let unproved: Vec<&str> = j_a["unproved_universal_obligations"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v["property"].as_str().unwrap())
        .collect();
    assert!(unproved.contains(&"law conservation"));
    assert!(unproved.contains(&"law empty_batch"));
    assert!(unproved.contains(&"law swap_neighbors"));
    assert!(unproved.contains(&"law split_two"));

    // Existing standalone examples (`abs_ok::nonneg` and `sum::concat_additive`) remain UserTheorem.
    let (c_abs, j_abs) = run_json(&[
        "prove",
        root.join("examples/abs/strict.vch").to_str().unwrap(),
        "--proof",
        root.join("examples/abs/proofs/abs_nonneg.vpf")
            .to_str()
            .unwrap(),
    ]);
    assert_eq!(c_abs, 0, "{j_abs}");
    assert_eq!(j_abs["certificates"][0]["property_kind"], "UserTheorem");
    assert!(j_abs["certificates"][0]["obligation_id"].is_null());

    let (c_sum, j_sum) = run_json(&[
        "prove",
        root.join("examples/sum/spec_sum.vch").to_str().unwrap(),
        "--proof",
        root.join("examples/sum/proofs/sum_concat.vpf")
            .to_str()
            .unwrap(),
    ]);
    assert_eq!(c_sum, 0, "{j_sum}");
    assert_eq!(j_sum["certificates"][0]["property_kind"], "UserTheorem");
    assert!(j_sum["certificates"][0]["obligation_id"].is_null());
}

#[test]
fn k1_2_malformed_proofs_json_roundtrip_still_rejected_by_kernel() {
    let env = admit_env(&VclEnv {
        source_policy_digest: None,
        structs: vec![VclStructDecl {
            id: StructId(0),
            name: "Wrap".to_string(),
            fields: vec![("v".to_string(), VclType::Enum(EnumId(0)))],
        }],
        enums: vec![VclEnumDecl {
            id: EnumId(0),
            name: "Single".to_string(),
            variants: vec![("Only".to_string(), None)],
        }],
        defs: vec![VclDef {
            id: DefId(0),
            name: "seven".to_string(),
            version: None,
            params: vec![],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::int_lit(7),
            origin: None,
        }],
    })
    .unwrap();

    let bogus_enum = VclValue::Enum {
        id: EnumId(0),
        variant_idx: 1,
        payload: None,
    };

    let mut bogus_map = BTreeMap::new();
    bogus_map.insert(VclValue::U64(1), bogus_enum.clone());

    let ob = ProofObligation {
        id: ObligationId {
            property_kind: PropertyKind::ContractLaw,
            target_name: "seven".to_string(),
            target_version: None,
            contract_name: "c_seven".to_string(),
            contract_version: None,
            law_name: "is_seven".to_string(),
        },
        target_def: DefId(0),
        goal: VclProp::Eq(
            VclTerm::Call {
                callee: DefId(0),
                args: vec![],
                origin: None,
            },
            VclTerm::int_lit(7),
        ),
    };

    let malformed_cases: Vec<(&str, ProofModule, Vec<ProofObligation>)> = vec![
        // 1. Invalid Enum nested inside List literal
        (
            "bad_enum_in_list",
            ProofModule {
                module_name: "m1".to_string(),
                helper_defs: vec![],
                lemmas: vec![],
                theorems: vec![TheoremDecl {
                    theorem_id: "seven::m1".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(
                        VclTerm::Lit {
                            value: VclValue::List {
                                elem_ty: VclType::Enum(EnumId(0)),
                                items: vec![bogus_enum.clone()],
                            },
                            origin: None,
                        },
                        VclTerm::Lit {
                            value: VclValue::List {
                                elem_ty: VclType::Enum(EnumId(0)),
                                items: vec![bogus_enum.clone()],
                            },
                            origin: None,
                        },
                    ),
                    proof: ProofStep::Refl(VclTerm::Lit {
                        value: VclValue::List {
                            elem_ty: VclType::Enum(EnumId(0)),
                            items: vec![bogus_enum.clone()],
                        },
                        origin: None,
                    }),
                }],
            },
            vec![],
        ),
        // 2. Invalid Enum nested inside Map literal
        (
            "bad_enum_in_map",
            ProofModule {
                module_name: "m2".to_string(),
                helper_defs: vec![],
                lemmas: vec![],
                theorems: vec![TheoremDecl {
                    theorem_id: "seven::m2".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(
                        VclTerm::Lit {
                            value: VclValue::Map {
                                key_ty: VclType::U64,
                                val_ty: VclType::Enum(EnumId(0)),
                                entries: bogus_map.clone(),
                            },
                            origin: None,
                        },
                        VclTerm::Lit {
                            value: VclValue::Map {
                                key_ty: VclType::U64,
                                val_ty: VclType::Enum(EnumId(0)),
                                entries: bogus_map.clone(),
                            },
                            origin: None,
                        },
                    ),
                    proof: ProofStep::Refl(VclTerm::Lit {
                        value: VclValue::Map {
                            key_ty: VclType::U64,
                            val_ty: VclType::Enum(EnumId(0)),
                            entries: bogus_map,
                        },
                        origin: None,
                    }),
                }],
            },
            vec![],
        ),
        // 3. Invalid Enum nested inside Struct literal in helper_def
        (
            "bad_enum_in_helper_def",
            ProofModule {
                module_name: "m3".to_string(),
                helper_defs: vec![VclDef {
                    id: DefId(100),
                    name: "bad_wrap".to_string(),
                    version: None,
                    params: vec![],
                    ret_ty: VclType::Struct(StructId(0)),
                    requires: None,
                    body: VclTerm::Lit {
                        value: VclValue::Struct {
                            id: StructId(0),
                            fields: vec![bogus_enum.clone()],
                        },
                        origin: None,
                    },
                    origin: None,
                }],
                lemmas: vec![],
                theorems: vec![TheoremDecl {
                    theorem_id: "seven::m3".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(0)),
                    proof: ProofStep::Refl(VclTerm::int_lit(0)),
                }],
            },
            vec![],
        ),
        // 4. Invalid Enum inside MatchSplit pattern literal
        (
            "bad_enum_in_pattern",
            ProofModule {
                module_name: "m4".to_string(),
                helper_defs: vec![],
                lemmas: vec![],
                theorems: vec![TheoremDecl {
                    theorem_id: "seven::m4".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(0)),
                    proof: ProofStep::MatchSplit {
                        scrutinee: VclTerm::Lit {
                            value: VclValue::Enum {
                                id: EnumId(0),
                                variant_idx: 0,
                                payload: None,
                            },
                            origin: None,
                        },
                        arms: vec![MatchSplitArm {
                            pattern: VclPattern::Lit(bogus_enum),
                            eq_hyp_name: "h".to_string(),
                            proof: ProofStep::Refl(VclTerm::int_lit(0)),
                        }],
                    },
                }],
            },
            vec![],
        ),
        // 5. Strict LetBeta dropping `1 / 0`
        (
            "strict_let_div_zero",
            ProofModule {
                module_name: "m5".to_string(),
                helper_defs: vec![],
                lemmas: vec![],
                theorems: vec![TheoremDecl {
                    theorem_id: "seven::m5".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(
                        VclTerm::Let {
                            var: VarId(1),
                            ty: VclType::Int,
                            val: Box::new(VclTerm::Binary {
                                op: VclBinOp::Div,
                                lhs: Box::new(VclTerm::int_lit(1)),
                                rhs: Box::new(VclTerm::int_lit(0)),
                                origin: None,
                            }),
                            body: Box::new(VclTerm::int_lit(7)),
                            origin: None,
                        },
                        VclTerm::int_lit(7),
                    ),
                    proof: ProofStep::StepReduce {
                        from: VclTerm::Let {
                            var: VarId(1),
                            ty: VclType::Int,
                            val: Box::new(VclTerm::Binary {
                                op: VclBinOp::Div,
                                lhs: Box::new(VclTerm::int_lit(1)),
                                rhs: Box::new(VclTerm::int_lit(0)),
                                origin: None,
                            }),
                            body: Box::new(VclTerm::int_lit(7)),
                            origin: None,
                        },
                        to: VclTerm::int_lit(7),
                        rule: ReduceRule::LetBeta,
                    },
                }],
            },
            vec![],
        ),
        // 6. Reflexive theorem colliding with a ContractLaw obligation
        (
            "contract_law_mismatch",
            ProofModule {
                module_name: "m6".to_string(),
                helper_defs: vec![],
                lemmas: vec![LemmaDecl {
                    name: "dummy".to_string(),
                    params: vec![],
                    statement: VclProp::Eq(
                        VclTerm::Lit {
                            value: VclValue::Int(BigInt::from(7)),
                            origin: None,
                        },
                        VclTerm::int_lit(7),
                    ),
                    proof: ProofStep::Refl(VclTerm::int_lit(7)),
                }],
                theorems: vec![TheoremDecl {
                    theorem_id: "seven::is_seven".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(
                        VclTerm::Call {
                            callee: DefId(0),
                            args: vec![],
                            origin: None,
                        },
                        VclTerm::Call {
                            callee: DefId(0),
                            args: vec![],
                            origin: None,
                        },
                    ),
                    proof: ProofStep::Refl(VclTerm::Call {
                        callee: DefId(0),
                        args: vec![],
                        origin: None,
                    }),
                }],
            },
            vec![ob],
        ),
    ];

    for (label, pm, obs) in malformed_cases {
        let direct = check_proof_against_obligations(&env, &obs, &pm, 20_000);
        assert!(
            direct.is_err(),
            "case '{label}' must be rejected directly by vouch-kernel, got {direct:?}"
        );
        let json = vouch_proof::proof_module_to_json(&pm).unwrap();
        let decoded = vouch_proof::proof_module_from_json(&json).unwrap();
        let after_json = check_proof_against_obligations(&env, &obs, &decoded, 20_000);
        assert_eq!(
            after_json, direct,
            "case '{label}' must receive identical rejection after JSON round-trip"
        );
    }
}
