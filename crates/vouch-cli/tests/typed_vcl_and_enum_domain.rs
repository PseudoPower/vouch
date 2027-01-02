#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use num_bigint::BigInt;
use serde_json::Value;

use vouch_cli::domain::load_toml_domains;
use vouch_cli::{run_from_iter, sir_to_vcl_val, sir_to_vcl_val_in_module};
use vouch_explore::{InputDomainSpec, SirValue};
use vouch_front::ast::ValType;
use vouch_front::span::DiagCode;
use vouch_kernel::{EnumId, StructId, VclType, VclValue};
use vouch_sir::{SirParam, SirParamMode, compile_single};

struct TempDirGuard {
    path: PathBuf,
}

impl TempDirGuard {
    fn new(prefix: &str) -> Self {
        static NEXT: AtomicU64 = AtomicU64::new(0);
        let id = NEXT.fetch_add(1, Ordering::Relaxed);
        let path = std::env::temp_dir().join(format!("{prefix}_{}_{}", std::process::id(), id));
        fs::create_dir_all(&path).expect("create temp dir");
        Self { path }
    }

    fn write(&self, name: &str, contents: &str) -> PathBuf {
        let p = self.path.join(name);
        if let Some(parent) = p.parent() {
            fs::create_dir_all(parent).expect("create parent dir");
        }
        fs::write(&p, contents).expect("write temp file");
        p
    }

    fn path(&self) -> &Path {
        &self.path
    }
}

impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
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
fn t01_module_aware_typed_vcl_lowering_for_empty_nested_containers() {
    let src = r#"
        pub struct Item { id: u64, val: Int }
        pub type ItemMap = Map<u64, Item>
        pub struct Holder { items: List<Item>, by_id: ItemMap, opt: Option<Item> }
        pub enum Wrap { Empty, Boxed(Holder) }

        contract wrap_spec(flag: bool, item_val: Int) -> Wrap
            ensures |w| match w {
                Empty => !flag,
                Boxed(_) => flag,
            }

        pub total fn build_wrap(flag: bool, item_val: Int) -> Wrap
            implements wrap_spec
        {
            if flag {
                if item_val == 0 {
                    Boxed(Holder {
                        items: [],
                        by_id: ItemMap {},
                        opt: None,
                    })
                } else {
                    let it = Item { id: 1u64, val: item_val };
                    Boxed(Holder {
                        items: [it],
                        by_id: ItemMap { 1u64: it },
                        opt: Some(it),
                    })
                }
            } else {
                Empty
            }
        }

        decision DEC_WRAP_EMPTY for wrap_spec {
            input: (false, 0),
            expect: Empty,
        }

        decision DEC_WRAP_BOXED_ALL_EMPTY for wrap_spec {
            input: (true, 0),
            expect: Boxed(Holder { items: [], by_id: ItemMap {}, opt: None }),
        }

        decision DEC_WRAP_BOXED_POPULATED for wrap_spec {
            input: (true, 7),
            expect: Boxed(Holder {
                items: [Item { id: 1u64, val: 7 }],
                by_id: ItemMap { 1u64: Item { id: 1u64, val: 7 } },
                opt: Some(Item { id: 1u64, val: 7 }),
            }),
        }

        decision DEC_WRAP_WHERE_EMPTY for wrap_spec {
            input: (true, 0),
            expect_where: |w| match w {
                Boxed(h) => h.items.is_empty() && h.by_id.len() == 0,
                Empty => false,
            },
        }

        contract holder_spec(empty_all: bool) -> Holder
            ensures |h| if empty_all {
                h.items.is_empty() && h.by_id.len() == 0
            } else {
                h.items.len() == 1 && h.by_id.len() == 1
            }

        pub total fn build_holder(empty_all: bool) -> Holder
            implements holder_spec
        {
            if empty_all {
                Holder {
                    items: [],
                    by_id: ItemMap {},
                    opt: None,
                }
            } else {
                let it = Item { id: 2u64, val: 9 };
                Holder {
                    items: [it],
                    by_id: ItemMap { 2u64: it },
                    opt: None,
                }
            }
        }

        decision DEC_HOLDER_ALL_EMPTY for holder_spec {
            input: (true),
            expect: Holder { items: [], by_id: ItemMap {}, opt: None },
        }

        decision DEC_HOLDER_OPT_NONE_WITH_ENTRIES for holder_spec {
            input: (false),
            expect: Holder {
                items: [Item { id: 2u64, val: 9 }],
                by_id: ItemMap { 2u64: Item { id: 2u64, val: 9 } },
                opt: None,
            },
        }
    "#;

    let tmp = TempDirGuard::new("vouch_typed_vcl");
    let vch_path = tmp.write("nested_empty.vch", src);
    let vch_str = vch_path.to_str().unwrap();

    // Direct check of module-aware lowering vs untyped legacy fallback on empty nested containers.
    let (_, sir_res) = compile_single("nested_empty.vch", src);
    let module = sir_res.expect("compile nested_empty.vch");
    let item_decl = module.find_struct("Item").expect("Item struct");
    let holder_decl = module.find_struct("Holder").expect("Holder struct");
    let wrap_decl = module.find_enum("Wrap").expect("Wrap enum");
    let wrap_ty = ValType::Enum(wrap_decl.id, wrap_decl.name.clone());
    let boxed_idx = wrap_decl
        .variants
        .iter()
        .position(|(n, _)| n == "Boxed")
        .expect("Boxed variant");
    let sir_boxed_empty = SirValue::Enum {
        id: wrap_decl.id,
        enum_name: wrap_decl.name.clone(),
        variant_idx: boxed_idx,
        variant_name: "Boxed".to_string(),
        payload: Some(Box::new(SirValue::Struct {
            id: holder_decl.id,
            name: holder_decl.name.clone(),
            fields: vec![
                ("items".to_string(), SirValue::List(vec![])),
                ("by_id".to_string(), SirValue::Map(BTreeMap::new())),
                ("opt".to_string(), SirValue::Option(None)),
            ],
        })),
    };
    let expected_vcl = VclValue::Enum {
        id: EnumId(wrap_decl.id.0),
        variant_idx: boxed_idx,
        payload: Some(Box::new(VclValue::Struct {
            id: StructId(holder_decl.id.0),
            fields: vec![
                VclValue::List {
                    elem_ty: VclType::Struct(StructId(item_decl.id.0)),
                    items: vec![],
                },
                VclValue::Map {
                    key_ty: VclType::U64,
                    val_ty: VclType::Struct(StructId(item_decl.id.0)),
                    entries: BTreeMap::new(),
                },
                VclValue::Option {
                    elem_ty: VclType::Struct(StructId(item_decl.id.0)),
                    value: None,
                },
            ],
        })),
    };
    assert_eq!(
        sir_to_vcl_val_in_module(&module, &sir_boxed_empty, &wrap_ty),
        expected_vcl
    );
    // Without module declarations, nested empty fields fall back to Int-typed placeholders.
    assert_ne!(sir_to_vcl_val(&sir_boxed_empty, &wrap_ty), expected_vcl);

    // `vouch check --kernel` on `build_wrap` (DECs + bounded input domain).
    let (code_wrap, j_wrap) = run_json(&[
        "check",
        vch_str,
        "--target",
        "build_wrap",
        "--input",
        "flag=false..=true, item_val=0..=1",
        "--kernel",
    ]);
    assert_eq!(
        code_wrap, 0,
        "build_wrap check --kernel failed (exit={code_wrap}): {j_wrap}"
    );
    assert_eq!(j_wrap["finding"], "BoundedPassed");
    let wrap_certs = j_wrap["kernel_certificates"]
        .as_array()
        .expect("kernel_certificates array");
    assert!(
        !wrap_certs.is_empty(),
        "expected non-empty kernel_certificates for build_wrap: {j_wrap}"
    );
    assert_eq!(
        j_wrap["decision_verifications"]
            .as_array()
            .expect("decision_verifications")
            .len(),
        4
    );

    // `vouch check --kernel` on `build_holder` (direct Struct return with empty containers & None).
    let (code_holder, j_holder) = run_json(&[
        "check",
        vch_str,
        "--target",
        "build_holder",
        "--input",
        "empty_all=false..=true",
        "--kernel",
    ]);
    assert_eq!(
        code_holder, 0,
        "build_holder check --kernel failed (exit={code_holder}): {j_holder}"
    );
    assert_eq!(j_holder["finding"], "BoundedPassed");
    assert!(
        !j_holder["kernel_certificates"]
            .as_array()
            .expect("kernel_certificates")
            .is_empty()
    );
    assert_eq!(
        j_holder["decision_verifications"]
            .as_array()
            .expect("decision_verifications")
            .len(),
        2
    );

    // `vouch audit --no-cache` passes on both targets with all closed DEC goals proved.
    for (target, expected_goals) in [("build_wrap", 4usize), ("build_holder", 2usize)] {
        let (code_aud, j_aud) = run_json(&["audit", "--no-cache", "--show", target, vch_str]);
        assert_eq!(code_aud, 0, "audit --no-cache failed for {target}: {j_aud}");
        assert_eq!(j_aud["admitted"], true);
        let closed_goals = j_aud["closed_goals"]
            .as_array()
            .expect("closed_goals array");
        assert_eq!(closed_goals.len(), expected_goals);
        for g in closed_goals {
            let st = g["status"].as_str().unwrap_or("");
            assert!(
                st == "ProvedClosedEvalEq" || st == "ProvedClosedEvalPred",
                "unexpected closed goal status for {target}: {g}"
            );
        }
    }
}

#[test]
fn t02_toml_domain_enum_option_tuple_and_enum_keyed_map() {
    let src = r#"
        pub enum Pool { App, System, Background }
        pub enum Action { Keep, Add(Int), Pair((Int, bool)) }

        contract eval_mix_spec(p: Pool, a: Action, opt: Option<Int>, pair: (Int, bool)) -> Int
            ensures |res| res >= 0

        pub total fn eval_mix_ok(p: Pool, a: Action, opt: Option<Int>, pair: (Int, bool)) -> Int
            implements eval_mix_spec
        {
            let p_score = match p {
                App => 1,
                System => 2,
                Background => 3,
            };
            let a_score = match a {
                Keep => 0,
                Add(n) => if n >= 0 { n } else { 0 - n },
                Pair(t) => if t.1 {
                    if t.0 >= 0 { t.0 } else { 0 - t.0 }
                } else {
                    0
                },
            };
            let o_score = match opt {
                Some(v) => if v >= 0 { v } else { 0 - v },
                None => 0,
            };
            let t_score = if pair.1 && pair.0 > 0 { pair.0 } else { 0 };
            p_score + a_score + o_score + t_score
        }

        pub total fn eval_mix_buggy(p: Pool, a: Action, opt: Option<Int>, pair: (Int, bool)) -> Int
            implements eval_mix_spec
        {
            match p {
                Background => -1,
                _ => match a {
                    Pair(t) => if t.1 && t.0 > 10 { -5 } else { 1 },
                    _ => match opt {
                        Some(v) if v > 5 => -2,
                        _ => if pair.1 && pair.0 > 100 { -3 } else { 1 },
                    },
                },
            }
        }
    "#;

    let tmp = TempDirGuard::new("vouch_enum_domain");
    let vch_path = tmp.write("enum_domain.vch", src);
    let vch_str = vch_path.to_str().unwrap();

    let ok_toml = r#"
        [[inputs]]
        p = "App"
        a = { Add = 5 }
        opt = "None"
        pair = [1, true]

        [[inputs]]
        p = { variant = "System" }
        a = { variant = "Pair", value = [1, true] }
        opt = { None = true }
        pair = [2, false]

        [[inputs]]
        p = { Background = true }
        a = "Keep"
        opt = { Some = 9 }
        pair = [4, true]

        [[inputs]]
        p = { App = {} }
        a = { variant = "Keep" }
        opt = { None = {} }
        pair = [0, false]
    "#;
    let ok_dom = tmp.write("ok.toml", ok_toml);

    // `vouch check` (and `--kernel`) passes on all 4 TOML points covering Enum/Option/Tuple forms.
    let (code_chk, j_chk) = run_json(&[
        "check",
        vch_str,
        "--target",
        "eval_mix_ok",
        "--domain",
        ok_dom.to_str().unwrap(),
        "--kernel",
    ]);
    assert_eq!(code_chk, 0, "eval_mix_ok check failed: {j_chk}");
    assert_eq!(j_chk["finding"], "BoundedPassed");
    assert_eq!(j_chk["inputs_tried"], 4);
    assert_eq!(j_chk["valid_calls"], 4);
    assert!(
        !j_chk["kernel_certificates"]
            .as_array()
            .expect("kernel_certificates")
            .is_empty()
    );

    // `vouch falsify` on `eval_mix_ok` passes cleanly with `--domain`.
    let (code_fal_ok, j_fal_ok) = run_json(&[
        "falsify",
        vch_str,
        "--target",
        "eval_mix_ok",
        "--domain",
        ok_dom.to_str().unwrap(),
    ]);
    assert_eq!(code_fal_ok, 0, "eval_mix_ok falsify failed: {j_fal_ok}");
    assert_eq!(j_fal_ok["finding"], "BoundedPassed");

    // `vouch falsify` on `eval_mix_buggy` finds counterexample from TOML domain and shrinks it.
    let falsify_toml = r#"
        [[inputs]]
        p = { Background = true }
        a = { variant = "Pair", value = [15, true] }
        opt = { Some = 10 }
        pair = [1, true]
    "#;
    let falsify_dom = tmp.write("falsify.toml", falsify_toml);
    let (code_fal_bad, j_fal_bad) = run_json(&[
        "falsify",
        vch_str,
        "--target",
        "eval_mix_buggy",
        "--domain",
        falsify_dom.to_str().unwrap(),
    ]);
    assert_eq!(
        code_fal_bad, 1,
        "eval_mix_buggy falsify must fail (exit 1): {j_fal_bad}"
    );
    assert_eq!(j_fal_bad["finding"], "Falsified");
    let shrink = &j_fal_bad["shrink"];
    assert!(shrink.is_object(), "expected shrink report: {j_fal_bad}");
    assert_eq!(shrink["minimality"], "LocalMinimum");
    assert_eq!(shrink["shrunk_input"]["p"], serde_json::json!("App"));
    assert_eq!(shrink["shrunk_input"]["a"], serde_json::json!("Keep"));
    assert_eq!(
        shrink["shrunk_input"]["opt"],
        serde_json::json!({ "Some": 6 })
    );
    assert_eq!(
        shrink["shrunk_input"]["pair"],
        serde_json::json!([0, false])
    );

    // Payload-variant shrinking: when `p = App` and `opt = None`, `Pair((15, true))` shrinks to `Pair((11, true))`.
    let falsify_payload_toml = r#"
        [[inputs]]
        p = "App"
        a = { variant = "Pair", value = [15, true] }
        opt = "None"
        pair = [1, true]
    "#;
    let falsify_payload_dom = tmp.write("falsify_payload.toml", falsify_payload_toml);
    let (code_fal_pay, j_fal_pay) = run_json(&[
        "falsify",
        vch_str,
        "--target",
        "eval_mix_buggy",
        "--domain",
        falsify_payload_dom.to_str().unwrap(),
    ]);
    assert_eq!(code_fal_pay, 1, "payload falsify must fail: {j_fal_pay}");
    let shrink_pay = &j_fal_pay["shrink"];
    assert_eq!(shrink_pay["minimality"], "LocalMinimum");
    assert_eq!(
        shrink_pay["shrunk_input"]["a"]["Pair"][0],
        serde_json::json!(11)
    );
    assert_eq!(
        shrink_pay["shrunk_input"]["a"]["Pair"][1],
        serde_json::json!(true)
    );
    assert_eq!(
        shrink_pay["shrunk_input"]["pair"],
        serde_json::json!([0, false])
    );

    // Note: `vouch-front` currently restricts `.vch` `Map<K, V>` keys to `u64 | Int | Bool`,
    // so `Map<Pool, Int>` TOML domain parsing is exercised directly via `load_toml_domains` here.
    let (_, sir_res) = compile_single("enum_domain.vch", src);
    let module = sir_res.expect("compile enum_domain.vch");
    let pool_decl = module.find_enum("Pool").expect("Pool enum");
    let action_decl = module.find_enum("Action").expect("Action enum");

    let mk_pool = |variant_name: &str| {
        let variant_idx = pool_decl
            .variants
            .iter()
            .position(|(n, _)| n == variant_name)
            .expect("pool variant");
        SirValue::Enum {
            id: pool_decl.id,
            enum_name: pool_decl.name.clone(),
            variant_idx,
            variant_name: variant_name.to_string(),
            payload: None,
        }
    };

    let map_params = vec![SirParam {
        id: vouch_sir::SirLocalId(0),
        mode: SirParamMode::In,
        name: "quotas".to_string(),
        ty: ValType::Map(
            Box::new(ValType::Enum(pool_decl.id, pool_decl.name.clone())),
            Box::new(ValType::Int),
        ),
        span: pool_decl.span,
    }];
    let map_toml = r#"
        [[inputs]]
        quotas = { App = 10, System = 20 }

        [[inputs]]
        quotas = [{ key = "Background", value = 5 }]
    "#;
    let loaded = load_toml_domains(&module, map_toml, &map_params, None)
        .expect("load Map<Pool, Int> TOML domain");
    let Some(InputDomainSpec::ExplicitPoints { points, .. }) = loaded.input else {
        panic!("expected ExplicitPoints for Map<Pool, Int>");
    };
    let expected_p0 = SirValue::Map(BTreeMap::from([
        (mk_pool("App"), SirValue::Int(BigInt::from(10))),
        (mk_pool("System"), SirValue::Int(BigInt::from(20))),
    ]));
    let expected_p1 = SirValue::Map(BTreeMap::from([(
        mk_pool("Background"),
        SirValue::Int(BigInt::from(5)),
    )]));
    assert_eq!(points, vec![vec![expected_p0], vec![expected_p1]]);

    // Invalid Map<Enum, Int> TOML table keys must fail with E0002InvalidDomain.
    let bad_pool_map_toml = r#"
        [[inputs]]
        quotas = { Missing = 1 }
    "#;
    let err_unknown_key = load_toml_domains(&module, bad_pool_map_toml, &map_params, None)
        .err()
        .expect("unknown Pool key must fail");
    assert_eq!(err_unknown_key.code, DiagCode::E0002InvalidDomain);

    let action_map_params = vec![SirParam {
        id: vouch_sir::SirLocalId(0),
        mode: SirParamMode::In,
        name: "actions".to_string(),
        ty: ValType::Map(
            Box::new(ValType::Enum(action_decl.id, action_decl.name.clone())),
            Box::new(ValType::Int),
        ),
        span: action_decl.span,
    }];
    let bad_action_map_toml = r#"
        [[inputs]]
        actions = { Add = 1 }
    "#;
    let err_payload_key = load_toml_domains(&module, bad_action_map_toml, &action_map_params, None)
        .err()
        .expect("payload enum variant as TOML table map key must fail");
    assert_eq!(err_payload_key.code, DiagCode::E0002InvalidDomain);

    // Invalid TOML cases through CLI `check` & `falsify` return exit != 0 (`E0002InvalidDomain`).
    let invalid_tomls: &[(&str, &str)] = &[
        (
            "unknown_enum_variant",
            r#"
                [[inputs]]
                p = "UnknownPool"
                a = "Keep"
                opt = "None"
                pair = [1, true]
            "#,
        ),
        (
            "payload_variant_as_bare_string",
            r#"
                [[inputs]]
                p = "App"
                a = "Add"
                opt = "None"
                pair = [1, true]
            "#,
        ),
        (
            "payload_variant_missing_value",
            r#"
                [[inputs]]
                p = "App"
                a = { variant = "Add" }
                opt = "None"
                pair = [1, true]
            "#,
        ),
        (
            "unit_variant_with_value",
            r#"
                [[inputs]]
                p = "App"
                a = { variant = "Keep", value = 1 }
                opt = "None"
                pair = [1, true]
            "#,
        ),
        (
            "variant_table_unexpected_key",
            r#"
                [[inputs]]
                p = "App"
                a = { variant = "Add", value = 5, extra = 1 }
                opt = "None"
                pair = [1, true]
            "#,
        ),
        (
            "unit_variant_false_value",
            r#"
                [[inputs]]
                p = { App = false }
                a = "Keep"
                opt = "None"
                pair = [1, true]
            "#,
        ),
        (
            "option_invalid_string",
            r#"
                [[inputs]]
                p = "App"
                a = "Keep"
                opt = "Some"
                pair = [1, true]
            "#,
        ),
        (
            "option_none_false",
            r#"
                [[inputs]]
                p = "App"
                a = "Keep"
                opt = { None = false }
                pair = [1, true]
            "#,
        ),
        (
            "option_unknown_key",
            r#"
                [[inputs]]
                p = "App"
                a = "Keep"
                opt = { Maybe = 1 }
                pair = [1, true]
            "#,
        ),
        (
            "tuple_arity_mismatch",
            r#"
                [[inputs]]
                p = "App"
                a = "Keep"
                opt = "None"
                pair = [1]
            "#,
        ),
    ];

    for (idx, (label, bad_toml)) in invalid_tomls.iter().enumerate() {
        let bad_path = tmp.write(&format!("bad_{idx}_{label}.toml"), bad_toml);
        let bad_str = bad_path.to_str().unwrap();
        for cmd in ["check", "falsify"] {
            let (code, j_err) =
                run_json(&[cmd, vch_str, "--target", "eval_mix_ok", "--domain", bad_str]);
            assert_ne!(
                code, 0,
                "{cmd} should fail on invalid TOML case '{label}': {j_err}"
            );
            let diags = j_err["diagnostics"]
                .as_array()
                .unwrap_or_else(|| panic!("{cmd} '{label}' missing diagnostics: {j_err}"));
            assert!(
                diags.iter().any(|d| d["code"] == "E0002"),
                "{cmd} '{label}' expected E0002InvalidDomain diagnostic, got: {j_err}"
            );
        }
    }

    let _ = tmp.path();
}
