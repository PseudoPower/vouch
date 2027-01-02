#![forbid(unsafe_code)]

use std::collections::BTreeMap;

use num_bigint::BigInt;

use vouch_explore::{
    CheckFinding, CorpusCase, InputDomainSpec, MinimalityStatus, SamplingProfile, ScalarDomain,
    SearchBudget, ShrinkBudget, SirEvalError, SirValue, TypedCorpusValue, check_candidate,
    check_candidate_with_corpus, diff_candidates, evaluate_function, falsify_candidate,
    load_corpus, save_corpus, shrink_counterexample,
};
use vouch_sir::{SIR_VERSION, compile_single};

const CHECKED_EXPLORE_VCH: &str = r#"
pub total fn is_sorted(xs: List<Int>) -> bool {
    let mut i = 0;
    for _ in xs {
        if i + 1 < xs.len() {
            match (xs.get(i), xs.get(i + 1)) {
                (Some(a), Some(b)) if a > b => return false,
                _ => {}
            }
        }
        i = i + 1;
    }
    true
}

pub total fn is_nonneg(x: Int) -> bool {
    x >= 0
}

pub total fn is_nonzero(x: Int) -> bool {
    x != 0
}

pub total fn is_even(x: Int) -> bool {
    x % 2 == 0
}

pub type SortedInts = Checked<List<Int>, is_sorted>
pub type NonNegInt  = Checked<Int, is_nonneg>
pub type NonZeroInt = Checked<Int, is_nonzero>
pub type EvenInt    = Checked<Int, is_even>

pub total fn head_if_sorted(xs: List<Int>) -> Option<Int> {
    match SortedInts::check(xs) {
        Some(s) => s.value().get(0),
        None => None,
    }
}

pub total fn check_sorted_passthrough(xs: List<Int>) -> Option<SortedInts> {
    Checked::<List<Int>, is_sorted>::check(xs)
}

pub total fn checked_eq_and_unwrap(a: Int, b: Int) -> (bool, Option<Int>) {
    match (NonNegInt::check(a), NonNegInt::check(b)) {
        (Some(ca), Some(cb)) => (ca == cb, Some(ca.value() + cb.value())),
        _ => (false, None),
    }
}

pub contract make_nonneg(x: Int) -> NonNegInt
    ensures |res| res.value() >= 0

pub total fn clamp_nonneg_ok(x: Int) -> NonNegInt
    implements make_nonneg
{
    if x >= 0 {
        NonNegInt::from_proved(x)
    } else {
        NonNegInt::from_proved(0)
    }
}

// Bogus candidate bypassing guard: constructs `from_proved(x)` on negative `x`!
pub total fn bogus_from_proved(x: Int) -> NonNegInt
    implements make_nonneg
{
    NonNegInt::from_proved(x)
}

// Contract taking `SortedInts` directly so sampling + shrinking must preserve `is_sorted`!
pub contract sum_sorted_contract(s: SortedInts) -> Int
    ensures |res| res == s.value().sum()

// Buggy candidate: off-by-one whenever `s.value().len() >= 2 && s.value().sum() >= 3`
pub total fn buggy_sum_sorted(s: SortedInts) -> Int
    implements sum_sorted_contract
{
    let xs = s.value();
    if xs.len() >= 2 && xs.sum() >= 3 {
        xs.sum() + 1
    } else {
        xs.sum()
    }
}

// Contract taking `NonNegInt`: buggy for `n.value() >= 4`
pub contract echo_nonneg(n: NonNegInt) -> Int
    ensures |res| res == n.value()

pub total fn buggy_echo_nonneg(n: NonNegInt) -> Int
    implements echo_nonneg
{
    if n.value() >= 4 {
        n.value() + 1
    } else {
        n.value()
    }
}

// Contract taking `EvenInt`: buggy for `e.value() >= 4` (tests 2-hop parity-preserving shrink!)
pub contract echo_even(e: EvenInt) -> Int
    ensures |res| res == e.value()

pub total fn buggy_echo_even(e: EvenInt) -> Int
    implements echo_even
{
    if e.value() >= 4 {
        e.value() + 2
    } else {
        e.value()
    }
}
"#;

#[test]
fn test_checked_eval_display_json_and_equality() {
    assert_eq!(SIR_VERSION, "sir-s3-v0");

    let (_sm, res) = compile_single("checked_explore.vch", CHECKED_EXPLORE_VCH);
    let module = res.unwrap_or_else(|ds| panic!("compile failed: {ds:?}"));

    let head_fn = module.find_function("head_if_sorted").unwrap();
    let pass_fn = module.find_function("check_sorted_passthrough").unwrap();
    let eq_fn = module.find_function("checked_eq_and_unwrap").unwrap();
    let clamp_fn = module.find_function("clamp_nonneg_ok").unwrap();

    // 1. `head_if_sorted` returns `Some(head)` for sorted lists and `None` for unsorted lists.
    let sorted_arg = SirValue::List(vec![
        SirValue::Int(BigInt::from(3)),
        SirValue::Int(BigInt::from(7)),
        SirValue::Int(BigInt::from(9)),
    ]);
    let unsorted_arg = SirValue::List(vec![
        SirValue::Int(BigInt::from(5)),
        SirValue::Int(BigInt::from(2)),
    ]);

    let (head_ok, _) = evaluate_function(
        &module,
        head_fn.id,
        std::slice::from_ref(&sorted_arg),
        20_000,
    )
    .expect("head_if_sorted on sorted list");
    assert_eq!(
        head_ok,
        SirValue::Option(Some(Box::new(SirValue::Int(BigInt::from(3)))))
    );

    let (head_bad, _) = evaluate_function(
        &module,
        head_fn.id,
        std::slice::from_ref(&unsorted_arg),
        20_000,
    )
    .expect("head_if_sorted on unsorted list");
    assert_eq!(head_bad, SirValue::Option(None));

    // 2. `Checked::check` wraps valid values in `SirValue::Checked`; verify Display and JSON Serialize.
    let (wrapped_opt, _) = evaluate_function(&module, pass_fn.id, &[sorted_arg], 20_000).unwrap();
    let SirValue::Option(Some(boxed_checked)) = wrapped_opt else {
        panic!("expected Some(Checked)");
    };
    assert_eq!(boxed_checked.to_string(), "Checked<is_sorted>([3, 7, 9])");
    let json_val = serde_json::to_value(boxed_checked.as_ref()).unwrap();
    assert_eq!(json_val, serde_json::json!({ "Checked": [3, 7, 9] }));

    let (rejected_opt, _) =
        evaluate_function(&module, pass_fn.id, &[unsorted_arg], 20_000).unwrap();
    assert_eq!(rejected_opt, SirValue::Option(None));

    // 3. Equality (`==`) and `.value()` arithmetic on `Checked<Int, is_nonneg>`.
    let (eq_same, _) = evaluate_function(
        &module,
        eq_fn.id,
        &[
            SirValue::Int(BigInt::from(5)),
            SirValue::Int(BigInt::from(5)),
        ],
        20_000,
    )
    .unwrap();
    assert_eq!(
        eq_same,
        SirValue::Tuple(vec![
            SirValue::Bool(true),
            SirValue::Option(Some(Box::new(SirValue::Int(BigInt::from(10))))),
        ])
    );

    let (eq_neg, _) = evaluate_function(
        &module,
        eq_fn.id,
        &[
            SirValue::Int(BigInt::from(-1)),
            SirValue::Int(BigInt::from(5)),
        ],
        20_000,
    )
    .unwrap();
    assert_eq!(
        eq_neg,
        SirValue::Tuple(vec![SirValue::Bool(false), SirValue::Option(None)])
    );

    // 4. Valid `from_proved` passes `check_candidate` across negative & positive inputs,
    //    and `diff_candidates` across shifted-FnId modules compares `SirValue::Checked` cleanly.
    let in_dom = InputDomainSpec::Product {
        param_domains: vec![(
            "x".to_string(),
            ScalarDomain::int_range(BigInt::from(-5), BigInt::from(5), "-5..=5").unwrap(),
        )],
    };
    let check_clamp = check_candidate(
        &module,
        clamp_fn,
        Some(&in_dom),
        None,
        &[],
        SearchBudget::default(),
    );
    assert_eq!(check_clamp.finding, CheckFinding::BoundedPassed);

    let shifted_src = format!("pub total fn extra_helper() -> Int {{ 0 }}\n{CHECKED_EXPLORE_VCH}");
    let (_sm2, res2) = compile_single("shifted.vch", &shifted_src);
    let mod2 = res2.unwrap();
    let clamp_fn2 = mod2.find_function("clamp_nonneg_ok").unwrap();
    assert_ne!(clamp_fn.id, clamp_fn2.id);
    let diff_rep = diff_candidates(
        &module,
        clamp_fn,
        &mod2,
        clamp_fn2,
        Some(&in_dom),
        &[],
        SearchBudget::default(),
    );
    assert_eq!(
        diff_rep.finding,
        vouch_explore::DiffFinding::NoDifferenceInDomain
    );
}

#[test]
fn test_bogus_from_proved_caught_dynamically_in_eval_check_and_falsify() {
    let (_sm, res) = compile_single("checked_explore.vch", CHECKED_EXPLORE_VCH);
    let module = res.unwrap();
    let bogus_fn = module.find_function("bogus_from_proved").unwrap();

    // 1. Direct evaluation fails closed with `DomainError { op: "checked_from_proved", .. }`.
    let err = evaluate_function(
        &module,
        bogus_fn.id,
        &[SirValue::Int(BigInt::from(-7))],
        20_000,
    )
    .expect_err("bogus Checked::from_proved(-7) must fail closed dynamically");
    match err {
        SirEvalError::DomainError { op, message, .. } => {
            assert_eq!(op, "checked_from_proved");
            assert!(message.contains("is_nonneg"), "unexpected msg: {message}");
        }
        other => panic!("expected DomainError, got {other:?}"),
    }

    // 2. `check_candidate` and `falsify_candidate` catch bogus `from_proved` as `Falsified`
    //    (`RuntimeDomainError`) and shrink `-50` all the way down to `-1`!
    let in_dom = InputDomainSpec::ExplicitPoints {
        param_names: vec!["x".to_string()],
        points: vec![
            vec![SirValue::Int(BigInt::from(10))],
            vec![SirValue::Int(BigInt::from(-50))],
        ],
        display: "2 explicit point(s)".to_string(),
    };
    let falsify_rep = falsify_candidate(
        &module,
        bogus_fn,
        Some(&in_dom),
        None,
        &[],
        SearchBudget::default(),
        ShrinkBudget::default(),
    );
    assert_eq!(falsify_rep.finding, CheckFinding::Falsified);
    let shrink = falsify_rep.shrink.expect("expected shrink report");
    assert_eq!(shrink.final_failure.kind, "RuntimeDomainError");
    assert_eq!(
        shrink.shrunk_input.get("x"),
        Some(&SirValue::Int(BigInt::from(-1))),
        "bogus from_proved counterexample -50 must shrink to -1"
    );
}

#[test]
fn test_checked_sampling_shrinking_and_corpus_roundtrip_preserve_predicate() {
    let (_sm, res) = compile_single("checked_explore.vch", CHECKED_EXPLORE_VCH);
    let module = res.unwrap();

    let is_sorted_fn = module.find_function("is_sorted").unwrap();
    let is_nonneg_fn = module.find_function("is_nonneg").unwrap();
    let is_even_fn = module.find_function("is_even").unwrap();

    let buggy_sorted = module.find_function("buggy_sum_sorted").unwrap();
    let buggy_nonneg = module.find_function("buggy_echo_nonneg").unwrap();
    let buggy_even = module.find_function("buggy_echo_even").unwrap();

    // 1. Bounded sampling on `Checked<List<Int>, is_sorted>` and `Checked<Int, is_nonneg>`:
    //    every sampled value MUST satisfy its predicate `P`!
    let profile = SamplingProfile {
        u64_keys: vec![1, 2],
        balance_min: -2,
        balance_max: 3,
        tx_amounts: vec![1, 2],
        list_max_len: 3,
    };
    let sorted_ty = &buggy_sorted.params[0].ty;
    let sampled_sorted = profile.sample_type(&module, sorted_ty, 32);
    assert!(
        sampled_sorted.len() >= 10,
        "expected rich sorted samples, got {}",
        sampled_sorted.len()
    );
    for sv in &sampled_sorted {
        let SirValue::Checked {
            pred_name, value, ..
        } = sv
        else {
            panic!("expected SirValue::Checked, got {sv:?}");
        };
        assert_eq!(pred_name, "is_sorted");
        let (ok, _) = evaluate_function(
            &module,
            is_sorted_fn.id,
            std::slice::from_ref(value.as_ref()),
            20_000,
        )
        .unwrap();
        assert_eq!(
            ok,
            SirValue::Bool(true),
            "sampled Checked<List<Int>, is_sorted> violated is_sorted: {value}"
        );
    }

    let nonneg_ty = &buggy_nonneg.params[0].ty;
    let sampled_nonneg = profile.sample_type(&module, nonneg_ty, 16);
    // From -2..=3, only 0, 1, 2, 3 satisfy `is_nonneg`!
    assert_eq!(sampled_nonneg.len(), 4);
    for nv in &sampled_nonneg {
        let SirValue::Checked { value, .. } = nv else {
            panic!("expected Checked");
        };
        let (ok, _) = evaluate_function(
            &module,
            is_nonneg_fn.id,
            std::slice::from_ref(value.as_ref()),
            20_000,
        )
        .unwrap();
        assert_eq!(ok, SirValue::Bool(true));
    }

    // 2. Falsify + shrink on `Checked<List<Int>, is_sorted>`:
    //    Start with a large sorted counterexample `Checked([10, 25, 40, 99])`.
    //    Bug requires `len >= 2 && sum >= 3` AND type invariant requires `is_sorted`!
    //    NOTE: without preserving `is_sorted`, shrinking `[2, 2]` -> `[2, 1]` (`sum == 3`) would
    //    violate `is_sorted` (`2 > 1`)! With `is_sorted` preserved, the shrunk list MUST be sorted
    //    (e.g. `[0, 3]` or `[1, 2]`, both sorted with `len == 2` and `sum == 3`!).
    let large_sorted_dom = InputDomainSpec::ExplicitPoints {
        param_names: vec!["s".to_string()],
        points: vec![vec![SirValue::Checked {
            pred_id: is_sorted_fn.id,
            pred_name: "is_sorted".to_string(),
            value: Box::new(SirValue::List(vec![
                SirValue::Int(BigInt::from(10)),
                SirValue::Int(BigInt::from(25)),
                SirValue::Int(BigInt::from(40)),
                SirValue::Int(BigInt::from(99)),
            ])),
        }]],
        display: "1 explicit point".to_string(),
    };
    let falsify_sorted = falsify_candidate(
        &module,
        buggy_sorted,
        Some(&large_sorted_dom),
        None,
        &[],
        SearchBudget::default(),
        ShrinkBudget::default(),
    );
    assert_eq!(falsify_sorted.finding, CheckFinding::Falsified);
    let shrunk_sorted_rep = falsify_sorted.shrink.as_ref().unwrap();
    assert!(shrunk_sorted_rep.shrink_steps > 0);
    let Some(SirValue::Checked {
        pred_name,
        value: shrunk_list,
        ..
    }) = shrunk_sorted_rep.shrunk_input.get("s")
    else {
        panic!("expected shrunk SirValue::Checked");
    };
    assert_eq!(pred_name, "is_sorted");
    let (still_sorted, _) = evaluate_function(
        &module,
        is_sorted_fn.id,
        std::slice::from_ref(shrunk_list.as_ref()),
        20_000,
    )
    .unwrap();
    assert_eq!(
        still_sorted,
        SirValue::Bool(true),
        "shrunk counterexample violated is_sorted: {shrunk_list}"
    );
    let SirValue::List(elems) = shrunk_list.as_ref() else {
        panic!("expected List");
    };
    assert_eq!(elems.len(), 2, "expected minimal length 2, got {elems:?}");
    let sum: BigInt = elems
        .iter()
        .map(|v| match v {
            SirValue::Int(n) => n.clone(),
            _ => unreachable!(),
        })
        .sum();
    assert_eq!(
        sum,
        BigInt::from(3),
        "expected minimal sum 3, got {elems:?}"
    );

    // 3. Shrink `Checked<Int, is_nonneg>` from `50` -> `4` with `ExhaustiveMinimalInOrder`!
    let nonneg_dom = InputDomainSpec::ExplicitPoints {
        param_names: vec!["n".to_string()],
        points: vec![vec![SirValue::Checked {
            pred_id: is_nonneg_fn.id,
            pred_name: "is_nonneg".to_string(),
            value: Box::new(SirValue::Int(BigInt::from(50))),
        }]],
        display: "1 explicit point".to_string(),
    };
    let falsify_nonneg = falsify_candidate(
        &module,
        buggy_nonneg,
        Some(&nonneg_dom),
        None,
        &[],
        SearchBudget::default(),
        ShrinkBudget::default(),
    );
    let sh_nonneg = falsify_nonneg.shrink.as_ref().unwrap();
    assert_eq!(
        sh_nonneg.minimality,
        MinimalityStatus::ExhaustiveMinimalInOrder
    );
    assert_eq!(
        sh_nonneg.shrunk_input.get("n"),
        Some(&SirValue::Checked {
            pred_id: is_nonneg_fn.id,
            pred_name: "is_nonneg".to_string(),
            value: Box::new(SirValue::Int(BigInt::from(4))),
        })
    );

    // 4. Shrink `Checked<Int, is_even>` from `6` -> `4` (skipping odd 1-hop `3` and `5`)!
    let even_dom = InputDomainSpec::ExplicitPoints {
        param_names: vec!["e".to_string()],
        points: vec![vec![SirValue::Checked {
            pred_id: is_even_fn.id,
            pred_name: "is_even".to_string(),
            value: Box::new(SirValue::Int(BigInt::from(6))),
        }]],
        display: "1 explicit point".to_string(),
    };
    let check_even = check_candidate(
        &module,
        buggy_even,
        Some(&even_dom),
        None,
        &[],
        SearchBudget::default(),
    );
    let sh_even = shrink_counterexample(
        &module,
        buggy_even,
        check_even.failure.as_ref().unwrap(),
        ShrinkBudget::default(),
    );
    assert_eq!(
        sh_even.minimality,
        MinimalityStatus::ExhaustiveMinimalInOrder
    );
    assert_eq!(
        sh_even.shrunk_input.get("e"),
        Some(&SirValue::Checked {
            pred_id: is_even_fn.id,
            pred_name: "is_even".to_string(),
            value: Box::new(SirValue::Int(BigInt::from(4))),
        })
    );

    // 5. Corpus round-trip (`save_corpus` + `load_corpus` + `check_candidate_with_corpus`)
    //    AND rejection of forged `TypedCorpusValue::Checked` violating `is_nonneg`!
    let tmp_path = std::env::temp_dir().join(format!(
        "vouch_checked_corpus_{}.vcases.json",
        std::process::id()
    ));
    let case = CorpusCase::from_shrink_report(
        &falsify_sorted.target,
        falsify_sorted.contract.clone(),
        falsify_sorted.contract_digest.clone(),
        shrunk_sorted_rep,
    );
    save_corpus(&tmp_path, std::slice::from_ref(&case)).unwrap();
    let loaded = load_corpus(&tmp_path, &module).unwrap();
    let _ = std::fs::remove_file(&tmp_path);
    assert_eq!(loaded, vec![case]);

    let replay = check_candidate_with_corpus(
        &module,
        buggy_sorted,
        None,
        None,
        &[],
        &loaded,
        SearchBudget::default(),
    );
    assert_eq!(replay.finding, CheckFinding::Falsified);
    assert_eq!(replay.corpus_replayed, 1);

    let forged_corpus = TypedCorpusValue::Checked {
        pred_name: "is_nonneg".to_string(),
        value: Box::new(TypedCorpusValue::Int("-9".to_string())),
    };
    let forged_err = forged_corpus
        .to_sir_value(&module)
        .expect_err("forged Checked corpus value violating predicate must be rejected");
    assert!(
        forged_err.contains("violates predicate 'is_nonneg'"),
        "unexpected error: {forged_err}"
    );

    // Also test `sample_input_domain` directly with `check_candidate`!
    let sampled_dom = profile.sample_input_domain(&module, &buggy_sorted.params, 64);
    let sampled_check = check_candidate(
        &module,
        buggy_sorted,
        Some(&sampled_dom),
        None,
        &[],
        SearchBudget::default(),
    );
    assert_eq!(sampled_check.finding, CheckFinding::Falsified);
    let _ = BTreeMap::<String, SirValue>::new();
}
