use vouch_sir::{DecisionExpect, SIR_VERSION, SirVerifyPolicy, compile_single};

fn compile_ok(name: &str, src: &str) -> vouch_sir::SirModule {
    let (sm, res) = compile_single(name, src);
    res.unwrap_or_else(|ds| {
        panic!(
            "{name} failed:\n{}",
            ds.iter()
                .map(|d| sm.format_diagnostic(d))
                .collect::<Vec<_>>()
                .join("\n")
        )
    })
}

#[test]
fn sir_version_is_s2_v1() {
    assert_eq!(SIR_VERSION, "sir-s3-v0");
}

#[test]
fn sir_verify_policy_populated_and_digest_invalidation() {
    let base = r#"
pub contract c(x: Int) -> Int

pub total fn w1(x: Int, y: Int) -> bool { y >= x }
pub total fn w2(x: Int, y: Int) -> bool { y >= x }
pub total fn fb1(x: Int) -> Int implements c { x }
pub total fn fb2(x: Int) -> Int implements c { x }
"#;

    let unverified = format!("{base}\npub total fn cand(x: Int) -> Int implements c {{ x + 1 }}\n");
    let verified_w1_fb1 = format!(
        "{base}\n@verify(witness = w1, fallback = fb1)\npub total fn cand(x: Int) -> Int implements c {{ x + 1 }}\n"
    );
    let verified_alpha_renamed = r#"
pub contract c(a: Int) -> Int

pub total fn w1(a: Int, b: Int) -> bool { b >= a }
pub total fn w2(a: Int, b: Int) -> bool { b >= a }
pub total fn fb1(a: Int) -> Int implements c { a }
pub total fn fb2(a: Int) -> Int implements c { a }

@verify(witness = w1, fallback = fb1)
pub total fn cand(a: Int) -> Int implements c { a + 1 }
"#;
    let verified_w2_fb1 = format!(
        "{base}\n@verify(witness = w2, fallback = fb1)\npub total fn cand(x: Int) -> Int implements c {{ x + 1 }}\n"
    );
    let verified_w1_fb2 = format!(
        "{base}\n@verify(witness = w1, fallback = fb2)\npub total fn cand(x: Int) -> Int implements c {{ x + 1 }}\n"
    );
    let verified_w1_body_changed = verified_w1_fb1.replace("y >= x", "y > x");
    let verified_fb1_body_changed = verified_w1_fb1.replace(
        "pub total fn fb1(x: Int) -> Int implements c { x }",
        "pub total fn fb1(x: Int) -> Int implements c { x + 0 }",
    );

    let m_unv = compile_ok("unv.vch", &unverified);
    let m_w1_fb1 = compile_ok("w1_fb1.vch", &verified_w1_fb1);
    let m_alpha = compile_ok("alpha.vch", verified_alpha_renamed);
    let m_w2_fb1 = compile_ok("w2_fb1.vch", &verified_w2_fb1);
    let m_w1_fb2 = compile_ok("w1_fb2.vch", &verified_w1_fb2);
    let m_w1_body = compile_ok("w1_body.vch", &verified_w1_body_changed);
    let m_fb1_body = compile_ok("fb1_body.vch", &verified_fb1_body_changed);

    let c = m_w1_fb1.find_contract("c").unwrap();
    let w1 = m_w1_fb1.find_function("w1").unwrap();
    let fb1 = m_w1_fb1.find_function("fb1").unwrap();
    let cand_w1_fb1 = m_w1_fb1.find_function("cand").unwrap();

    let policy: &SirVerifyPolicy = cand_w1_fb1
        .verify_policy
        .as_ref()
        .expect("SirFunction.verify_policy populated");
    assert_eq!(policy.witness_fn, w1.id);
    assert_eq!(policy.fallback_fn, fb1.id);
    assert_eq!(policy.contract_id, c.id);

    assert_eq!(m_unv.find_function("cand").unwrap().verify_policy, None);

    let d_base = &cand_w1_fb1.semantic_digest;
    // Alpha-renaming preserves digest
    assert_eq!(
        d_base,
        &m_alpha.find_function("cand").unwrap().semantic_digest,
        "alpha-renaming must preserve SirFunction.semantic_digest with @verify"
    );
    // Adding/removing @verify changes digest
    assert_ne!(
        d_base,
        &m_unv.find_function("cand").unwrap().semantic_digest,
        "adding @verify must change SirFunction.semantic_digest"
    );
    // Changing witness target (even to identically-bodied w2) changes digest
    assert_ne!(
        d_base,
        &m_w2_fb1.find_function("cand").unwrap().semantic_digest,
        "changing @verify witness target must change SirFunction.semantic_digest"
    );
    // Changing fallback target (even to identically-bodied fb2) changes digest
    assert_ne!(
        d_base,
        &m_w1_fb2.find_function("cand").unwrap().semantic_digest,
        "changing @verify fallback target must change SirFunction.semantic_digest"
    );
    // Changing witness body invalidates candidate digest
    assert_ne!(
        d_base,
        &m_w1_body.find_function("cand").unwrap().semantic_digest,
        "modifying witness body must change SirFunction.semantic_digest"
    );
    // Changing fallback body invalidates candidate digest
    assert_ne!(
        d_base,
        &m_fb1_body.find_function("cand").unwrap().semantic_digest,
        "modifying fallback body must change SirFunction.semantic_digest"
    );

    // Contract digest remains independent of candidate @verify policies
    assert_eq!(
        m_unv.contracts[0].semantic_digest,
        m_w1_fb1.contracts[0].semantic_digest
    );
}

#[test]
fn sir_decision_expect_where_and_contract_digest() {
    let make_src = |helper_body: &str, expect_clause: &str| {
        format!(
            r#"
pub total fn check_ok(x: Int) -> bool {{ {helper_body} }}

@nondet
pub contract choose(n: Int) -> Int

decision DEC_001 for choose {{
    input: 5,
    {expect_clause},
}}
"#
        )
    };

    let m_exact = compile_ok("exact.vch", &make_src("x >= 0", "expect: 5"));
    let m_where_a = compile_ok(
        "where_a.vch",
        &make_src("x >= 0", "expect_where: |y| check_ok(y) && y <= 10"),
    );
    let m_where_alpha = compile_ok(
        "where_alpha.vch",
        &make_src("x >= 0", "expect_where: |res| check_ok(res) && res <= 10"),
    );
    let m_where_pred_changed = compile_ok(
        "where_pred.vch",
        &make_src("x >= 0", "expect_where: |y| check_ok(y) && y <= 11"),
    );
    let m_where_helper_changed = compile_ok(
        "where_helper.vch",
        &make_src("x > 0", "expect_where: |y| check_ok(y) && y <= 10"),
    );

    // Helper methods `exact_expect` on DecisionCase and DecisionExpect
    let d_exact = &m_exact.decisions[0];
    assert!(d_exact.exact_expect().is_some());
    assert!(d_exact.expect.exact_expect().is_some());
    assert!(matches!(d_exact.expect, DecisionExpect::Exact(_)));

    let d_where = &m_where_a.decisions[0];
    assert!(d_where.exact_expect().is_none());
    assert!(d_where.expect.exact_expect().is_none());
    match &d_where.expect {
        DecisionExpect::Where { binder_name, .. } => assert_eq!(binder_name, "y"),
        other => panic!("expected DecisionExpect::Where, got {other:?}"),
    }

    // Alpha-renaming expect_where binder preserves contract semantic_digest
    assert_eq!(
        m_where_a.contracts[0].semantic_digest, m_where_alpha.contracts[0].semantic_digest,
        "alpha-renaming expect_where binder must preserve SirContract.semantic_digest"
    );

    // Exact vs Where produces different contract semantic_digest
    assert_ne!(
        m_exact.contracts[0].semantic_digest, m_where_a.contracts[0].semantic_digest,
        "switching between expect and expect_where must change SirContract.semantic_digest"
    );

    // Changing expect_where predicate changes contract semantic_digest
    assert_ne!(
        m_where_a.contracts[0].semantic_digest, m_where_pred_changed.contracts[0].semantic_digest,
        "changing expect_where predicate must change SirContract.semantic_digest"
    );

    // Changing helper function called in expect_where changes contract semantic_digest
    assert_ne!(
        m_where_a.contracts[0].semantic_digest, m_where_helper_changed.contracts[0].semantic_digest,
        "changing helper called in expect_where must change SirContract.semantic_digest"
    );
}

#[test]
fn sir_checked_type_predicates_affect_fn_and_contract_digests_and_laws() {
    let make_src = |helper_rhs: &str, pred_name: &str, param_name: &str| {
        format!(
            r#"
pub total fn bound_val() -> Int {{ {helper_rhs} }}
pub total fn is_ok_a({param_name}: Int) -> bool {{ {param_name} >= bound_val() }}
pub total fn is_ok_b({param_name}: Int) -> bool {{ {param_name} >= bound_val() }}

pub type OkInt = Checked<Int, {pred_name}>
pub struct Account {{ pub bal: OkInt }}

pub contract scale({param_name}: OkInt) -> OkInt
    ensures |r| r.value() >= {param_name}.value()

law scale_monotone({param_name}: OkInt) for scale {{
    scale({param_name}).value() >= {param_name}.value()
}}

pub contract acct_check({param_name}: Account) -> Int

pub total fn id_ok({param_name}: OkInt) -> OkInt {{
    {param_name}
}}

pub total fn box_unbox({param_name}: Account) -> Int {{
    {param_name}.bal.value()
}}

pub total fn runtime_wrap({param_name}: Int) -> Option<Int> {{
    match Checked::<Int, {pred_name}>::check({param_name}) {{
        Some(v) => Some(v.value()),
        None => None,
    }}
}}
"#
        )
    };

    let m_base = compile_ok("base.vch", &make_src("0", "is_ok_a", "x"));
    let m_alpha = compile_ok("alpha.vch", &make_src("0", "is_ok_a", "val"));
    let m_helper_changed = compile_ok("helper.vch", &make_src("1", "is_ok_a", "x"));
    let m_pred_switched = compile_ok("pred_b.vch", &make_src("0", "is_ok_b", "x"));

    // Law normalization works cleanly with Checked params and `.value()`
    let scale_c = m_base.find_contract("scale").unwrap();
    assert_eq!(scale_c.pointwise_laws.len(), 1);

    // 1. Alpha-renaming parameter names preserves both function and contract digests
    for fname in ["id_ok", "box_unbox", "runtime_wrap"] {
        assert_eq!(
            m_base.find_function(fname).unwrap().semantic_digest,
            m_alpha.find_function(fname).unwrap().semantic_digest,
            "alpha-renaming must preserve SirFunction.semantic_digest for {fname}"
        );
    }
    for cname in ["scale", "acct_check"] {
        assert_eq!(
            m_base.find_contract(cname).unwrap().semantic_digest,
            m_alpha.find_contract(cname).unwrap().semantic_digest,
            "alpha-renaming must preserve SirContract.semantic_digest for {cname}"
        );
    }

    // 2. Changing a helper called inside predicate `is_ok_a` invalidates ALL functions and
    //    contracts mentioning `Checked<Int, is_ok_a>` (directly, in expressions, or via Struct!)
    for fname in ["id_ok", "box_unbox", "runtime_wrap"] {
        assert_ne!(
            m_base.find_function(fname).unwrap().semantic_digest,
            m_helper_changed
                .find_function(fname)
                .unwrap()
                .semantic_digest,
            "changing predicate transitive body must invalidate SirFunction.semantic_digest for {fname}"
        );
    }
    for cname in ["scale", "acct_check"] {
        assert_ne!(
            m_base.find_contract(cname).unwrap().semantic_digest,
            m_helper_changed
                .find_contract(cname)
                .unwrap()
                .semantic_digest,
            "changing predicate transitive body must invalidate SirContract.semantic_digest for {cname}"
        );
    }

    // 3. Switching predicate from `is_ok_a` to identically-bodied `is_ok_b` also changes digests
    for fname in ["id_ok", "box_unbox", "runtime_wrap"] {
        assert_ne!(
            m_base.find_function(fname).unwrap().semantic_digest,
            m_pred_switched
                .find_function(fname)
                .unwrap()
                .semantic_digest,
            "switching Checked predicate target must invalidate SirFunction.semantic_digest for {fname}"
        );
    }
    for cname in ["scale", "acct_check"] {
        assert_ne!(
            m_base.find_contract(cname).unwrap().semantic_digest,
            m_pred_switched
                .find_contract(cname)
                .unwrap()
                .semantic_digest,
            "switching Checked predicate target must invalidate SirContract.semantic_digest for {cname}"
        );
    }
}
