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
fn sir_version_is_s2_v0() {
    assert_eq!(SIR_VERSION, "sir-s2-v0");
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
