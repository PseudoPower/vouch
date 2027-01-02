use std::path::PathBuf;

use vouch_alethe::{
    AletheError, MAX_SEXPR_DEPTH, emit_obligation_smt2, parse_alethe, prove_alethe_obligation,
    reconstruct_for_obligation, resolve_obligation, run_cvc5_alethe,
};
use vouch_kernel::{
    KernelError, PropertyKind, VCL_VERSION, admit_env, check_proof_against_obligations_with_source,
};
use vouch_lower::lower_function_env_with_obligations;
use vouch_sir::{SirModule, compile, compile_single};

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

struct LoweredFixture {
    module: SirModule,
    lowered: vouch_lower::LoweredEnv,
    obligations: Vec<vouch_kernel::ProofObligation>,
    admitted: vouch_kernel::AdmittedEnv,
}

fn compile_and_lower_single(src: &str, target_fn: &str) -> LoweredFixture {
    let (sm, res) = compile_single("test.vch", src);
    let module = res.unwrap_or_else(|diags| panic!("compile failed: {diags:?}"));
    let fid = module
        .find_function(target_fn)
        .unwrap_or_else(|| panic!("function '{target_fn}' not found"))
        .id;
    let out = lower_function_env_with_obligations(&module, &sm, fid).expect("lower failed");
    let admitted = admit_env(&out.lowered.env).expect("admit failed");
    LoweredFixture {
        module,
        lowered: out.lowered,
        obligations: out.obligations,
        admitted,
    }
}

fn load_abs_fixture() -> LoweredFixture {
    let src = std::fs::read_to_string(workspace_root().join("examples/abs/strict.vch")).unwrap();
    compile_and_lower_single(&src, "abs_ok")
}

fn load_plan_fixture() -> LoweredFixture {
    let root = workspace_root();
    let v1 = std::fs::read_to_string(root.join("examples/plan/v1.vch")).unwrap();
    let cand = std::fs::read_to_string(root.join("examples/plan/candidates.vch")).unwrap();
    let (sm, res) = compile(&[
        ("examples/plan/v1.vch".to_string(), v1),
        ("examples/plan/candidates.vch".to_string(), cand),
    ]);
    let module = res.unwrap_or_else(|diags| panic!("compile failed: {diags:?}"));
    let fid = module.find_function("plan_buggy_overdraft").unwrap().id;
    let out = lower_function_env_with_obligations(&module, &sm, fid).expect("lower failed");
    let admitted = admit_env(&out.lowered.env).expect("admit failed");
    LoweredFixture {
        module,
        lowered: out.lowered,
        obligations: out.obligations,
        admitted,
    }
}

const ABS_NONNEG_ALETHE: &str = r#"
; Alethe 2.0 proof of abs_ok(x) >= 0 using def_unfold + ite1/ite2 + la_generic + resolution
unsat
(
  (assume a0 (not (>= (abs_ok x) 0)))
  (step t1 (cl (= (abs_ok x) (ite (< x 0) (- x) x))) :rule def_unfold)
  (step t2 (cl (not (< x 0)) (= (ite (< x 0) (- x) x) (- x))) :rule ite1)
  (step t3 (cl (< x 0) (= (ite (< x 0) (- x) x) x)) :rule ite2)
  (step t4 (cl (not (= (abs_ok x) (ite (< x 0) (- x) x))) (not (= (ite (< x 0) (- x) x) (- x))) (= (abs_ok x) (- x))) :rule eq_transitive)
  (step t5 (cl (not (= (abs_ok x) (ite (< x 0) (- x) x))) (not (= (ite (< x 0) (- x) x) x)) (= (abs_ok x) x)) :rule eq_transitive)
  (step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic :args (1 1 1))
  (step t7 (cl (not (= (abs_ok x) x)) (< x 0) (>= (abs_ok x) 0)) :rule la_generic :args (1 1 1))
  (step t8 (cl (not (< x 0)) (= (abs_ok x) (- x))) :rule resolution :premises (t4 t1 t2) :args ((= (abs_ok x) (ite (< x 0) (- x) x)) false (= (ite (< x 0) (- x) x) (- x)) false))
  (step t9 (cl (< x 0) (= (abs_ok x) x)) :rule resolution :premises (t5 t1 t3))
  (step t10 (cl (not (< x 0))) :rule resolution :premises (t6 t8 a0))
  (step t11 (cl (< x 0)) :rule resolution :premises (t7 t9 a0))
  (step t12 (cl) :rule resolution :premises (t10 t11))
)
"#;

const PLAN_CHECKER_SOUNDNESS_ALETHE: &str = r#"
; Alethe 2.0 proof of plan_buggy_overdraft CheckerSoundness (plan_witness -> executes_to)
(assume a_req0 (and (nonnegative before) (nonnegative target)))
(assume a0 (plan_witness before target steps))
(assume a1 (not (executes_to before steps target)))
(step t1 (cl (= (plan_witness before target steps) (executes_to before steps target))) :rule def_unfold)
(step t2 (cl (not (= (plan_witness before target steps) (executes_to before steps target))) (not (plan_witness before target steps)) (executes_to before steps target)) :rule equiv_pos2)
(step t3 (cl) :rule resolution :premises (t2 t1 a0 a1))
"#;

// =============================================================================
// Positive End-to-End Tests
// =============================================================================

#[test]
fn abs_ok_nonneg_end_to_end_and_canonical_var_name() {
    let fx = load_abs_fixture();
    let ob = resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_0@abs_ok")).unwrap();

    let out = prove_alethe_obligation(
        ABS_NONNEG_ALETHE,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .expect("abs_ok Alethe proof must verify in vouch-kernel");

    assert_eq!(out.certs.len(), 1);
    let cert = &out.certs[0];
    assert_eq!(cert.vcl_version, VCL_VERSION);
    assert_eq!(cert.property_kind, PropertyKind::ContractEnsures);
    assert_eq!(cert.obligation_id.as_ref(), Some(&ob.id));
    assert_eq!(cert.proof_source.as_deref(), Some("alethe-reconstructed"));
    assert!(cert.rules_used.iter().any(|r| r == "DefUnfold"));
    assert!(cert.rules_used.iter().any(|r| r == "LinearArith"));
    assert!(cert.rules_used.iter().any(|r| r == "CaseSplit"));
    assert!(out.reconstructed.steps_reconstructed >= 12);

    // Also verify canonical `v$<id>` parameter naming works identically.
    let vouch_kernel::VclProp::Forall { var, .. } = &ob.goal else {
        panic!("expected outer Forall");
    };
    let canonical_var = format!("v${}", var.0);
    let canonical_proof = format!(
        r#"
        (assume a0 (not (>= (abs_ok {v}) 0)))
        (assume a_def (= (abs_ok {v}) (ite (< {v} 0) (- {v}) {v})))
        (step t_ite (cl (and (=> (< {v} 0) (= (ite (< {v} 0) (- {v}) {v}) (- {v}))) (=> (not (< {v} 0)) (= (ite (< {v} 0) (- {v}) {v}) {v})))) :rule ite_intro)
        (step t_i1 (cl (=> (< {v} 0) (= (ite (< {v} 0) (- {v}) {v}) (- {v})))) :rule and :premises (t_ite) :args (0))
        (step t_i2 (cl (=> (not (< {v} 0)) (= (ite (< {v} 0) (- {v}) {v}) {v}))) :rule and :premises (t_ite) :args (1))
        (step t_c1 (cl (not (< {v} 0)) (= (ite (< {v} 0) (- {v}) {v}) (- {v}))) :rule implies :premises (t_i1))
        (step t_c2 (cl (not (not (< {v} 0))) (= (ite (< {v} 0) (- {v}) {v}) {v})) :rule implies :premises (t_i2))
        (step t_tr1 (cl (not (= (abs_ok {v}) (ite (< {v} 0) (- {v}) {v}))) (not (= (ite (< {v} 0) (- {v}) {v}) (- {v}))) (= (abs_ok {v}) (- {v}))) :rule eq_transitive)
        (step t_tr2 (cl (not (= (abs_ok {v}) (ite (< {v} 0) (- {v}) {v}))) (not (= (ite (< {v} 0) (- {v}) {v}) {v})) (= (abs_ok {v}) {v})) :rule eq_transitive)
        (step t_r1 (cl (not (< {v} 0)) (= (abs_ok {v}) (- {v}))) :rule resolution :premises (t_tr1 a_def t_c1))
        (step t_r2 (cl (not (not (< {v} 0))) (= (abs_ok {v}) {v})) :rule resolution :premises (t_tr2 a_def t_c2))
        (step t_nn (cl (not (not (not (< {v} 0)))) (< {v} 0)) :rule not_not)
        (step t_r2b (cl (< {v} 0) (= (abs_ok {v}) {v})) :rule resolution :premises (t_r2 t_nn))
        (step t_la1 (cl (not (= (abs_ok {v}) (- {v}))) (not (< {v} 0)) (>= (abs_ok {v}) 0)) :rule la_generic :args (1 1 1))
        (step t_la2 (cl (not (= (abs_ok {v}) {v})) (< {v} 0) (>= (abs_ok {v}) 0)) :rule la_generic :args (1 1 1))
        (step t_b1 (cl (not (< {v} 0))) :rule resolution :premises (t_la1 t_r1 a0))
        (step t_b2 (cl (< {v} 0)) :rule resolution :premises (t_la2 t_r2b a0))
        (step t_end (cl) :rule resolution :premises (t_b1 t_b2))
        "#,
        v = canonical_var
    );
    let out2 = prove_alethe_obligation(
        &canonical_proof,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .expect("canonical v$id + assume-def-unfold + ite_intro proof must verify");
    assert_eq!(out2.certs.len(), 1);
    assert!(out2.certs[0].rules_used.iter().any(|r| r == "DefUnfold"));
}

#[test]
fn abs_ok_ensures_1_let_bridge_and_or_rules() {
    let fx = load_abs_fixture();
    let ob = resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_1@abs_ok")).unwrap();
    // Goal has `Let(y = abs_ok(x), If(y == x, true, y == -x))`.
    // Negated goal bridges cleanly to `(not (or (= (abs_ok x) x) (= (abs_ok x) (- x))))`.
    let proof = r#"
        (assume a0 (not (or (= (abs_ok x) x) (= (abs_ok x) (- x)))))
        (step t_no1 (cl (not (= (abs_ok x) x))) :rule not_or :premises (a0) :args (0))
        (step t_no2 (cl (not (= (abs_ok x) (- x)))) :rule not_or :premises (a0) :args (1))
        (step t1 (cl (= (abs_ok x) (ite (< x 0) (- x) x))) :rule def_unfold)
        (step t2 (cl (not (< x 0)) (= (abs_ok x) (- x))) :rule ite1 :premises (t1))
        (step t3 (cl (< x 0) (= (abs_ok x) x)) :rule ite2 :premises (t1))
        (step t4 (cl (not (< x 0))) :rule resolution :premises (t2 t_no2))
        (step t5 (cl (< x 0)) :rule resolution :premises (t3 t_no1))
        (step t6 (cl) :rule resolution :premises (t4 t5))
    "#;
    let out = prove_alethe_obligation(
        proof,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .expect("abs_ok ensures_1 must verify");
    assert_eq!(
        out.certs[0].proof_source.as_deref(),
        Some("alethe-reconstructed")
    );
}

#[test]
fn plan_buggy_overdraft_checker_soundness_end_to_end() {
    let fx = load_plan_fixture();
    let ob = resolve_obligation(
        &fx.obligations,
        Some("checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft"),
    )
    .unwrap();

    let out = prove_alethe_obligation(
        PLAN_CHECKER_SOUNDNESS_ALETHE,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .expect("plan CheckerSoundness Alethe proof must verify in vouch-kernel");

    assert_eq!(out.certs.len(), 1);
    let cert = &out.certs[0];
    assert_eq!(cert.vcl_version, VCL_VERSION);
    assert_eq!(cert.property_kind, PropertyKind::CheckerSoundness);
    assert_eq!(cert.obligation_id.as_ref(), Some(&ob.id));
    assert_eq!(cert.proof_source.as_deref(), Some("alethe-reconstructed"));
    assert!(cert.rules_used.iter().any(|r| r == "DefUnfold"));

    // Also verify using `equiv1` + `(assume a_def (= (plan_witness ...) (executes_to ...)))`.
    let alt_proof = r#"
        (assume a0 (plan_witness before target steps))
        (assume a1 (not (executes_to before steps target)))
        (assume a_def (= (plan_witness before target steps) (executes_to before steps target)))
        (step t1 (cl (not (plan_witness before target steps)) (executes_to before steps target)) :rule equiv1 :premises (a_def))
        (step t2 (cl) :rule resolution :premises (t1 a0 a1))
    "#;
    let out2 = prove_alethe_obligation(
        alt_proof,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .expect("plan CheckerSoundness alt proof must verify");
    assert_eq!(out2.certs[0].property_kind, PropertyKind::CheckerSoundness);
}

#[test]
fn qf_uf_refl_symm_trans_cong_and_eq_congruent_pred() {
    let src = r#"
        total fn f(x: Int) -> Int { x + 1 }
        total fn p(x: Int) -> bool { x >= 0 }

        contract uf_demo(a: Int, b: Int, c: Int) -> Int
            requires a == b
            requires c == b
            requires p(f(a))
            ensures |r| r == f(c) && p(r)

        total fn uf_impl(a: Int, b: Int, c: Int) -> Int implements uf_demo {
            f(a)
        }
    "#;
    let fx = compile_and_lower_single(src, "uf_impl");
    let ob = resolve_obligation(&fx.obligations, Some("ensures_0")).unwrap();

    let proof = r#"
        (assume h_ab (= a b))
        (assume h_cb (= c b))
        (assume h_pfa (p (f a)))
        (assume h_neg (not (and (= (uf_impl a b c) (f c)) (p (uf_impl a b c)))))
        (step t_refl (cl (= a a)) :rule refl)
        (step t_eqr (cl (= c c)) :rule eq_reflexive)
        (step t_bc (cl (= b c)) :rule symm :premises (h_cb))
        (step t_ac (cl (= a c)) :rule trans :premises (h_ab t_bc))
        (step t_fa_fc (cl (= (f a) (f c))) :rule cong :premises (t_ac))
        (step t_def (cl (= (uf_impl a b c) (f a))) :rule def_unfold)
        (step t_res_fc (cl (= (uf_impl a b c) (f c))) :rule trans :premises (t_def t_fa_fc))
        (step t_fa_res (cl (= (f a) (uf_impl a b c))) :rule symm :premises (t_def))
        (step t_p_cong (cl (not (= (f a) (uf_impl a b c))) (not (p (f a))) (p (uf_impl a b c))) :rule eq_congruent_pred)
        (step t_p_res (cl (p (uf_impl a b c))) :rule resolution :premises (t_p_cong t_fa_res h_pfa))
        (step t_eqc (cl (not (= a c)) (= (f a) (f c))) :rule eq_congruent)
        (step t_eqs (cl (= (= a a) true)) :rule eq_simplify)
        (step t_na (cl (not (= (uf_impl a b c) (f c))) (not (p (uf_impl a b c)))) :rule not_and :premises (h_neg))
        (step t_end (cl) :rule resolution :premises (t_na t_res_fc t_p_res))
    "#;

    let out = prove_alethe_obligation(
        proof,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .expect("QF_UF proof must verify");
    assert_eq!(out.certs.len(), 1);
    assert!(out.certs[0].rules_used.iter().any(|r| r == "Cong"));
    assert!(out.certs[0].rules_used.iter().any(|r| r == "Trans"));
    assert!(out.certs[0].rules_used.iter().any(|r| r == "Sym"));
}

#[test]
fn qf_lia_rational_farkas_lcm_disequality_totality_and_simplify() {
    let src = r#"
        contract lia_demo(x: Int, y: Int) -> Int
            requires 3 * x <= 0
            requires 2 * y <= 0
            requires x + y >= 0
            ensures |r| r == 0

        total fn lia_impl(x: Int, y: Int) -> Int implements lia_demo {
            x + y
        }
    "#;
    let fx = compile_and_lower_single(src, "lia_impl");
    let ob = resolve_obligation(&fx.obligations, Some("ensures_0")).unwrap();

    // Uses rational Farkas coefficients `(/ 1 3)` and `(/ 1 2)` (LCM = 6) to prove `x + y <= 0`,
    // then `la_disequality` (`IntAntisym`!) with `x + y >= 0` to prove `x + y == 0`!
    // Also exercises `la_totality`, `la_tautology`, `lia_generic`, `sum_simplify`, `prod_simplify`, `comp_simplify`.
    let proof = r#"
        (assume h1 (<= (* 3 x) 0))
        (assume h2 (<= (* 2 y) 0))
        (assume h3 (>= (+ x y) 0))
        (assume h_neg (not (= (lia_impl x y) 0)))
        (step t_def (cl (= (lia_impl x y) (+ x y))) :rule def_unfold)
        (step t_farkas (cl (not (<= (* 3 x) 0)) (not (<= (* 2 y) 0)) (<= (+ x y) 0)) :rule la_generic :args ((/ 1 3) (/ 1 2) 1))
        (step t_le0 (cl (<= (+ x y) 0)) :rule resolution :premises (t_farkas h1 h2))
        (step t_ge0 (cl (<= 0 (+ x y))) :rule la_generic :args (1))
        (step t_ge_from_h3 (cl (not (>= (+ x y) 0)) (<= 0 (+ x y))) :rule la_generic :args (1/2 0.5))
        (step t_0_le_xy (cl (<= 0 (+ x y))) :rule resolution :premises (t_ge_from_h3 h3))
        (step t_antisym (cl (= (+ x y) 0) (not (<= (+ x y) 0)) (not (<= 0 (+ x y)))) :rule la_disequality)
        (step t_xy_eq_0 (cl (= (+ x y) 0)) :rule resolution :premises (t_antisym t_le0 t_0_le_xy))
        (step t_tot (cl (<= x y) (<= y x)) :rule la_totality)
        (step t_taut (cl (<= 0 1)) :rule la_tautology)
        (step t_sum (cl (= (+ (+ x 0) y) (+ y x))) :rule sum_simplify)
        (step t_prod (cl (= (* 2 (* 3 x)) (* 6 x))) :rule prod_simplify)
        (step t_comp (cl (= (< x y) (<= (+ x 1) y))) :rule comp_simplify)
        (step t_lia (cl (not (<= x 0)) (<= x 1)) :rule lia_generic)
        (step t_res_0 (cl (= (lia_impl x y) 0)) :rule trans :premises (t_def t_xy_eq_0))
        (step t_end (cl) :rule resolution :premises (t_res_0 h_neg))
    "#;
    // Wait: remove bogus unused `t_ge0` line (which claimed `0 <= x + y` unconditionally!).
    let proof_clean = proof.replace(
        "(step t_ge0 (cl (<= 0 (+ x y))) :rule la_generic :args (1))\n",
        "",
    );

    let out = prove_alethe_obligation(
        &proof_clean,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .expect("QF_LIA rational Farkas + la_disequality + totality + simplify proof must verify");

    assert_eq!(out.certs.len(), 1);
    assert!(out.certs[0].rules_used.iter().any(|r| r == "IntAntisym"));
    assert!(out.certs[0].rules_used.iter().any(|r| r == "LinearArith"));
    assert!(out.certs[0].rules_used.iter().any(|r| r == "CaseSplit"));
}

#[test]
fn core_propositional_rules_anchor_named_sharing_define_fun_and_beta() {
    let src = r#"
        contract prop_demo(a: bool, b: bool, x: Int) -> bool
            requires a
            requires b
            ensures |r| r == b

        total fn prop_impl(a: bool, b: bool, x: Int) -> bool implements prop_demo {
            if a { b } else { false }
        }
    "#;
    let fx = compile_and_lower_single(src, "prop_impl");
    let ob = resolve_obligation(&fx.obligations, Some("ensures_0")).unwrap();

    // Exercises: define-fun, (! ... :named @pN), anchor + subproof, beta,
    // true, false, and_pos, and_neg, or_pos, or_neg, or, implies_pos, implies_neg1/2,
    // not_implies1/2, equiv_pos1, equiv_neg1/2, equiv2, not_equiv1/2,
    // ite1/ite2/not_ite1/not_ite2 (Bool ite), reordering, contraction, weakening, th_resolution.
    let proof = r#"
        (define-fun id_bool ((u Bool)) Bool u)
        (assume h_a (! a :named @p1))
        (assume h_b (! (id_bool b) :named @p2))
        (assume h_neg (not (= (prop_impl @p1 @p2 x) @p2)))

        ; Core axioms & derived rules
        (step t_true (cl true) :rule true)
        (step t_false (cl (not false)) :rule false)
        (step t_beta (cl (= (let ((z (+ x 1))) (+ z 2)) (+ (+ x 1) 2))) :rule beta)
        (step t_and_pos (cl (not (and @p1 @p2)) @p2) :rule and_pos :args (1))
        (step t_and_neg (cl (and @p1 @p2) (not @p1) (not @p2)) :rule and_neg)
        (step t_or_pos (cl (not (or @p1 @p2)) @p1 @p2) :rule or_pos)
        (step t_or_neg (cl (or @p1 @p2) (not @p1)) :rule or_neg :args (0))
        (step t_or_derived (cl (or @p1 @p2)) :rule resolution :premises (t_or_neg h_a))
        (step t_or_elim (cl @p1 @p2) :rule or :premises (t_or_derived))
        (step t_imp_pos (cl (not (=> @p1 @p2)) (not @p1) @p2) :rule implies_pos)
        (step t_imp_neg1 (cl (=> @p1 @p2) @p1) :rule implies_neg1)
        (step t_imp_neg2 (cl (=> @p1 @p2) (not @p2)) :rule implies_neg2)
        (step t_eq_pos1 (cl (not (= @p1 @p2)) @p1 (not @p2)) :rule equiv_pos1)
        (step t_eq_neg1 (cl (= @p1 @p2) (not @p1) (not @p2)) :rule equiv_neg1)
        (step t_eq_neg2 (cl (= @p1 @p2) @p1 @p2) :rule equiv_neg2)
        (step t_reord (cl @p2 @p1) :rule reordering :premises (t_or_elim))
        (step t_weak (cl @p2 @p1 @p2) :rule weakening :premises (t_reord))
        (step t_contr (cl @p2 @p1) :rule contraction :premises (t_weak))

        ; Anchor subproof deriving `(not (not b))` and discharging local assumption `(not b)`
        (anchor :step t_sub)
          (assume t_sub.a0 (not @p2))
          (step t_sub.t1 (cl) :rule resolution :premises (h_b t_sub.a0))
        (step t_sub (cl (not (not @p2))) :rule subproof)

        ; Prove `(prop_impl a b x) == b` via def_unfold + Bool ite + equiv_neg1/2
        (step t_def (cl (= (prop_impl @p1 @p2 x) (ite @p1 @p2 false))) :rule def_unfold)
        (step t_ite_br (cl (not @p1) (= (ite @p1 @p2 false) @p2)) :rule ite1)
        (step t_ite_eq (cl (= (ite @p1 @p2 false) @p2)) :rule th_resolution :premises (t_ite_br h_a))
        (step t_eq (cl (= (prop_impl @p1 @p2 x) @p2)) :rule trans :premises (t_def t_ite_eq))
        (step t_end (cl) :rule resolution :premises (t_eq h_neg))
    "#;

    let out = prove_alethe_obligation(
        proof,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .expect("Core + anchor + named + define-fun + beta proof must verify");
    assert_eq!(out.certs.len(), 1);
    assert!(
        out.reconstructed
            .alethe_rules_used
            .iter()
            .any(|r| r == "anchor")
    );
    assert!(
        out.reconstructed
            .alethe_rules_used
            .iter()
            .any(|r| r == "subproof")
    );
    assert!(
        out.reconstructed
            .alethe_rules_used
            .iter()
            .any(|r| r == "beta")
    );
}

#[test]
fn core_bool_ite_and_not_implies_not_equiv_rules() {
    let src = r#"
        contract bool_ite_demo(c: bool, p: bool) -> bool
            requires c
            requires p
            ensures |r| r

        total fn bool_ite_impl(c: bool, p: bool) -> bool implements bool_ite_demo {
            if c { p } else { false }
        }
    "#;
    let fx = compile_and_lower_single(src, "bool_ite_impl");
    let ob = resolve_obligation(&fx.obligations, Some("ensures_0")).unwrap();

    // Exercises: `ite1` (Bool 1-prem), `ite2` (Bool 1-prem), `not_ite1` (Bool 1-prem),
    // `not_ite2` (Bool 1-prem), `not_implies1`, `not_implies2`, `not_equiv1`, `not_equiv2`, `equiv2`.
    let proof = r#"
        (assume h_c c)
        (assume h_p p)
        (assume h_neg (not (bool_ite_impl c p)))
        (step t_def (cl (= (bool_ite_impl c p) (ite c p false))) :rule def_unfold)
        (step t_eq2 (cl (bool_ite_impl c p) (not (ite c p false))) :rule equiv2 :premises (t_def))
        (step t_not_ite (cl (not (ite c p false))) :rule resolution :premises (t_eq2 h_neg))
        (step t_ni1 (cl c (not false)) :rule not_ite1 :premises (t_not_ite))
        (step t_ni2 (cl (not c) (not p)) :rule not_ite2 :premises (t_not_ite))

        ; Also exercise not_implies1/2 & not_equiv1/2 inside discharged subproofs
        (anchor :step t_sub_imp)
          (assume t_sub_imp.a0 (not (=> c p)))
          (step t_sub_imp.t1 (cl c) :rule not_implies1 :premises (t_sub_imp.a0))
          (step t_sub_imp.t2 (cl (not p)) :rule not_implies2 :premises (t_sub_imp.a0))
          (step t_sub_imp.t3 (cl) :rule resolution :premises (t_sub_imp.t2 h_p))
        (step t_sub_imp (cl (not (not (=> c p)))) :rule subproof)

        (anchor :step t_sub_eq)
          (assume t_sub_eq.a0 (not (= c p)))
          (step t_sub_eq.t1 (cl c p) :rule not_equiv1 :premises (t_sub_eq.a0))
          (step t_sub_eq.t2 (cl (not c) (not p)) :rule not_equiv2 :premises (t_sub_eq.a0))
          (step t_sub_eq.t3 (cl) :rule resolution :premises (t_sub_eq.t2 h_c h_p))
        (step t_sub_eq (cl (not (not (= c p)))) :rule subproof)

        (anchor :step t_sub_ite)
          (assume t_sub_ite.a0 (ite c p false))
          (step t_sub_ite.t1 (cl c false) :rule ite1 :premises (t_sub_ite.a0))
          (step t_sub_ite.t2 (cl (not c) p) :rule ite2 :premises (t_sub_ite.a0))
        (step t_sub_ite (cl (not (ite c p false)) (not c) p) :rule subproof)

        (step t_end (cl) :rule resolution :premises (t_ni2 h_c h_p))
    "#;

    let out = prove_alethe_obligation(
        proof,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .expect("Bool ite + not_implies + not_equiv proof must verify");
    assert_eq!(out.certs.len(), 1);
}

#[test]
fn resolve_obligation_selection_rules() {
    let fx = load_abs_fixture();
    // abs_ok has 2 obligations (`ensures_0` and `ensures_1`) -> None is ambiguous.
    let err = resolve_obligation(&fx.obligations, None).unwrap_err();
    assert!(matches!(err, AletheError::AmbiguousObligation { .. }));

    // Exact display_id, theorem_key, and unique law_name all resolve.
    let by_disp =
        resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_0@abs_ok")).unwrap();
    let by_key = resolve_obligation(&fx.obligations, Some("abs_ok::ensures::ensures_0")).unwrap();
    let by_law = resolve_obligation(&fx.obligations, Some("ensures_0")).unwrap();
    assert_eq!(by_disp.id, by_key.id);
    assert_eq!(by_disp.id, by_law.id);

    // Missing selector -> ObligationNotFound.
    let missing = resolve_obligation(&fx.obligations, Some("does_not_exist")).unwrap_err();
    assert!(matches!(missing, AletheError::ObligationNotFound { .. }));

    // Single-obligation list with None succeeds; empty list with None fails.
    assert!(resolve_obligation(&fx.obligations[..1], None).is_ok());
    assert!(matches!(
        resolve_obligation(&[], None).unwrap_err(),
        AletheError::ObligationNotFound { .. }
    ));
}

// =============================================================================
// Negative / Anti-Forgery Test Suite (All 8 Required Categories)
// =============================================================================

#[test]
fn neg_1_unsupported_rules_fail_closed_with_is_unknown() {
    let fx = load_abs_fixture();
    let ob = resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_0@abs_ok")).unwrap();

    for rule in ["trust", "hole", "all_simplify", "bv_blast", "unknown_magic"] {
        let proof = format!(
            r#"
            (assume a0 (not (>= (abs_ok x) 0)))
            (step t1 (cl (>= (abs_ok x) 0)) :rule {rule})
            (step t2 (cl) :rule resolution :premises (t1 a0))
            "#
        );
        let err = prove_alethe_obligation(
            &proof,
            &fx.module,
            &fx.lowered,
            &fx.admitted,
            &fx.obligations,
            ob,
            10_000,
        )
        .unwrap_err();
        assert!(
            matches!(err, AletheError::UnsupportedRule { rule: ref r, .. } if r == rule),
            "expected UnsupportedRule for '{rule}', got {err:?}"
        );
        assert!(
            err.is_unknown(),
            "UnsupportedRule must have is_unknown() == true"
        );
    }

    // Even a DEAD/UNUSED `trust` step in an otherwise valid proof must fail closed!
    let dead_trust = ABS_NONNEG_ALETHE.replace(
        "(step t12 (cl) :rule resolution :premises (t10 t11))",
        "(step t_dead (cl (= 0 0)) :rule trust)\n  (step t12 (cl) :rule resolution :premises (t10 t11))",
    );
    let err = prove_alethe_obligation(
        &dead_trust,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(err, AletheError::UnsupportedRule { .. }));
    assert!(err.is_unknown());
}

#[test]
fn neg_2_altered_step_conclusion_rejected() {
    let fx = load_abs_fixture();
    let ob = resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_0@abs_ok")).unwrap();

    // Alter resolution conclusion t10 from `(not (< x 0))` to `(< x 0)`.
    let altered_res = ABS_NONNEG_ALETHE.replace(
        "(step t10 (cl (not (< x 0))) :rule resolution :premises (t6 t8 a0))",
        "(step t10 (cl (< x 0)) :rule resolution :premises (t6 t8 a0))",
    );
    let err = prove_alethe_obligation(
        &altered_res,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(err, AletheError::ResolutionMismatch { .. }));
    assert!(!err.is_unknown());

    // Alter `def_unfold` conclusion to a false body.
    let altered_unfold = ABS_NONNEG_ALETHE.replace(
        "(step t1 (cl (= (abs_ok x) (ite (< x 0) (- x) x))) :rule def_unfold)",
        "(step t1 (cl (= (abs_ok x) 7)) :rule def_unfold)",
    );
    let err2 = prove_alethe_obligation(
        &altered_unfold,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(err2, AletheError::InvalidStep { .. }));
    assert!(!err2.is_unknown());
}

#[test]
fn neg_3_dropped_premise_rejected() {
    let fx = load_abs_fixture();
    let ob = resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_0@abs_ok")).unwrap();

    // Drop `a0` from t10's premises.
    let dropped = ABS_NONNEG_ALETHE.replace(
        "(step t10 (cl (not (< x 0))) :rule resolution :premises (t6 t8 a0))",
        "(step t10 (cl (not (< x 0))) :rule resolution :premises (t6 t8))",
    );
    let err = prove_alethe_obligation(
        &dropped,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(err, AletheError::ResolutionMismatch { .. }));
    assert!(!err.is_unknown());

    // Drop premise from `t9`.
    let dropped2 = ABS_NONNEG_ALETHE.replace(
        "(step t9 (cl (< x 0) (= (abs_ok x) x)) :rule resolution :premises (t5 t1 t3))",
        "(step t9 (cl (< x 0) (= (abs_ok x) x)) :rule resolution :premises (t5 t1))",
    );
    let err2 = prove_alethe_obligation(
        &dropped2,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(err2, AletheError::ResolutionMismatch { .. }));
}

#[test]
fn neg_4_tampered_farkas_coefficients_rejected() {
    let fx = load_abs_fixture();
    let ob = resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_0@abs_ok")).unwrap();

    // (a) Tampered positive multiplier `(1 2 1)` instead of `(1 1 1)`:
    // reconstructor MUST pass exact weights to kernel, and kernel `LinearArith` MUST reject!
    let tampered_mult = ABS_NONNEG_ALETHE.replace(
        "(step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic :args (1 1 1))",
        "(step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic :args (1 2 1))",
    );
    let err_mult = prove_alethe_obligation(
        &tampered_mult,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(
        matches!(
            err_mult,
            AletheError::Kernel(KernelError::ProofRejected { .. })
        ),
        "expected kernel LinearArith rejection on tampered multiplier, got {err_mult:?}"
    );
    assert!(!err_mult.is_unknown());

    // (b) Flipped sign on equality weight `((- 1) 1 1)`:
    // equality weights may be signed, so kernel `LinearArith` receives `(-1, 1, 1)` and rejects!
    let flipped_eq_sign = ABS_NONNEG_ALETHE.replace(
        "(step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic :args (1 1 1))",
        "(step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic :args ((- 1) 1 1))",
    );
    let err_eq_sign = prove_alethe_obligation(
        &flipped_eq_sign,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(
        matches!(
            err_eq_sign,
            AletheError::Kernel(KernelError::ProofRejected { .. })
        ),
        "expected kernel LinearArith rejection on flipped equality sign, got {err_eq_sign:?}"
    );

    // (c) Flipped sign on inequality weight `(1 (- 1) 1)`: rejected as InvalidFarkasCertificate!
    let flipped_ineq_sign = ABS_NONNEG_ALETHE.replace(
        "(step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic :args (1 1 1))",
        "(step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic :args (1 (- 1) 1))",
    );
    let err_ineq = prove_alethe_obligation(
        &flipped_ineq_sign,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(
        err_ineq,
        AletheError::InvalidFarkasCertificate { .. }
    ));

    // (d) Missing `:args` in `la_generic`: NEVER guessed/solved!
    let missing_args = ABS_NONNEG_ALETHE.replace(
        "(step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic :args (1 1 1))",
        "(step t6 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic)",
    );
    let err_missing = prove_alethe_obligation(
        &missing_args,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(
        err_missing,
        AletheError::InvalidFarkasCertificate { .. }
    ));

    // (e) Zero denominator `(/ 1 0)` rejected cleanly.
    let div_zero = ABS_NONNEG_ALETHE.replace(":args (1 1 1)", ":args ((/ 1 0) 1 1)");
    let err_zero = prove_alethe_obligation(
        &div_zero,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(
        err_zero,
        AletheError::InvalidFarkasCertificate { .. }
    ));
}

#[test]
fn neg_5_untrusted_assume_smuggling_rejected() {
    let fx = load_abs_fixture();
    let ob = resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_0@abs_ok")).unwrap();

    // (a) Smuggling `(= 0 1)` via `(assume ...)`
    let fake_eq = r#"
        (assume a_fake (= 0 1))
        (step t1 (cl (not (= 0 1))) :rule la_tautology)
        (step t2 (cl) :rule resolution :premises (t1 a_fake))
    "#;
    let err1 = prove_alethe_obligation(
        fake_eq,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(err1, AletheError::UntrustedAssume { .. }));
    assert!(!err1.is_unknown());

    // (b) Smuggling bogus definition body `(= (abs_ok x) 7)`
    let fake_def = r#"
        (assume a0 (not (>= (abs_ok x) 0)))
        (assume a_bad (= (abs_ok x) 7))
        (step t1 (cl (not (= (abs_ok x) 7)) (>= (abs_ok x) 0)) :rule la_generic :args (1 1))
        (step t2 (cl) :rule resolution :premises (t1 a_bad a0))
    "#;
    let err2 = prove_alethe_obligation(
        fake_def,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(err2, AletheError::UntrustedAssume { .. }));

    // (c) Smuggling an undischarged local assumption out of an anchor
    let undischarged_anchor = r#"
        (assume a0 (not (>= (abs_ok x) 0)))
        (anchor :step t_leak)
          (assume t_leak.a0 (>= (abs_ok x) 0))
          (step t_leak.t1 (cl) :rule resolution :premises (t_leak.a0 a0))
        (step t_leak (cl) :rule subproof)
    "#;
    let err3 = prove_alethe_obligation(
        undischarged_anchor,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(err3, AletheError::InvalidStep { .. }));

    // (d) Unfolding a precondition-guarded `VclDef` via `(assume ...)` MUST fail!
    let guarded_src = r#"
        total fn guarded_fn(x: Int) -> Int
            requires x > 0
        {
            x
        }

        contract guarded_c(x: Int) -> Int
            ensures |y| y > 0

        total fn guarded_impl(x: Int) -> Int implements guarded_c {
            if x > 0 { guarded_fn(x) } else { 1 }
        }
    "#;
    let gfx = compile_and_lower_single(guarded_src, "guarded_impl");
    let gob = resolve_obligation(&gfx.obligations, Some("ensures_0")).unwrap();
    let guarded_smuggle = r#"
        (assume a_bad (= (guarded_fn x) x))
        (step t1 (cl) :rule resolution :premises (a_bad))
    "#;
    let err4 = prove_alethe_obligation(
        guarded_smuggle,
        &gfx.module,
        &gfx.lowered,
        &gfx.admitted,
        &gfx.obligations,
        gob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(err4, AletheError::UntrustedAssume { .. }));
}

#[test]
fn neg_6_wrong_obligation_replay_and_binding_divergence_rejected() {
    let fx = load_abs_fixture();
    let ob0 = resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_0@abs_ok")).unwrap();
    let ob1 = resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_1@abs_ok")).unwrap();

    // Replaying `abs_nonneg.alethe` (proving `ensures_0`) against `ensures_1` fails!
    let err = prove_alethe_obligation(
        ABS_NONNEG_ALETHE,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob1,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(err, AletheError::UntrustedAssume { .. }));

    // Replaying `plan` CheckerSoundness proof against `ContractEnsures` fails
    // (`ContractEnsures` has only `(before, target)`, not `steps`, so symbol lookup rejects it)!
    let pfx = load_plan_fixture();
    let plan_ensures = resolve_obligation(
        &pfx.obligations,
        Some("ensures:plan@v1/ensures_0@plan_buggy_overdraft"),
    )
    .unwrap();
    let err_plan = prove_alethe_obligation(
        PLAN_CHECKER_SOUNDNESS_ALETHE,
        &pfx.module,
        &pfx.lowered,
        &pfx.admitted,
        &pfx.obligations,
        plan_ensures,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(
        err_plan,
        AletheError::UnknownSymbol { .. } | AletheError::UntrustedAssume { .. }
    ));
    assert!(!err_plan.is_unknown());

    // Tampered target digest in reconstructed ProofModule triggers GoalBindingMismatch!
    let mut rec = reconstruct_for_obligation(
        ABS_NONNEG_ALETHE,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        ob0,
    )
    .unwrap();
    rec.proof_module.theorems[0].expected_target_digest = Some("0000deadbeef".to_string());
    let bind_err: AletheError = check_proof_against_obligations_with_source(
        &fx.admitted,
        &fx.obligations,
        &rec.proof_module,
        10_000,
        "alethe-reconstructed",
    )
    .unwrap_err()
    .into();
    assert!(bind_err.is_binding_divergence());
}

#[test]
fn neg_7_malformed_syntax_cycles_dangling_named_and_deep_nesting_rejected() {
    let fx = load_abs_fixture();
    let ob = resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_0@abs_ok")).unwrap();

    // 1. Empty / malformed S-exprs / unbalanced parens / trailing tokens
    for bad in [
        "",
        "   ; just a comment",
        "(assume a0 true",
        "(assume a0 true))",
        "(step t1 (cl) :rule true) extra_token",
        "(assume a0 |unterminated)",
        "(assume a0 \"unterminated)",
        "(step t1 (not_cl) :rule true)",
        "(step t1 (cl) :premises ())", // missing :rule
    ] {
        assert!(
            parse_alethe(bad).is_err(),
            "malformed input must be rejected: {bad:?}"
        );
    }

    // 2. Duplicate step ID
    let dup_id = "(assume a0 true)\n(step a0 (cl true) :rule true)";
    assert!(matches!(
        parse_alethe(dup_id).unwrap_err(),
        AletheError::ParseError { .. }
    ));

    // 3. Self-cyclic premise reference
    let self_cycle = "(step t1 (cl) :rule resolution :premises (t1))";
    assert!(matches!(
        parse_alethe(self_cycle).unwrap_err(),
        AletheError::InvalidStep { .. }
    ));

    // 4. Forward / mutual-cyclic premise reference
    let forward_ref = "(step t1 (cl) :rule resolution :premises (t2))\n(step t2 (cl) :rule resolution :premises (t1))";
    assert!(matches!(
        parse_alethe(forward_ref).unwrap_err(),
        AletheError::InvalidStep { .. }
    ));

    // 5. Escaped anchor step referenced after anchor closes
    let anchor_escape = r#"
        (anchor :step t1)
          (assume t1.a0 true)
        (step t1 (cl (not true) true) :rule subproof)
        (step t2 (cl true) :rule reordering :premises (t1.a0))
    "#;
    assert!(matches!(
        parse_alethe(anchor_escape).unwrap_err(),
        AletheError::InvalidStep { .. }
    ));

    // 6. Unclosed anchor
    let unclosed_anchor = "(anchor :step t1)\n(assume t1.a0 true)";
    assert!(matches!(
        parse_alethe(unclosed_anchor).unwrap_err(),
        AletheError::ParseError { .. }
    ));

    // 7. Excessive nesting depth (> MAX_SEXPR_DEPTH) returns ParseError without stack overflow!
    let depth = MAX_SEXPR_DEPTH + 50;
    let deep = format!("{}a{}", "(".repeat(depth), ")".repeat(depth));
    assert!(matches!(
        parse_alethe(&deep).unwrap_err(),
        AletheError::ParseError { .. }
    ));

    // 8. Dangling `@p999` shared symbol reference -> UnknownSymbol
    let dangling = r#"
        (assume a0 (not (>= (abs_ok x) 0)))
        (step t1 (cl @p999) :rule true)
        (step t2 (cl) :rule resolution :premises (t1 a0))
    "#;
    let err_dang = prove_alethe_obligation(
        dangling,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(
        err_dang,
        AletheError::UnknownSymbol { ref symbol, .. } if symbol == "@p999"
    ));

    // 9. Type mismatch (`+` applied to `Bool`) -> TypeMismatch
    let bad_ty = r#"
        (assume a0 (not (>= (+ true 1) 0)))
        (step t1 (cl) :rule resolution :premises (a0))
    "#;
    let err_ty = prove_alethe_obligation(
        bad_ty,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(err_ty, AletheError::TypeMismatch { .. }));

    // 10. Non-empty final clause (incomplete proof) -> InvalidStep
    let non_empty_final = r#"
        (assume a0 (not (>= (abs_ok x) 0)))
        (step t1 (cl true) :rule true)
    "#;
    let err_final = prove_alethe_obligation(
        non_empty_final,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(err_final, AletheError::InvalidStep { .. }));
}

#[test]
fn neg_8_smt2_export_balanced_and_missing_cvc5_is_unknown() {
    let abs_fx = load_abs_fixture();
    let abs_ob =
        resolve_obligation(&abs_fx.obligations, Some("ensures:abs/ensures_0@abs_ok")).unwrap();
    let abs_smt2 = emit_obligation_smt2(&abs_fx.module, &abs_fx.admitted, abs_ob)
        .expect("abs_ok SMT-LIB2 export must succeed");
    assert_balanced_parens(&abs_smt2);
    assert!(abs_smt2.contains("(set-logic QF_UFLIA)"));
    assert!(abs_smt2.contains("(define-fun abs_ok"));
    assert!(abs_smt2.contains("(declare-const x Int)"));
    assert!(abs_smt2.contains("(check-sat)"));
    assert!(abs_smt2.contains("(get-proof)"));

    let plan_fx = load_plan_fixture();
    let plan_ob = resolve_obligation(
        &plan_fx.obligations,
        Some("checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft"),
    )
    .unwrap();
    let plan_smt2 = emit_obligation_smt2(&plan_fx.module, &plan_fx.admitted, plan_ob)
        .expect("plan CheckerSoundness SMT-LIB2 export must succeed");
    assert_balanced_parens(&plan_smt2);
    assert!(plan_smt2.contains("(define-fun plan_witness"));
    assert!(plan_smt2.contains("(declare-fun executes_to"));
    assert!(plan_smt2.contains("(check-sat)"));
    assert!(plan_smt2.contains("(get-proof)"));

    let abs_ob1 =
        resolve_obligation(&abs_fx.obligations, Some("ensures:abs/ensures_1@abs_ok")).unwrap();
    let abs_smt2_1 = emit_obligation_smt2(&abs_fx.module, &abs_fx.admitted, abs_ob1)
        .expect("abs_ok ensures_1 SMT-LIB2 export must succeed");
    assert_balanced_parens(&abs_smt2_1);
    assert!(abs_smt2_1.contains("(let "));

    // Missing solver binary returns SolverUnavailable with `is_unknown() == true` and zero panic.
    let err = run_cvc5_alethe(&abs_smt2, "/nonexistent/cvc5", 5_000).unwrap_err();
    assert!(matches!(err, AletheError::SolverUnavailable { .. }));
    assert!(err.is_unknown());
}

#[test]
fn nested_anchors_compound_bool_equiv_distinct_and_nary_and_bridge() {
    let src = r#"
        contract rich_demo(a: bool, b: bool, c: bool, x: Int, y: Int) -> Int
            requires a && b && c
            requires x == y
            requires x >= 1
            ensures |r| r >= 1

        total fn rich_impl(a: bool, b: bool, c: bool, x: Int, y: Int) -> Int implements rich_demo {
            y
        }
    "#;
    let fx = compile_and_lower_single(src, "rich_impl");
    let ob = resolve_obligation(&fx.obligations, Some("ensures_0")).unwrap();

    // Exercises:
    // - 3-conjunct `&&` bridging `(and a b c)` from Vouch left-assoc `If(If(a, b, false), c, false)`
    // - nested anchors (`outer` containing `inner`)
    // - compound Bool equivalence `(and a b)` <-> `(and b a)` via `equiv_neg1` & `equiv_pos2`
    // - `(distinct x y)` inside `la_generic`
    let proof = r#"
        (assume h_abc (and a b c))
        (assume h_xy (= x y))
        (assume h_x1 (>= x 1))
        (assume h_neg (not (>= (rich_impl a b c x y) 1)))

        (step t_a (cl a) :rule and :premises (h_abc) :args (0))
        (step t_b (cl b) :rule and :premises (h_abc) :args (1))

        (anchor :step t_outer)
          (assume t_outer.a0 (not (and a b)))
          (anchor :step t_inner)
            (assume t_inner.a0 (and a b))
            (step t_inner.t1 (cl) :rule resolution :premises (t_inner.a0 t_outer.a0))
          (step t_inner (cl (not (and a b))) :rule subproof)
          (step t_outer.t2 (cl (not a) (not b)) :rule not_and :premises (t_inner))
          (step t_outer.t3 (cl) :rule resolution :premises (t_outer.t2 t_a t_b))
        (step t_outer (cl (not (not (and a b)))) :rule subproof)

        ; Compound Bool equivalence `(and a b) = (and b a)` via `equiv_neg1`
        (step t_ab (cl (and a b)) :rule not_not :premises (t_outer))
        (step t_ba_ax (cl (and b a) (not b) (not a)) :rule and_neg)
        (step t_ba (cl (and b a)) :rule resolution :premises (t_ba_ax t_b t_a))
        (step t_comp_eq_ax (cl (= (and a b) (and b a)) (not (and a b)) (not (and b a))) :rule equiv_neg1)
        (step t_comp_eq (cl (= (and a b) (and b a))) :rule resolution :premises (t_comp_eq_ax t_ab t_ba))
        (step t_comp_pos2 (cl (not (= (and a b) (and b a))) (not (and a b)) (and b a)) :rule equiv_pos2)
        (step t_ba2 (cl (and b a)) :rule resolution :premises (t_comp_pos2 t_comp_eq t_ab))

        ; Use `(distinct x y)` inside `la_generic` (`distinct x y` = `not (= x y)`, so negated is `x = y`)
        (step t_def (cl (= (rich_impl a b c x y) y)) :rule def_unfold)
        (step t_la_dist (cl (distinct x y) (not (>= x 1)) (>= y 1)) :rule la_generic :args ((- 1) 1 1))
        (step t_y1 (cl (>= y 1)) :rule resolution :premises (t_la_dist h_xy h_x1))
        (step t_res_ge1 (cl (not (= (rich_impl a b c x y) y)) (not (>= y 1)) (>= (rich_impl a b c x y) 1)) :rule la_generic :args (1 1 1))
        (step t_end (cl) :rule resolution :premises (t_res_ge1 t_def t_y1 h_neg))
    "#;

    let out = prove_alethe_obligation(
        proof,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .expect("nested anchors + compound Bool equiv + distinct + n-ary and bridge must verify");
    assert_eq!(out.certs.len(), 1);
}

#[test]
fn invalid_totality_and_invalid_comp_simplify_rejected_by_kernel() {
    let fx = load_abs_fixture();
    let ob = resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_0@abs_ok")).unwrap();

    // `(< x 0) \/ (< 0 x)` is NOT total (false when x == 0)! Kernel LinearArith MUST reject!
    let bad_totality = r#"
        (assume a0 (not (>= (abs_ok x) 0)))
        (step t_bad (cl (< x 0) (< 0 x)) :rule la_totality)
        (step t_def (cl (= (abs_ok x) (ite (< x 0) (- x) x))) :rule def_unfold)
        (step t1 (cl (not (< x 0)) (= (abs_ok x) (- x))) :rule ite1 :premises (t_def))
        (step t2 (cl (< x 0) (= (abs_ok x) x)) :rule ite2 :premises (t_def))
        (step t3 (cl (not (= (abs_ok x) (- x))) (not (< x 0)) (>= (abs_ok x) 0)) :rule la_generic :args (1 1 1))
        (step t4 (cl (not (= (abs_ok x) x)) (< x 0) (>= (abs_ok x) 0)) :rule la_generic :args (1 1 1))
        (step t5 (cl (not (< x 0))) :rule resolution :premises (t3 t1 a0))
        (step t6 (cl (< x 0)) :rule resolution :premises (t4 t2 a0))
        (step t7 (cl) :rule resolution :premises (t5 t6))
    "#;
    let err_tot = prove_alethe_obligation(
        bad_totality,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(
        err_tot,
        AletheError::Kernel(KernelError::ProofRejected { .. })
    ));

    // `(= (< x 0) (<= x 0))` is FALSE when x == 0! Kernel LinearArith MUST reject!
    let bad_comp = bad_totality.replace(
        "(step t_bad (cl (< x 0) (< 0 x)) :rule la_totality)",
        "(step t_bad (cl (= (< x 0) (<= x 0))) :rule comp_simplify)",
    );
    let err_comp = prove_alethe_obligation(
        &bad_comp,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(matches!(
        err_comp,
        AletheError::Kernel(KernelError::ProofRejected { .. })
    ));
}

#[test]
fn smt2_export_rejects_unsupported_non_qf_goal_matrix() {
    let fx = load_abs_fixture();
    let ob = resolve_obligation(&fx.obligations, Some("ensures:abs/ensures_0@abs_ok")).unwrap();
    // Synthesize an obligation with a nested `Forall` inside the goal matrix.
    let mut nested_ob = ob.clone();
    nested_ob.goal = vouch_kernel::VclProp::Implies(
        Box::new(vouch_kernel::VclProp::BoolTrue(
            vouch_kernel::VclTerm::bool_lit(true),
        )),
        Box::new(ob.goal.clone()),
    );
    let err = emit_obligation_smt2(&fx.module, &fx.admitted, &nested_ob).unwrap_err();
    assert!(matches!(err, AletheError::UnsupportedObligation { .. }));
    assert!(err.is_unknown());
}

#[test]
fn parse_cvc5_wrapped_and_duplicate_dump_proofs() {
    let wrapped = r#"
unsat
(
(assume a0 (not (>= (abs_ok x) 0)))
(step t1 (cl (>= (abs_ok x) 0)) :rule hole)
)
"#;
    let parsed = parse_alethe(wrapped).expect("single wrapped cvc5 proof must parse");
    assert_eq!(parsed.commands.len(), 2);

    let duplicated = format!(
        "{wrapped}\n(\n(assume a0 (not (>= (abs_ok x) 0)))\n(step t1 (cl (>= (abs_ok x) 0)) :rule hole)\n)\n"
    );
    let parsed_dup =
        parse_alethe(&duplicated).expect("duplicate --dump-proofs wrappers must parse");
    assert_eq!(parsed_dup.commands.len(), 2);

    let typed_assign = r#"
unsat
(
(anchor :step t1 :args ((x Int) (:= (x Int) x)))
(assume t1.a0 (>= x 0))
(step t1.t0 (cl (= x x)) :rule refl)
(step t1 (cl (= x x)) :rule subproof :discharge (t1.a0))
)
"#;
    let parsed_typed = parse_alethe(typed_assign).expect("cvc5 typed anchor assign must parse");
    assert_eq!(parsed_typed.commands.len(), 4);
}

fn assert_balanced_parens(src: &str) {
    let mut depth = 0i64;
    for ch in src.chars() {
        match ch {
            '(' => depth += 1,
            ')' => {
                depth -= 1;
                assert!(depth >= 0, "unbalanced closing paren in SMT-LIB2:\n{src}");
            }
            _ => {}
        }
    }
    assert_eq!(depth, 0, "unclosed parens in SMT-LIB2:\n{src}");
}

#[test]
fn k2_2_checked_construct_proved_via_alethe_and_anti_circularity_rejected() {
    let src = r#"
        pub total fn is_nonneg(x: Int) -> bool { x >= 0 }
        pub type NonNegInt = Checked<Int, is_nonneg>

        pub total fn step_nonneg(x: Int) -> NonNegInt {
            if x >= 1 {
                NonNegInt::from_proved(x - 1)
            } else {
                NonNegInt::from_proved(0)
            }
        }
    "#;
    let (sm, res) = vouch_sir::compile_single("checked_alethe_construct.vch", src);
    let module = res.unwrap_or_else(|d| panic!("compile failed: {d:?}"));
    let step_fn = module.find_function("step_nonneg").unwrap();
    let out_low =
        vouch_lower::lower_function_env_with_obligations(&module, &sm, step_fn.id).unwrap();

    // Unproved CheckedFromProved site #0 must prevent direct `admit_env`.
    assert!(
        vouch_kernel::admit_env(&out_low.lowered.env).is_err(),
        "step_nonneg has unproved CheckedFromProved site #0 and must not admit without proof"
    );
    let ob = resolve_obligation(
        &out_low.obligations,
        Some("checked:step_nonneg/checked_0@step_nonneg"),
    )
    .expect("must emit checked:step_nonneg/checked_0@step_nonneg");

    let prefix_admitted = vouch_kernel::admit_prefix_for_obligations(&out_low.lowered.env)
        .expect("prefix admission must succeed before step_nonneg");
    let smt2_step = emit_obligation_smt2(&module, &prefix_admitted, ob)
        .expect("emit_obligation_smt2 for CheckedConstruct must succeed");
    assert_balanced_parens(&smt2_step);
    assert!(smt2_step.contains("(define-fun is_nonneg "));

    // 1. Valid Alethe proof discharges CheckedConstruct and admits `step_nonneg`.
    let proof = r#"
        (assume h_neg (not (ite (>= x 1) (is_nonneg (- x 1)) true)))
        (step t_true (cl true) :rule true)
        (step t_ni1 (cl (>= x 1) (not true)) :rule not_ite1 :premises (h_neg))
        (step t_guard (cl (>= x 1)) :rule resolution :premises (t_ni1 t_true))
        (step t_ni2 (cl (not (>= x 1)) (not (is_nonneg (- x 1)))) :rule not_ite2 :premises (h_neg))
        (step t_neg_pred (cl (not (is_nonneg (- x 1)))) :rule resolution :premises (t_ni2 t_guard))
        (step t_def (cl (= (is_nonneg (- x 1)) (>= (- x 1) 0))) :rule def_unfold)
        (step t_eq2 (cl (is_nonneg (- x 1)) (not (>= (- x 1) 0))) :rule equiv2 :premises (t_def))
        (step t_lia (cl (not (>= x 1)) (>= (- x 1) 0)) :rule lia_generic)
        (step t_end (cl) :rule resolution :premises (t_eq2 t_neg_pred t_lia t_guard))
    "#;
    let (admitted, out_prove) = vouch_alethe::prove_alethe_for_unadmitted_env(
        proof,
        &module,
        &out_low.lowered,
        &out_low.obligations,
        ob,
        10_000,
    )
    .expect("CheckedConstruct Alethe proof must admit env and produce certificate");
    assert_eq!(out_prove.certs.len(), 1);
    assert_eq!(
        out_prove.certs[0]
            .obligation_id
            .as_ref()
            .map(|id| id.display_id())
            .as_deref(),
        Some("checked:step_nonneg/checked_0@step_nonneg")
    );
    assert!(
        admitted.get(vouch_kernel::DefId(step_fn.id.0)).is_some(),
        "step_nonneg must be admitted after discharging checked_0"
    );

    // 2. Anti-circularity: unfolding `step_nonneg` inside its own CheckedConstruct proof is rejected!
    let circular_proof = r#"
        (assume h_neg (not (ite (>= x 1) (is_nonneg (- x 1)) true)))
        (step t_circ (cl (= (step_nonneg x) (step_nonneg x))) :rule def_unfold)
        (step t_end (cl) :rule resolution :premises (h_neg))
    "#;
    let circ_err = vouch_alethe::prove_alethe_for_unadmitted_env(
        circular_proof,
        &module,
        &out_low.lowered,
        &out_low.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(
        !circ_err.is_unknown(),
        "circular def_unfold in CheckedConstruct must be hard-rejected: {circ_err:?}"
    );
}

#[test]
fn k2_2_checked_consumer_proved_via_checked_pred_and_anti_smuggling_rejected() {
    let src = r#"
        pub total fn is_nonneg(x: Int) -> bool { x >= 0 }
        pub total fn is_nonzero(x: Int) -> bool { x != 0 }
        pub type NonNegInt = Checked<Int, is_nonneg>
        pub type NonZeroInt = Checked<Int, is_nonzero>

        contract sum_nonneg_spec(a: NonNegInt, b: NonNegInt, nz: NonZeroInt) -> Int
            ensures |r| r >= 0

        pub total fn sum_nonneg_impl(a: NonNegInt, b: NonNegInt, nz: NonZeroInt) -> Int implements sum_nonneg_spec {
            a.value() + b.value()
        }
    "#;
    let fx = compile_and_lower_single(src, "sum_nonneg_impl");
    let ob = resolve_obligation(&fx.obligations, Some("ensures_0")).unwrap();

    // 1. Valid consumer proof using both `(checked_value a)` and `(|checked_value$Checked_is_nonneg| b)`
    //    plus both direct `(assume ... (P (checked_value a)))` and `(= (P ...) true)` forms!
    let proof = r#"
        (assume h_pa (is_nonneg (checked_value a)))
        (assume h_pb_eq (= (is_nonneg (|checked_value$Checked_is_nonneg| b)) true))
        (assume h_neg (not (>= (sum_nonneg_impl a b nz) 0)))

        (step t_true (cl true) :rule true)
        (step t_pb_imp (cl (not (= (is_nonneg (checked_value b)) true)) (is_nonneg (checked_value b)) (not true)) :rule equiv_pos1)
        (step t_pb (cl (is_nonneg (checked_value b))) :rule resolution :premises (t_pb_imp h_pb_eq t_true))

        (step t_def_pa (cl (= (is_nonneg (checked_value a)) (>= (checked_value a) 0))) :rule def_unfold)
        (step t_sym_pa (cl (= (>= (checked_value a) 0) (is_nonneg (checked_value a)))) :rule symm :premises (t_def_pa))
        (step t_eq_pa (cl (not (= (>= (checked_value a) 0) (is_nonneg (checked_value a)))) (>= (checked_value a) 0) (not (is_nonneg (checked_value a)))) :rule equiv_pos1)
        (step t_ge_a (cl (>= (checked_value a) 0)) :rule resolution :premises (t_eq_pa t_sym_pa h_pa))

        (step t_def_pb (cl (= (is_nonneg (checked_value b)) (>= (checked_value b) 0))) :rule def_unfold)
        (step t_sym_pb (cl (= (>= (checked_value b) 0) (is_nonneg (checked_value b)))) :rule symm :premises (t_def_pb))
        (step t_eq_pb (cl (not (= (>= (checked_value b) 0) (is_nonneg (checked_value b)))) (>= (checked_value b) 0) (not (is_nonneg (checked_value b)))) :rule equiv_pos1)
        (step t_ge_b (cl (>= (checked_value b) 0)) :rule resolution :premises (t_eq_pb t_sym_pb t_pb))

        (step t_def_sum (cl (= (sum_nonneg_impl a b nz) (+ (checked_value a) (checked_value b)))) :rule def_unfold)
        (step t_refl_0 (cl (= 0 0)) :rule refl)
        (step t_cong_ge (cl (= (>= (sum_nonneg_impl a b nz) 0) (>= (+ (checked_value a) (checked_value b)) 0))) :rule cong :premises (t_def_sum t_refl_0))
        (step t_eq_ge (cl (not (= (>= (sum_nonneg_impl a b nz) 0) (>= (+ (checked_value a) (checked_value b)) 0))) (>= (sum_nonneg_impl a b nz) 0) (not (>= (+ (checked_value a) (checked_value b)) 0))) :rule equiv_pos1)
        (step t_lia (cl (not (>= (checked_value a) 0)) (not (>= (checked_value b) 0)) (>= (+ (checked_value a) (checked_value b)) 0)) :rule lia_generic)
        (step t_end (cl) :rule resolution :premises (t_eq_ge t_cong_ge h_neg t_lia t_ge_a t_ge_b))
    "#;

    let out = prove_alethe_obligation(
        proof,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .expect("Checked consumer obligation must verify via CheckedPred");
    assert_eq!(out.certs.len(), 1);
    assert!(
        out.certs[0].rules_used.iter().any(|r| r == "CheckedPred"),
        "certificate must record CheckedPred rule: {:?}",
        out.certs[0].rules_used
    );

    // 2. Anti-smuggling: assuming `is_nonzero` on `a: Checked<Int, is_nonneg>` MUST fail with UntrustedAssume!
    let smuggled_direct = r#"
        (assume h_bad (is_nonzero (checked_value a)))
        (assume h_neg (not (>= (sum_nonneg_impl a b nz) 0)))
        (step t_end (cl) :rule resolution :premises (h_bad h_neg))
    "#;
    let err_direct = prove_alethe_obligation(
        smuggled_direct,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(
        matches!(err_direct, AletheError::UntrustedAssume { .. }),
        "expected UntrustedAssume on mismatched predicate, got {err_direct:?}"
    );

    let smuggled_eq_true = r#"
        (assume h_bad (= (is_nonzero (checked_value a)) true))
        (assume h_neg (not (>= (sum_nonneg_impl a b nz) 0)))
        (step t_end (cl) :rule resolution :premises (h_bad h_neg))
    "#;
    let err_eq = prove_alethe_obligation(
        smuggled_eq_true,
        &fx.module,
        &fx.lowered,
        &fx.admitted,
        &fx.obligations,
        ob,
        10_000,
    )
    .unwrap_err();
    assert!(
        matches!(err_eq, AletheError::UntrustedAssume { .. }),
        "expected UntrustedAssume on `(= (other_pred (checked_value a)) true)`, got {err_eq:?}"
    );
}

#[test]
fn k2_2_smt2_export_emits_checked_sorts_projectors_and_predicate_assertions() {
    let src = r#"
        pub total fn is_nonneg(x: Int) -> bool { x >= 0 }
        pub total fn is_nonzero(x: Int) -> bool { x != 0 }
        pub type NonNegInt = Checked<Int, is_nonneg>
        pub type NonZeroInt = Checked<Int, is_nonzero>

        contract sum_nonneg_spec(a: NonNegInt, b: NonNegInt, nz: NonZeroInt) -> Int
            ensures |r| r >= 0

        pub total fn sum_nonneg_impl(a: NonNegInt, b: NonNegInt, nz: NonZeroInt) -> Int implements sum_nonneg_spec {
            a.value() + b.value() + (0 / nz.value())
        }
    "#;
    let fx = compile_and_lower_single(src, "sum_nonneg_impl");
    let ob = resolve_obligation(&fx.obligations, Some("ensures_0")).unwrap();

    let smt2 = emit_obligation_smt2(&fx.module, &fx.admitted, ob)
        .expect("emit_obligation_smt2 must succeed for Checked parameters");
    assert_balanced_parens(&smt2);
    assert!(
        smt2.contains("(declare-sort Checked_is_nonneg 0)"),
        "missing Checked_is_nonneg sort:\n{smt2}"
    );
    assert!(
        smt2.contains("(declare-sort Checked_is_nonzero 0)"),
        "missing Checked_is_nonzero sort:\n{smt2}"
    );
    assert!(
        smt2.contains("(declare-fun |checked_value$Checked_is_nonneg| (Checked_is_nonneg) Int)"),
        "missing checked_value projector for Checked_is_nonneg:\n{smt2}"
    );
    assert!(
        smt2.contains("(declare-fun |checked_value$Checked_is_nonzero| (Checked_is_nonzero) Int)"),
        "missing checked_value projector for Checked_is_nonzero:\n{smt2}"
    );
    assert!(
        smt2.contains("(define-fun is_nonneg "),
        "missing predicate definition is_nonneg:\n{smt2}"
    );
    assert!(
        smt2.contains("(assert (is_nonneg (|checked_value$Checked_is_nonneg| a)))"),
        "missing Checked predicate assertion for `a`:\n{smt2}"
    );
    assert!(
        smt2.contains("(assert (is_nonneg (|checked_value$Checked_is_nonneg| b)))"),
        "missing Checked predicate assertion for `b`:\n{smt2}"
    );
    assert!(
        smt2.contains("(assert (is_nonzero (|checked_value$Checked_is_nonzero| nz)))"),
        "missing Checked predicate assertion for `nz`:\n{smt2}"
    );
}
