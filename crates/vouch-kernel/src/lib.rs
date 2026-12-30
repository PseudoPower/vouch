pub mod admit;
pub mod eval;
pub mod pretty;
pub mod types;

pub use admit::admit_env;
pub use eval::{check_eval_eq, eval_closed};
pub use pretty::{format_def, format_term};
pub use types::*;

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::BigInt;

    fn bin(op: VclBinOp, lhs: VclTerm, rhs: VclTerm) -> VclTerm {
        VclTerm::Binary {
            op,
            lhs: Box::new(lhs),
            rhs: Box::new(rhs),
            origin: None,
        }
    }

    #[test]
    fn rejects_direct_and_mutual_cyclic_definitions() {
        let f = VclDef {
            id: DefId(0),
            name: "f".to_string(),
            version: None,
            params: vec![(VarId(0), "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: bin(
                VclBinOp::Add,
                VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::var(VarId(0))],
                    origin: None,
                },
                VclTerm::int_lit(1),
            ),
            origin: None,
        };
        let err = admit_env(&VclEnv {
            defs: vec![f],
            ..Default::default()
        })
        .unwrap_err();
        assert!(matches!(err, KernelError::CyclicDefinition { .. }));
    }

    #[test]
    fn short_circuit_four_cases_t06() {
        let x = VclTerm::var(VarId(0));
        let div_gt_zero = || {
            bin(
                VclBinOp::Gt,
                bin(VclBinOp::Div, VclTerm::int_lit(100), x.clone()),
                VclTerm::int_lit(0),
            )
        };

        let safe_and = VclTerm::and_short_circuit(
            bin(VclBinOp::Ne, x.clone(), VclTerm::int_lit(0)),
            div_gt_zero(),
            None,
        );
        let safe_or = VclTerm::or_short_circuit(
            bin(VclBinOp::Eq, x.clone(), VclTerm::int_lit(0)),
            div_gt_zero(),
            None,
        );
        let bad_and = VclTerm::and_short_circuit(
            bin(VclBinOp::Eq, x.clone(), VclTerm::int_lit(0)),
            div_gt_zero(),
            None,
        );
        let bad_or = VclTerm::or_short_circuit(
            bin(VclBinOp::Ne, x.clone(), VclTerm::int_lit(0)),
            div_gt_zero(),
            None,
        );

        let make_def = |body: VclTerm| VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "guard_test".to_string(),
                version: None,
                params: vec![(VarId(0), "x".to_string(), VclType::Int)],
                ret_ty: VclType::Bool,
                requires: None,
                body,
                origin: None,
            }],
            ..Default::default()
        };

        let admitted_and = admit_env(&make_def(safe_and)).unwrap();
        let (v1, _) = eval_closed(
            &admitted_and,
            &VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::int_lit(0)],
                origin: None,
            },
            100,
        )
        .unwrap();
        assert_eq!(v1, VclValue::Bool(false));

        let admitted_or = admit_env(&make_def(safe_or)).unwrap();
        let (v2, _) = eval_closed(
            &admitted_or,
            &VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::int_lit(0)],
                origin: None,
            },
            100,
        )
        .unwrap();
        assert_eq!(v2, VclValue::Bool(true));

        assert!(matches!(
            admit_env(&make_def(bad_and)).unwrap_err(),
            KernelError::UnresolvedDomainCheck { op: "div", .. }
        ));
        assert!(matches!(
            admit_env(&make_def(bad_or)).unwrap_err(),
            KernelError::UnresolvedDomainCheck { op: "div", .. }
        ));
    }

    #[test]
    fn rejects_stuck_closed_terms_even_when_syntactically_identical() {
        let id_def = VclDef {
            id: DefId(0),
            name: "id".to_string(),
            version: None,
            params: vec![(VarId(0), "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::var(VarId(0)),
            origin: None,
        };
        let env = admit_env(&VclEnv {
            defs: vec![id_def],
            ..Default::default()
        })
        .unwrap();

        let stuck_div = bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::int_lit(0));
        let goal = VclGoal {
            goal_id: "stuck_goal".to_string(),
            target_def: DefId(0),
            expected_target_version: None,
            expected_target_digest: None,
            lhs: VclTerm::Call {
                callee: DefId(0),
                args: vec![stuck_div.clone()],
                origin: None,
            },
            rhs: stuck_div,
        };
        assert!(matches!(
            check_eval_eq(&env, &goal, 50).unwrap_err(),
            KernelError::StuckDomainError { op: "div", .. }
        ));
    }

    /// K0.2 test: hand-written `fold_until` over empty list, first-item early return,
    /// mid-list early return (skipping division-by-zero trap in later items / tail!),
    /// explicit environment capture, and canonical Map duplicate-key / missing-key semantics.
    #[test]
    fn k0_2_fold_until_early_return_env_capture_and_canonical_map() {
        // Step def `sum_positive_until_neg(cap: Int, acc: Int, x: Int) -> Step<Int, Int>`:
        // if x < 0 then Return(-1) else if x > cap then Return(-2) else Continue(acc + x)
        let step_def = VclDef {
            id: DefId(0),
            name: "sum_step".to_string(),
            version: None,
            params: vec![
                (VarId(0), "cap".to_string(), VclType::Int),
                (VarId(1), "acc".to_string(), VclType::Int),
                (VarId(2), "x".to_string(), VclType::Int),
            ],
            ret_ty: VclType::Step {
                ret_ty: Box::new(VclType::Int),
                state_ty: Box::new(VclType::Int),
            },
            requires: None,
            body: VclTerm::If {
                cond: Box::new(bin(
                    VclBinOp::Lt,
                    VclTerm::var(VarId(2)),
                    VclTerm::int_lit(0),
                )),
                then_branch: Box::new(VclTerm::StepReturn {
                    ret_ty: VclType::Int,
                    state_ty: VclType::Int,
                    value: Box::new(VclTerm::int_lit(-1)),
                    origin: None,
                }),
                else_branch: Box::new(VclTerm::If {
                    cond: Box::new(bin(
                        VclBinOp::Gt,
                        VclTerm::var(VarId(2)),
                        VclTerm::var(VarId(0)),
                    )),
                    then_branch: Box::new(VclTerm::StepReturn {
                        ret_ty: VclType::Int,
                        state_ty: VclType::Int,
                        value: Box::new(VclTerm::int_lit(-2)),
                        origin: None,
                    }),
                    else_branch: Box::new(VclTerm::StepContinue {
                        ret_ty: VclType::Int,
                        state_ty: VclType::Int,
                        state: Box::new(bin(
                            VclBinOp::Add,
                            VclTerm::var(VarId(1)),
                            VclTerm::var(VarId(2)),
                        )),
                        origin: None,
                    }),
                    origin: None,
                }),
                origin: None,
            },
            origin: None,
        };

        // Driver `run_sum(xs: List<Int>, cap: Int) -> Int`
        let run_def = VclDef {
            id: DefId(1),
            name: "run_sum".to_string(),
            version: None,
            params: vec![
                (
                    VarId(10),
                    "xs".to_string(),
                    VclType::List(Box::new(VclType::Int)),
                ),
                (VarId(11), "cap".to_string(), VclType::Int),
            ],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Match {
                scrutinee: Box::new(VclTerm::FoldUntil {
                    coll: Box::new(VclTerm::var(VarId(10))),
                    init: Box::new(VclTerm::int_lit(0)),
                    step_def: DefId(0),
                    env_args: vec![VclTerm::var(VarId(11))],
                    origin: None,
                }),
                arms: vec![
                    VclMatchArm {
                        pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(VarId(20)))),
                        guard: None,
                        body: VclTerm::var(VarId(20)),
                    },
                    VclMatchArm {
                        pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(VarId(21)))),
                        guard: None,
                        body: bin(
                            VclBinOp::Add,
                            VclTerm::var(VarId(21)),
                            VclTerm::int_lit(100),
                        ),
                    },
                ],
                origin: None,
            },
            origin: None,
        };

        let admitted = admit_env(&VclEnv {
            defs: vec![step_def, run_def],
            ..Default::default()
        })
        .expect("K0.2 fold_until admits cleanly");

        let eval_run = |items: Vec<i64>, cap: i64| -> (VclValue, u64) {
            let list_term = VclTerm::ListLit {
                elem_ty: VclType::Int,
                items: items.into_iter().map(VclTerm::int_lit).collect(),
                origin: None,
            };
            eval_closed(
                &admitted,
                &VclTerm::Call {
                    callee: DefId(1),
                    args: vec![list_term, VclTerm::int_lit(cap)],
                    origin: None,
                },
                500,
            )
            .unwrap()
        };

        // 1. Empty list -> Continue(0) + 100 = 100
        assert_eq!(eval_run(vec![], 10).0, VclValue::Int(BigInt::from(100)));
        // 2. First item negative -> immediate Return(-1), skips tail (+100)!
        let (v_first, steps_first) = eval_run(vec![-5, 1, 2, 3, 4, 5], 10);
        assert_eq!(v_first, VclValue::Int(BigInt::from(-1)));
        let (v_full, steps_full) = eval_run(vec![1, 1, 2, 3, 4, 5], 10);
        assert_eq!(v_full, VclValue::Int(BigInt::from(116)));
        assert!(
            steps_first < steps_full,
            "early Return must stop without evaluating remaining list elements"
        );
        // 3. Different captured `cap` values (`cap = 5` vs `cap = 3` on `[2, 4]`)
        assert_eq!(eval_run(vec![2, 4], 5).0, VclValue::Int(BigInt::from(106)));
        assert_eq!(eval_run(vec![2, 4], 3).0, VclValue::Int(BigInt::from(-2)));

        // 4. Canonical Map: duplicate key overwrites, canonical key order independent of insertion order,
        //    and missing key != explicit 0!
        let m1 = VclTerm::MapLit {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: vec![
                (VclTerm::u64_lit(2), VclTerm::int_lit(20)),
                (VclTerm::u64_lit(1), VclTerm::int_lit(5)),
                (VclTerm::u64_lit(1), VclTerm::int_lit(10)), // duplicate overwrites 5 -> 10
            ],
            origin: None,
        };
        let m2 = VclTerm::MapLit {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: vec![
                (VclTerm::u64_lit(1), VclTerm::int_lit(10)),
                (VclTerm::u64_lit(2), VclTerm::int_lit(20)),
            ],
            origin: None,
        };
        let m_with_explicit_zero = VclTerm::MapLit {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: vec![
                (VclTerm::u64_lit(1), VclTerm::int_lit(10)),
                (VclTerm::u64_lit(2), VclTerm::int_lit(20)),
                (VclTerm::u64_lit(3), VclTerm::int_lit(0)),
            ],
            origin: None,
        };

        let (v_m1, _) = eval_closed(&admitted, &m1, 100).unwrap();
        let (v_m2, _) = eval_closed(&admitted, &m2, 100).unwrap();
        let (v_m3, _) = eval_closed(&admitted, &m_with_explicit_zero, 100).unwrap();
        assert_eq!(v_m1, v_m2);
        assert_ne!(v_m2, v_m3, "missing key must differ from explicit zero");

        // Canonical key order check: `MapKeys(m1)` produces `[1u64, 2u64]` even though `2` was inserted first!
        let (keys_val, _) = eval_closed(
            &admitted,
            &VclTerm::Container {
                op: VclContainerOp::MapKeys { map: Box::new(m1) },
                origin: None,
            },
            100,
        )
        .unwrap();
        assert_eq!(
            keys_val,
            VclValue::List {
                elem_ty: VclType::U64,
                items: vec![VclValue::U64(1), VclValue::U64(2)],
            }
        );
    }
}
