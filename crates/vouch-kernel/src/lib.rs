#![forbid(unsafe_code)]

pub mod admit;
pub mod eval;
pub mod pretty;
pub mod proof;
pub mod types;

pub use admit::{admit_env, compute_vcl_env_digests};
pub use eval::{check_eval_eq, check_eval_pred, eval_closed};
pub use pretty::{format_def, format_prop, format_term};
pub use proof::*;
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

    #[test]
    fn map_remove_semantics_pretty_serde_and_admit() {
        use std::collections::BTreeMap;

        assert_eq!(VCL_VERSION, "vcl-k2-v2");

        let ledger_ty = VclType::Map(Box::new(VclType::U64), Box::new(VclType::Int));
        let remove_def = VclDef {
            id: DefId(0),
            name: "rm".to_string(),
            version: None,
            params: vec![
                (VarId(0), "m".to_string(), ledger_ty.clone()),
                (VarId(1), "k".to_string(), VclType::U64),
            ],
            ret_ty: ledger_ty.clone(),
            requires: None,
            body: VclTerm::Container {
                op: VclContainerOp::MapRemove {
                    map: Box::new(VclTerm::var(VarId(0))),
                    key: Box::new(VclTerm::var(VarId(1))),
                },
                origin: None,
            },
            origin: None,
        };
        let raw_env = VclEnv {
            defs: vec![remove_def],
            ..Default::default()
        };
        let env = admit_env(&raw_env).expect("MapRemove def admits cleanly");

        // Pretty-printing check
        let mut var_names = BTreeMap::new();
        var_names.insert(VarId(0), "m".to_string());
        let rm_term = VclTerm::Container {
            op: VclContainerOp::MapRemove {
                map: Box::new(VclTerm::var(VarId(0))),
                key: Box::new(VclTerm::u64_lit(2)),
            },
            origin: None,
        };
        assert_eq!(
            format_term(&rm_term, &raw_env, &var_names),
            "map_remove(m, 2u64)"
        );

        // Serde JSON round-trip for MapRemove term
        let term_json = serde_json::to_string(&rm_term).expect("serialize MapRemove term");
        let term_back: VclTerm =
            serde_json::from_str(&term_json).expect("deserialize MapRemove term");
        assert_eq!(term_back, rm_term);

        // Unsorted insertion order: {3: 30, 1: 10, 2: 20}
        let base_map = VclTerm::MapLit {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: vec![
                (VclTerm::u64_lit(3), VclTerm::int_lit(30)),
                (VclTerm::u64_lit(1), VclTerm::int_lit(10)),
                (VclTerm::u64_lit(2), VclTerm::int_lit(20)),
            ],
            origin: None,
        };

        // 1. Remove present key 2 -> {1: 10, 3: 30}
        let rm_present_call = VclTerm::Call {
            callee: DefId(0),
            args: vec![base_map.clone(), VclTerm::u64_lit(2)],
            origin: None,
        };
        let (present_val, _) = eval_closed(&env, &rm_present_call, 100).unwrap();
        let mut expected_entries = BTreeMap::new();
        expected_entries.insert(VclValue::U64(1), VclValue::Int(BigInt::from(10)));
        expected_entries.insert(VclValue::U64(3), VclValue::Int(BigInt::from(30)));
        let expected_present = VclValue::Map {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: expected_entries,
        };
        assert_eq!(present_val, expected_present);

        // Serde JSON round-trip on evaluated Map value after removal
        let val_json = serde_json::to_string(&present_val).expect("serialize Map value");
        let val_back: VclValue = serde_json::from_str(&val_json).expect("deserialize Map value");
        assert_eq!(val_back, present_val);

        // 2. Canonical key order preserved: MapKeys(rm(base_map, 2)) == [1u64, 3u64]
        let (keys_after_rm, _) = eval_closed(
            &env,
            &VclTerm::Container {
                op: VclContainerOp::MapKeys {
                    map: Box::new(rm_present_call),
                },
                origin: None,
            },
            100,
        )
        .unwrap();
        assert_eq!(
            keys_after_rm,
            VclValue::List {
                elem_ty: VclType::U64,
                items: vec![VclValue::U64(1), VclValue::U64(3)],
            }
        );

        // 3. Remove absent key 99 -> total no-op returning unchanged map
        let (absent_val, _) = eval_closed(
            &env,
            &VclTerm::Call {
                callee: DefId(0),
                args: vec![base_map.clone(), VclTerm::u64_lit(99)],
                origin: None,
            },
            100,
        )
        .unwrap();
        let (orig_val, _) = eval_closed(&env, &base_map, 100).unwrap();
        assert_eq!(absent_val, orig_val);

        // 4. Type mismatch rejections in admit_env
        let wrong_key_env = VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "bad_rm_key".to_string(),
                version: None,
                params: vec![(VarId(0), "m".to_string(), ledger_ty.clone())],
                ret_ty: ledger_ty.clone(),
                requires: None,
                body: VclTerm::Container {
                    op: VclContainerOp::MapRemove {
                        map: Box::new(VclTerm::var(VarId(0))),
                        key: Box::new(VclTerm::int_lit(1)), // Int instead of u64
                    },
                    origin: None,
                },
                origin: None,
            }],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&wrong_key_env).unwrap_err(),
            KernelError::TypeMismatch { .. }
        ));

        let non_map_env = VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "bad_rm_recv".to_string(),
                version: None,
                params: vec![(VarId(0), "x".to_string(), VclType::Int)],
                ret_ty: ledger_ty,
                requires: None,
                body: VclTerm::Container {
                    op: VclContainerOp::MapRemove {
                        map: Box::new(VclTerm::var(VarId(0))),
                        key: Box::new(VclTerm::u64_lit(1)),
                    },
                    origin: None,
                },
                origin: None,
            }],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&non_map_env).unwrap_err(),
            KernelError::TypeMismatch { .. }
        ));

        // 5. Domain checking & cycle detection recurse into MapRemove subterms
        let int_map_ty = VclType::Map(Box::new(VclType::Int), Box::new(VclType::Int));
        let div_in_key_env = VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "rm_div".to_string(),
                version: None,
                params: vec![
                    (VarId(0), "m".to_string(), int_map_ty.clone()),
                    (VarId(1), "d".to_string(), VclType::Int),
                ],
                ret_ty: int_map_ty.clone(),
                requires: None,
                body: VclTerm::Container {
                    op: VclContainerOp::MapRemove {
                        map: Box::new(VclTerm::var(VarId(0))),
                        key: Box::new(bin(
                            VclBinOp::Div,
                            VclTerm::int_lit(1),
                            VclTerm::var(VarId(1)),
                        )),
                    },
                    origin: None,
                },
                origin: None,
            }],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&div_in_key_env).unwrap_err(),
            KernelError::UnresolvedDomainCheck { op: "div", .. }
        ));

        let cyclic_rm_env = VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "rm_cyc".to_string(),
                version: None,
                params: vec![(VarId(0), "m".to_string(), int_map_ty.clone())],
                ret_ty: int_map_ty,
                requires: None,
                body: VclTerm::Container {
                    op: VclContainerOp::MapRemove {
                        map: Box::new(VclTerm::Call {
                            callee: DefId(0),
                            args: vec![VclTerm::var(VarId(0))],
                            origin: None,
                        }),
                        key: Box::new(VclTerm::int_lit(1)),
                    },
                    origin: None,
                },
                origin: None,
            }],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&cyclic_rm_env).unwrap_err(),
            KernelError::CyclicDefinition { .. }
        ));
    }

    #[test]
    fn list_push_semantics_pretty_serde_and_admit() {
        use std::collections::BTreeMap;

        let list_int_ty = VclType::List(Box::new(VclType::Int));
        let push_def = VclDef {
            id: DefId(0),
            name: "push_int".to_string(),
            version: None,
            params: vec![
                (VarId(0), "xs".to_string(), list_int_ty.clone()),
                (VarId(1), "x".to_string(), VclType::Int),
            ],
            ret_ty: list_int_ty.clone(),
            requires: None,
            body: VclTerm::Container {
                op: VclContainerOp::ListPush {
                    list: Box::new(VclTerm::var(VarId(0))),
                    elem: Box::new(VclTerm::var(VarId(1))),
                },
                origin: None,
            },
            origin: None,
        };
        let raw_env = VclEnv {
            defs: vec![push_def],
            ..Default::default()
        };
        let env = admit_env(&raw_env).expect("ListPush def admits cleanly");

        // Pretty-printing check
        let mut var_names = BTreeMap::new();
        var_names.insert(VarId(0), "xs".to_string());
        let push_term = VclTerm::Container {
            op: VclContainerOp::ListPush {
                list: Box::new(VclTerm::var(VarId(0))),
                elem: Box::new(VclTerm::int_lit(3)),
            },
            origin: None,
        };
        assert_eq!(
            format_term(&push_term, &raw_env, &var_names),
            "list_push(xs, 3)"
        );

        // Serde JSON round-trip for ListPush term
        let term_json = serde_json::to_string(&push_term).expect("serialize ListPush term");
        let term_back: VclTerm =
            serde_json::from_str(&term_json).expect("deserialize ListPush term");
        assert_eq!(term_back, push_term);

        // 1. Push onto empty list -> [42]
        let empty_list = VclTerm::ListLit {
            elem_ty: VclType::Int,
            items: vec![],
            origin: None,
        };
        let (pushed_empty, _) = eval_closed(
            &env,
            &VclTerm::Call {
                callee: DefId(0),
                args: vec![empty_list, VclTerm::int_lit(42)],
                origin: None,
            },
            100,
        )
        .unwrap();
        assert_eq!(
            pushed_empty,
            VclValue::List {
                elem_ty: VclType::Int,
                items: vec![VclValue::Int(BigInt::from(42))],
            }
        );

        // 2. Push onto non-empty list [1, 2] -> [1, 2, 3]
        let non_empty_list = VclTerm::ListLit {
            elem_ty: VclType::Int,
            items: vec![VclTerm::int_lit(1), VclTerm::int_lit(2)],
            origin: None,
        };
        let (pushed_non_empty, _) = eval_closed(
            &env,
            &VclTerm::Call {
                callee: DefId(0),
                args: vec![non_empty_list, VclTerm::int_lit(3)],
                origin: None,
            },
            100,
        )
        .unwrap();
        assert_eq!(
            pushed_non_empty,
            VclValue::List {
                elem_ty: VclType::Int,
                items: vec![
                    VclValue::Int(BigInt::from(1)),
                    VclValue::Int(BigInt::from(2)),
                    VclValue::Int(BigInt::from(3)),
                ],
            }
        );

        // 3. Type mismatch rejections in admit_env
        let wrong_elem_env = VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "bad_push_elem".to_string(),
                version: None,
                params: vec![(VarId(0), "xs".to_string(), list_int_ty.clone())],
                ret_ty: list_int_ty.clone(),
                requires: None,
                body: VclTerm::Container {
                    op: VclContainerOp::ListPush {
                        list: Box::new(VclTerm::var(VarId(0))),
                        elem: Box::new(VclTerm::bool_lit(true)), // Bool instead of Int
                    },
                    origin: None,
                },
                origin: None,
            }],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&wrong_elem_env).unwrap_err(),
            KernelError::TypeMismatch { .. }
        ));

        let non_list_env = VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "bad_push_recv".to_string(),
                version: None,
                params: vec![(VarId(0), "x".to_string(), VclType::Int)],
                ret_ty: list_int_ty.clone(),
                requires: None,
                body: VclTerm::Container {
                    op: VclContainerOp::ListPush {
                        list: Box::new(VclTerm::var(VarId(0))),
                        elem: Box::new(VclTerm::int_lit(1)),
                    },
                    origin: None,
                },
                origin: None,
            }],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&non_list_env).unwrap_err(),
            KernelError::TypeMismatch { .. }
        ));

        // 4. Domain checking & cycle detection recurse into ListPush subterms
        let div_in_elem_env = VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "push_div".to_string(),
                version: None,
                params: vec![
                    (VarId(0), "xs".to_string(), list_int_ty.clone()),
                    (VarId(1), "d".to_string(), VclType::Int),
                ],
                ret_ty: list_int_ty.clone(),
                requires: None,
                body: VclTerm::Container {
                    op: VclContainerOp::ListPush {
                        list: Box::new(VclTerm::var(VarId(0))),
                        elem: Box::new(bin(
                            VclBinOp::Div,
                            VclTerm::int_lit(10),
                            VclTerm::var(VarId(1)),
                        )),
                    },
                    origin: None,
                },
                origin: None,
            }],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&div_in_elem_env).unwrap_err(),
            KernelError::UnresolvedDomainCheck { op: "div", .. }
        ));

        let cyclic_push_env = VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "push_cyc".to_string(),
                version: None,
                params: vec![(VarId(0), "xs".to_string(), list_int_ty.clone())],
                ret_ty: list_int_ty,
                requires: None,
                body: VclTerm::Container {
                    op: VclContainerOp::ListPush {
                        list: Box::new(VclTerm::Call {
                            callee: DefId(0),
                            args: vec![VclTerm::var(VarId(0))],
                            origin: None,
                        }),
                        elem: Box::new(VclTerm::int_lit(1)),
                    },
                    origin: None,
                },
                origin: None,
            }],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&cyclic_push_env).unwrap_err(),
            KernelError::CyclicDefinition { .. }
        ));
    }

    /// K1.0 test: hand-constructed pure state-tuple `EvalEq` goal on DEC-003.
    /// - `batch_ok(ledger, txs) -> (Status, Ledger)` rolls back on self-transfer, so
    ///   `via_dec_eval` evaluates to `(true, Outcome::Reject)` and passes `check_eval_eq`.
    /// - `batch_dirty(ledger, txs) -> (Status, Ledger)` returns `(Status::Rejected, dirty_ledger)`,
    ///   so `via_adapter_ok` detects `ledger_after != ledger_before` -> `false`, and
    ///   `check_eval_eq` fails with `EvalNotEqual { lhs_value: (false, Reject), rhs_value: (true, Reject) }`.
    #[test]
    fn k1_0_state_tuple_eval_eq_dec_003() {
        use std::collections::BTreeMap;

        let ledger_ty = VclType::Map(Box::new(VclType::U64), Box::new(VclType::Int));
        let transfer_id = StructId(0);
        let transfer_ty = VclType::Struct(transfer_id);
        let tx_list_ty = VclType::List(Box::new(transfer_ty.clone()));
        let status_id = EnumId(0);
        let status_ty = VclType::Enum(status_id);
        let outcome_id = EnumId(1);
        let outcome_ty = VclType::Enum(outcome_id);

        let raw_ret_ty = VclType::Tuple(vec![status_ty.clone(), ledger_ty.clone()]);
        let step_ty = VclType::Step {
            ret_ty: Box::new(raw_ret_ty.clone()),
            state_ty: Box::new(ledger_ty.clone()),
        };
        let dec_eval_ret_ty = VclType::Tuple(vec![VclType::Bool, outcome_ty.clone()]);

        let status_committed = || VclTerm::EnumLit {
            id: status_id,
            variant_idx: 0,
            payload: None,
            origin: None,
        };
        let status_rejected = || VclTerm::EnumLit {
            id: status_id,
            variant_idx: 1,
            payload: None,
            origin: None,
        };
        let outcome_commit = |ledger: VclTerm| VclTerm::EnumLit {
            id: outcome_id,
            variant_idx: 0,
            payload: Some(Box::new(ledger)),
            origin: None,
        };
        let outcome_reject = || VclTerm::EnumLit {
            id: outcome_id,
            variant_idx: 1,
            payload: None,
            origin: None,
        };
        let outcome_reject_val = VclValue::Enum {
            id: outcome_id,
            variant_idx: 1,
            payload: None,
        };

        let make_tx_step_body = |cur_var: VarId, tx_var: VarId, rollback_ledger: VclTerm| {
            let tx_from = || VclTerm::FieldProj {
                base: Box::new(VclTerm::var(tx_var)),
                field_idx: 0,
                origin: None,
            };
            let tx_to = || VclTerm::FieldProj {
                base: Box::new(VclTerm::var(tx_var)),
                field_idx: 1,
                origin: None,
            };
            let tx_amount = || VclTerm::FieldProj {
                base: Box::new(VclTerm::var(tx_var)),
                field_idx: 2,
                origin: None,
            };
            let invalid_tx = VclTerm::or_short_circuit(
                bin(VclBinOp::Le, tx_amount(), VclTerm::int_lit(0)),
                bin(VclBinOp::Eq, tx_from(), tx_to()),
                None,
            );
            let reject_step = || VclTerm::StepReturn {
                ret_ty: raw_ret_ty.clone(),
                state_ty: ledger_ty.clone(),
                value: Box::new(VclTerm::TupleLit {
                    items: vec![status_rejected(), rollback_ledger.clone()],
                    origin: None,
                }),
                origin: None,
            };
            let updated_ledger = VclTerm::Container {
                op: VclContainerOp::MapSet {
                    map: Box::new(VclTerm::Container {
                        op: VclContainerOp::MapSet {
                            map: Box::new(VclTerm::var(cur_var)),
                            key: Box::new(tx_from()),
                            val: Box::new(bin(VclBinOp::Sub, VclTerm::var(VarId(90)), tx_amount())),
                        },
                        origin: None,
                    }),
                    key: Box::new(tx_to()),
                    val: Box::new(bin(VclBinOp::Add, VclTerm::var(VarId(91)), tx_amount())),
                },
                origin: None,
            };
            VclTerm::If {
                cond: Box::new(invalid_tx),
                then_branch: Box::new(reject_step()),
                else_branch: Box::new(VclTerm::Match {
                    scrutinee: Box::new(VclTerm::TupleLit {
                        items: vec![
                            VclTerm::Container {
                                op: VclContainerOp::MapGet {
                                    map: Box::new(VclTerm::var(cur_var)),
                                    key: Box::new(tx_from()),
                                },
                                origin: None,
                            },
                            VclTerm::Container {
                                op: VclContainerOp::MapGet {
                                    map: Box::new(VclTerm::var(cur_var)),
                                    key: Box::new(tx_to()),
                                },
                                origin: None,
                            },
                        ],
                        origin: None,
                    }),
                    arms: vec![
                        VclMatchArm {
                            pattern: VclPattern::Tuple(vec![
                                VclPattern::OptionSome(Box::new(VclPattern::Bind(VarId(90)))),
                                VclPattern::OptionSome(Box::new(VclPattern::Bind(VarId(91)))),
                            ]),
                            guard: None,
                            body: VclTerm::StepContinue {
                                ret_ty: raw_ret_ty.clone(),
                                state_ty: ledger_ty.clone(),
                                state: Box::new(updated_ledger),
                                origin: None,
                            },
                        },
                        VclMatchArm {
                            pattern: VclPattern::Wildcard,
                            guard: None,
                            body: reject_step(),
                        },
                    ],
                    origin: None,
                }),
                origin: None,
            }
        };

        // DefId(0): step_ok(orig_ledger, cur_ledger, tx) -> Step<(Status, Ledger), Ledger>
        let step_ok_def = VclDef {
            id: DefId(0),
            name: "batch_ok$step".to_string(),
            version: None,
            params: vec![
                (VarId(0), "orig_ledger".to_string(), ledger_ty.clone()),
                (VarId(1), "cur_ledger".to_string(), ledger_ty.clone()),
                (VarId(2), "tx".to_string(), transfer_ty.clone()),
            ],
            ret_ty: step_ty.clone(),
            requires: None,
            body: make_tx_step_body(VarId(1), VarId(2), VclTerm::var(VarId(0))),
            origin: None,
        };

        // DefId(1): batch_ok(ledger, txs) -> (Status, Ledger)
        let batch_ok_def = VclDef {
            id: DefId(1),
            name: "batch_ok".to_string(),
            version: Some("v1".to_string()),
            params: vec![
                (VarId(10), "ledger".to_string(), ledger_ty.clone()),
                (VarId(11), "txs".to_string(), tx_list_ty.clone()),
            ],
            ret_ty: raw_ret_ty.clone(),
            requires: None,
            body: VclTerm::Match {
                scrutinee: Box::new(VclTerm::FoldUntil {
                    coll: Box::new(VclTerm::var(VarId(11))),
                    init: Box::new(VclTerm::var(VarId(10))),
                    step_def: DefId(0),
                    env_args: vec![VclTerm::var(VarId(10))],
                    origin: None,
                }),
                arms: vec![
                    VclMatchArm {
                        pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(VarId(12)))),
                        guard: None,
                        body: VclTerm::var(VarId(12)),
                    },
                    VclMatchArm {
                        pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(VarId(13)))),
                        guard: None,
                        body: VclTerm::TupleLit {
                            items: vec![status_committed(), VclTerm::var(VarId(13))],
                            origin: None,
                        },
                    },
                ],
                origin: None,
            },
            origin: None,
        };

        // DefId(2): step_dirty(cur_ledger, tx) -> Step<(Status, Ledger), Ledger> (forgets rollback!)
        let step_dirty_def = VclDef {
            id: DefId(2),
            name: "batch_dirty$step".to_string(),
            version: None,
            params: vec![
                (VarId(20), "cur_ledger".to_string(), ledger_ty.clone()),
                (VarId(21), "tx".to_string(), transfer_ty.clone()),
            ],
            ret_ty: step_ty,
            requires: None,
            body: make_tx_step_body(VarId(20), VarId(21), VclTerm::var(VarId(20))),
            origin: None,
        };

        // DefId(3): batch_dirty(ledger, txs) -> (Status, Ledger)
        let batch_dirty_def = VclDef {
            id: DefId(3),
            name: "batch_dirty".to_string(),
            version: Some("v1".to_string()),
            params: vec![
                (VarId(30), "ledger".to_string(), ledger_ty.clone()),
                (VarId(31), "txs".to_string(), tx_list_ty.clone()),
            ],
            ret_ty: raw_ret_ty.clone(),
            requires: None,
            body: VclTerm::Match {
                scrutinee: Box::new(VclTerm::FoldUntil {
                    coll: Box::new(VclTerm::var(VarId(31))),
                    init: Box::new(VclTerm::var(VarId(30))),
                    step_def: DefId(2),
                    env_args: vec![],
                    origin: None,
                }),
                arms: vec![
                    VclMatchArm {
                        pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(VarId(32)))),
                        guard: None,
                        body: VclTerm::var(VarId(32)),
                    },
                    VclMatchArm {
                        pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(VarId(33)))),
                        guard: None,
                        body: VclTerm::TupleLit {
                            items: vec![status_committed(), VclTerm::var(VarId(33))],
                            origin: None,
                        },
                    },
                ],
                origin: None,
            },
            origin: None,
        };

        // DefId(4): via_adapter_ok(ledger_old, txs, z: (Status, Ledger)) -> Bool
        // Rejected branch enforces auto-synthesized `ledger_after == ledger_before`.
        let via_adapter_ok_def = VclDef {
            id: DefId(4),
            name: "via_adapter_ok".to_string(),
            version: None,
            params: vec![
                (VarId(40), "ledger_old".to_string(), ledger_ty.clone()),
                (VarId(41), "txs".to_string(), tx_list_ty.clone()),
                (VarId(42), "z".to_string(), raw_ret_ty.clone()),
            ],
            ret_ty: VclType::Bool,
            requires: None,
            body: VclTerm::Match {
                scrutinee: Box::new(VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::var(VarId(42))),
                    index: 0,
                    origin: None,
                }),
                arms: vec![
                    VclMatchArm {
                        pattern: VclPattern::EnumVariant {
                            enum_id: status_id,
                            variant_idx: 0,
                            payload: None,
                        },
                        guard: None,
                        body: VclTerm::bool_lit(true),
                    },
                    VclMatchArm {
                        pattern: VclPattern::EnumVariant {
                            enum_id: status_id,
                            variant_idx: 1,
                            payload: None,
                        },
                        guard: None,
                        body: bin(
                            VclBinOp::Eq,
                            VclTerm::TupleProj {
                                tuple: Box::new(VclTerm::var(VarId(42))),
                                index: 1,
                                origin: None,
                            },
                            VclTerm::var(VarId(40)),
                        ),
                    },
                ],
                origin: None,
            },
            origin: None,
        };

        // DefId(5): via_obs(ledger_old, txs, z: (Status, Ledger)) -> Outcome
        let via_obs_def = VclDef {
            id: DefId(5),
            name: "via_obs".to_string(),
            version: None,
            params: vec![
                (VarId(50), "ledger_old".to_string(), ledger_ty.clone()),
                (VarId(51), "txs".to_string(), tx_list_ty.clone()),
                (VarId(52), "z".to_string(), raw_ret_ty.clone()),
            ],
            ret_ty: outcome_ty.clone(),
            requires: None,
            body: VclTerm::Match {
                scrutinee: Box::new(VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::var(VarId(52))),
                    index: 0,
                    origin: None,
                }),
                arms: vec![
                    VclMatchArm {
                        pattern: VclPattern::EnumVariant {
                            enum_id: status_id,
                            variant_idx: 0,
                            payload: None,
                        },
                        guard: None,
                        body: outcome_commit(VclTerm::TupleProj {
                            tuple: Box::new(VclTerm::var(VarId(52))),
                            index: 1,
                            origin: None,
                        }),
                    },
                    VclMatchArm {
                        pattern: VclPattern::EnumVariant {
                            enum_id: status_id,
                            variant_idx: 1,
                            payload: None,
                        },
                        guard: None,
                        body: outcome_reject(),
                    },
                ],
                origin: None,
            },
            origin: None,
        };

        let make_dec_eval_def = |id: DefId, name: &str, candidate_def: DefId| VclDef {
            id,
            name: name.to_string(),
            version: Some("v1".to_string()),
            params: vec![
                (VarId(60), "ledger".to_string(), ledger_ty.clone()),
                (VarId(61), "txs".to_string(), tx_list_ty.clone()),
            ],
            ret_ty: dec_eval_ret_ty.clone(),
            requires: None,
            body: VclTerm::Let {
                var: VarId(62),
                ty: raw_ret_ty.clone(),
                val: Box::new(VclTerm::Call {
                    callee: candidate_def,
                    args: vec![VclTerm::var(VarId(60)), VclTerm::var(VarId(61))],
                    origin: None,
                }),
                body: Box::new(VclTerm::TupleLit {
                    items: vec![
                        VclTerm::Call {
                            callee: DefId(4),
                            args: vec![
                                VclTerm::var(VarId(60)),
                                VclTerm::var(VarId(61)),
                                VclTerm::var(VarId(62)),
                            ],
                            origin: None,
                        },
                        VclTerm::Call {
                            callee: DefId(5),
                            args: vec![
                                VclTerm::var(VarId(60)),
                                VclTerm::var(VarId(61)),
                                VclTerm::var(VarId(62)),
                            ],
                            origin: None,
                        },
                    ],
                    origin: None,
                }),
                origin: None,
            },
            origin: None,
        };

        // DefId(6): via_dec_eval (wrapping batch_ok)
        let via_dec_eval_def = make_dec_eval_def(DefId(6), "via_dec_eval", DefId(1));
        // DefId(7): via_dec_eval_dirty (wrapping batch_dirty)
        let via_dec_eval_dirty_def = make_dec_eval_def(DefId(7), "via_dec_eval_dirty", DefId(3));

        let env = admit_env(&VclEnv {
            source_policy_digest: None,
            structs: vec![VclStructDecl {
                id: transfer_id,
                name: "Transfer".to_string(),
                fields: vec![
                    ("from".to_string(), VclType::U64),
                    ("to".to_string(), VclType::U64),
                    ("amount".to_string(), VclType::Int),
                ],
            }],
            enums: vec![
                VclEnumDecl {
                    id: status_id,
                    name: "Status".to_string(),
                    variants: vec![
                        ("Committed".to_string(), None),
                        ("Rejected".to_string(), None),
                    ],
                },
                VclEnumDecl {
                    id: outcome_id,
                    name: "Outcome".to_string(),
                    variants: vec![
                        ("Commit".to_string(), Some(ledger_ty.clone())),
                        ("Reject".to_string(), None),
                    ],
                },
            ],
            defs: vec![
                step_ok_def,
                batch_ok_def,
                step_dirty_def,
                batch_dirty_def,
                via_adapter_ok_def,
                via_obs_def,
                via_dec_eval_def,
                via_dec_eval_dirty_def,
            ],
        })
        .expect("K1.0 state-tuple environment admits cleanly");

        // DEC-003 input: Ledger { 1: 1, 2: 0 }, [Transfer(1 -> 2, 1), Transfer(1 -> 1, 1)]
        let dec003_ledger = VclTerm::MapLit {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: vec![
                (VclTerm::u64_lit(1), VclTerm::int_lit(1)),
                (VclTerm::u64_lit(2), VclTerm::int_lit(0)),
            ],
            origin: None,
        };
        let dec003_txs = VclTerm::ListLit {
            elem_ty: transfer_ty,
            items: vec![
                VclTerm::StructLit {
                    id: transfer_id,
                    fields: vec![
                        VclTerm::u64_lit(1),
                        VclTerm::u64_lit(2),
                        VclTerm::int_lit(1),
                    ],
                    origin: None,
                },
                VclTerm::StructLit {
                    id: transfer_id,
                    fields: vec![
                        VclTerm::u64_lit(1),
                        VclTerm::u64_lit(1),
                        VclTerm::int_lit(1),
                    ],
                    origin: None,
                },
            ],
            origin: None,
        };
        let expected_rhs = VclTerm::TupleLit {
            items: vec![VclTerm::bool_lit(true), outcome_reject()],
            origin: None,
        };

        // 1. Clean rollback passes check_eval_eq against (true, Reject)
        let ok_goal = VclGoal {
            goal_id: "DEC_003::batch_ok".to_string(),
            target_def: DefId(6),
            expected_target_version: Some("v1".to_string()),
            expected_target_digest: None,
            lhs: VclTerm::Call {
                callee: DefId(6),
                args: vec![dec003_ledger.clone(), dec003_txs.clone()],
                origin: None,
            },
            rhs: expected_rhs.clone(),
        };
        let cert = check_eval_eq(&env, &ok_goal, 500).expect("batch_ok passes DEC-003");
        assert_eq!(cert.vcl_version, "vcl-k2-v2");
        assert_eq!(
            cert.canonical_value,
            VclValue::Tuple(vec![VclValue::Bool(true), outcome_reject_val.clone()])
        );

        // 2. Verify batch_dirty really leaves behind dirty ledger {1: 0, 2: 1}
        let (dirty_raw, _) = eval_closed(
            &env,
            &VclTerm::Call {
                callee: DefId(3),
                args: vec![dec003_ledger.clone(), dec003_txs.clone()],
                origin: None,
            },
            500,
        )
        .unwrap();
        let mut dirty_entries = BTreeMap::new();
        dirty_entries.insert(VclValue::U64(1), VclValue::Int(BigInt::from(0)));
        dirty_entries.insert(VclValue::U64(2), VclValue::Int(BigInt::from(1)));
        assert_eq!(
            dirty_raw,
            VclValue::Tuple(vec![
                VclValue::Enum {
                    id: status_id,
                    variant_idx: 1,
                    payload: None,
                },
                VclValue::Map {
                    key_ty: VclType::U64,
                    val_ty: VclType::Int,
                    entries: dirty_entries,
                },
            ])
        );

        // 3. Unrolled-back batch_dirty fails check_eval_eq with EvalNotEqual { (false, Reject), (true, Reject) }
        let dirty_goal = VclGoal {
            goal_id: "DEC_003::batch_dirty".to_string(),
            target_def: DefId(7),
            expected_target_version: Some("v1".to_string()),
            expected_target_digest: None,
            lhs: VclTerm::Call {
                callee: DefId(7),
                args: vec![dec003_ledger, dec003_txs],
                origin: None,
            },
            rhs: expected_rhs,
        };
        let err = check_eval_eq(&env, &dirty_goal, 500).unwrap_err();
        assert_eq!(
            err,
            KernelError::EvalNotEqual {
                goal_id: "DEC_003::batch_dirty".to_string(),
                lhs_value: Box::new(VclValue::Tuple(vec![
                    VclValue::Bool(false),
                    outcome_reject_val.clone(),
                ])),
                rhs_value: Box::new(VclValue::Tuple(vec![
                    VclValue::Bool(true),
                    outcome_reject_val,
                ])),
            }
        );
    }

    #[test]
    fn list_cons_semantics_pretty_serde_and_admit() {
        use std::collections::BTreeMap;

        let list_int_ty = VclType::List(Box::new(VclType::Int));
        let cons_def = VclDef {
            id: DefId(0),
            name: "prepend".to_string(),
            version: None,
            params: vec![
                (VarId(0), "h".to_string(), VclType::Int),
                (VarId(1), "t".to_string(), list_int_ty.clone()),
            ],
            ret_ty: list_int_ty.clone(),
            requires: None,
            body: VclTerm::list_cons(VclTerm::var(VarId(0)), VclTerm::var(VarId(1))),
            origin: None,
        };
        let raw_env = VclEnv {
            defs: vec![cons_def],
            ..Default::default()
        };
        let env = admit_env(&raw_env).expect("ListCons def admits cleanly");

        let mut var_names = BTreeMap::new();
        var_names.insert(VarId(0), "h".to_string());
        var_names.insert(VarId(1), "t".to_string());
        let cons_term = VclTerm::list_cons(VclTerm::var(VarId(0)), VclTerm::var(VarId(1)));
        assert_eq!(format_term(&cons_term, &raw_env, &var_names), "cons(h, t)");

        let json = serde_json::to_string(&cons_term).expect("serialize ListCons");
        let back: VclTerm = serde_json::from_str(&json).expect("deserialize ListCons");
        assert_eq!(back, cons_term);

        let (val, _) = eval_closed(
            &env,
            &VclTerm::Call {
                callee: DefId(0),
                args: vec![
                    VclTerm::int_lit(1),
                    VclTerm::ListLit {
                        elem_ty: VclType::Int,
                        items: vec![VclTerm::int_lit(2), VclTerm::int_lit(3)],
                        origin: None,
                    },
                ],
                origin: None,
            },
            100,
        )
        .unwrap();
        assert_eq!(
            val,
            VclValue::List {
                elem_ty: VclType::Int,
                items: vec![
                    VclValue::Int(BigInt::from(1)),
                    VclValue::Int(BigInt::from(2)),
                    VclValue::Int(BigInt::from(3)),
                ],
            }
        );

        // Type mismatch: head does not match tail element type
        let bad_head = VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "bad_head".to_string(),
                version: None,
                params: vec![(VarId(0), "t".to_string(), list_int_ty.clone())],
                ret_ty: list_int_ty.clone(),
                requires: None,
                body: VclTerm::list_cons(VclTerm::bool_lit(true), VclTerm::var(VarId(0))),
                origin: None,
            }],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&bad_head).unwrap_err(),
            KernelError::TypeMismatch { .. }
        ));

        // Domain check recurses into head & tail
        let bad_div = VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "cons_div".to_string(),
                version: None,
                params: vec![
                    (VarId(0), "d".to_string(), VclType::Int),
                    (VarId(1), "t".to_string(), list_int_ty.clone()),
                ],
                ret_ty: list_int_ty,
                requires: None,
                body: VclTerm::list_cons(
                    bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::var(VarId(0))),
                    VclTerm::var(VarId(1)),
                ),
                origin: None,
            }],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&bad_div).unwrap_err(),
            KernelError::UnresolvedDomainCheck { op: "div", .. }
        ));
    }

    #[test]
    fn k1_1_abs_ok_universal_nonneg_proof() {
        let x_var = VarId(0);
        let x = || VclTerm::var(x_var);
        let neg_x = || VclTerm::Unary {
            op: VclUnaryOp::Neg,
            expr: Box::new(x()),
            origin: None,
        };
        let cond_lt = || bin(VclBinOp::Lt, x(), VclTerm::int_lit(0));

        let abs_def = VclDef {
            id: DefId(0),
            name: "abs_ok".to_string(),
            version: Some("v1".to_string()),
            params: vec![(x_var, "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::If {
                cond: Box::new(cond_lt()),
                then_branch: Box::new(neg_x()),
                else_branch: Box::new(x()),
                origin: None,
            },
            origin: None,
        };
        let env = admit_env(&VclEnv {
            defs: vec![abs_def],
            ..Default::default()
        })
        .unwrap();

        let abs_call = || VclTerm::Call {
            callee: DefId(0),
            args: vec![x()],
            origin: None,
        };
        let goal = VclProp::BoolTrue(bin(VclBinOp::Ge, abs_call(), VclTerm::int_lit(0)));

        // Cut h_unfold: abs_ok(x) == if x < 0 then -x else x
        // CaseSplit on x < 0:
        //   true (h_lt): rewrite h_unfold -> if true then -x else x; StepReduce(IfTrue) -> -x;
        //                Trans -> abs_ok(x) == -x; LinearArith(h_val: 1, h_lt: 1) -> abs_ok(x) >= 0
        //   false (h_ge): rewrite h_unfold -> if false then -x else x; StepReduce(IfFalse) -> x;
        //                 Trans -> abs_ok(x) == x; LinearArith(h_val: 1, h_ge: 1) -> abs_ok(x) >= 0
        let if_true_term = VclTerm::If {
            cond: Box::new(VclTerm::bool_lit(true)),
            then_branch: Box::new(neg_x()),
            else_branch: Box::new(x()),
            origin: None,
        };
        let if_false_term = VclTerm::If {
            cond: Box::new(VclTerm::bool_lit(false)),
            then_branch: Box::new(neg_x()),
            else_branch: Box::new(x()),
            origin: None,
        };

        let then_branch = ProofStep::Cut {
            name: "h_val".to_string(),
            prop: VclProp::Eq(abs_call(), neg_x()),
            proof: Box::new(ProofStep::Trans(
                Box::new(ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::Assume("h_lt".to_string())),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(ProofStep::Assume("h_unfold".to_string())),
                    result_prop: VclProp::Eq(abs_call(), if_true_term.clone()),
                }),
                Box::new(ProofStep::StepReduce {
                    from: if_true_term,
                    to: neg_x(),
                    rule: ReduceRule::IfTrue,
                }),
            )),
            cont: Box::new(ProofStep::LinearArith {
                goal: goal.clone(),
                hyps: vec![
                    ("h_val".to_string(), BigInt::from(1)),
                    ("h_lt".to_string(), BigInt::from(1)),
                ],
            }),
        };

        let else_branch = ProofStep::Cut {
            name: "h_val".to_string(),
            prop: VclProp::Eq(abs_call(), x()),
            proof: Box::new(ProofStep::Trans(
                Box::new(ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::Assume("h_ge".to_string())),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(ProofStep::Assume("h_unfold".to_string())),
                    result_prop: VclProp::Eq(abs_call(), if_false_term.clone()),
                }),
                Box::new(ProofStep::StepReduce {
                    from: if_false_term,
                    to: x(),
                    rule: ReduceRule::IfFalse,
                }),
            )),
            cont: Box::new(ProofStep::LinearArith {
                goal: goal.clone(),
                hyps: vec![
                    ("h_val".to_string(), BigInt::from(1)),
                    ("h_ge".to_string(), BigInt::from(1)),
                ],
            }),
        };

        let full_proof = ProofStep::ForallIntro {
            var: x_var,
            ty: VclType::Int,
            body: Box::new(ProofStep::Cut {
                name: "h_unfold".to_string(),
                prop: VclProp::Eq(
                    abs_call(),
                    VclTerm::If {
                        cond: Box::new(cond_lt()),
                        then_branch: Box::new(neg_x()),
                        else_branch: Box::new(x()),
                        origin: None,
                    },
                ),
                proof: Box::new(ProofStep::DefUnfold {
                    callee: DefId(0),
                    args: vec![x()],
                    precond_proofs: vec![],
                }),
                cont: Box::new(ProofStep::CaseSplit {
                    cond: cond_lt(),
                    true_hyp: "h_lt".to_string(),
                    then_proof: Box::new(then_branch),
                    false_hyp: "h_ge".to_string(),
                    else_proof: Box::new(else_branch),
                }),
            }),
        };

        let proof_mod = ProofModule {
            module_name: "abs_nonneg".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "abs_ok::nonneg".to_string(),
                target_def: DefId(0),
                expected_target_digest: Some(env.get(DefId(0)).unwrap().digest.clone()),
                params: vec![],
                statement: VclProp::Forall {
                    var: x_var,
                    ty: VclType::Int,
                    body: Box::new(goal),
                },
                proof: full_proof,
            }],
        };

        let certs = check_proof(&env, &proof_mod, 1000).expect("abs_ok proof must verify");
        assert_eq!(certs.len(), 1);
        let cert = &certs[0];
        assert_eq!(cert.vcl_version, "vcl-k2-v2");
        assert_eq!(cert.theorem_id, "abs_ok::nonneg");
        assert_eq!(cert.target_def, DefId(0));
        assert_eq!(cert.target_name, "abs_ok");
        assert_eq!(cert.target_version.as_deref(), Some("v1"));
        assert_eq!(cert.target_digest, env.get(DefId(0)).unwrap().digest);
        assert_eq!(cert.env_digest, env.env_digest());
        assert_eq!(cert.scope, "UniversalProved");
        assert!(cert.rules_used.iter().any(|r| r == "DefUnfold"));
        assert!(cert.rules_used.iter().any(|r| r == "CaseSplit"));
        assert!(cert.rules_used.iter().any(|r| r == "LinearArith"));
    }

    #[test]
    fn k1_1_list_sum_concat_inductive_proof() {
        let list_int_ty = VclType::List(Box::new(VclType::Int));
        let sum_def = VclDef {
            id: DefId(0),
            name: "sum_list".to_string(),
            version: None,
            params: vec![(VarId(0), "xs".to_string(), list_int_ty.clone())],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Container {
                op: VclContainerOp::ListSumInt {
                    list: Box::new(VclTerm::var(VarId(0))),
                },
                origin: None,
            },
            origin: None,
        };
        let env = admit_env(&VclEnv {
            defs: vec![sum_def],
            ..Default::default()
        })
        .unwrap();

        let list_sum = |t: VclTerm| VclTerm::Container {
            op: VclContainerOp::ListSumInt { list: Box::new(t) },
            origin: None,
        };
        let list_concat = |a: VclTerm, b: VclTerm| VclTerm::Container {
            op: VclContainerOp::ListConcat {
                lhs: Box::new(a),
                rhs: Box::new(b),
            },
            origin: None,
        };
        let nil = || VclTerm::ListLit {
            elem_ty: VclType::Int,
            items: vec![],
            origin: None,
        };

        let xs_var = VarId(10);
        let ys_var = VarId(11);
        let h_var = VarId(12);
        let t_var = VarId(13);
        let hole_var = VarId(99);

        // Predicate P(xs): list_sum(xs ++ ys) == list_sum(xs) + list_sum(ys)
        let pred = VclProp::Eq(
            list_sum(list_concat(VclTerm::var(xs_var), VclTerm::var(ys_var))),
            bin(
                VclBinOp::Add,
                list_sum(VclTerm::var(xs_var)),
                list_sum(VclTerm::var(ys_var)),
            ),
        );

        // Base case: list_sum([] ++ ys) == list_sum([]) + list_sum(ys)
        let base_lhs_red = ProofStep::Cong {
            template: list_sum(VclTerm::var(hole_var)),
            holes: vec![(
                hole_var,
                ProofStep::StepReduce {
                    from: list_concat(nil(), VclTerm::var(ys_var)),
                    to: VclTerm::var(ys_var),
                    rule: ReduceRule::ListConcatNil,
                },
            )],
        };
        let base_nil_sum = ProofStep::StepReduce {
            from: list_sum(nil()),
            to: VclTerm::int_lit(0),
            rule: ReduceRule::ListSumNil,
        };
        let base_goal = VclProp::Eq(
            list_sum(list_concat(nil(), VclTerm::var(ys_var))),
            bin(
                VclBinOp::Add,
                list_sum(nil()),
                list_sum(VclTerm::var(ys_var)),
            ),
        );
        let base_proof = ProofStep::Cut {
            name: "e1".to_string(),
            prop: VclProp::Eq(
                list_sum(list_concat(nil(), VclTerm::var(ys_var))),
                list_sum(VclTerm::var(ys_var)),
            ),
            proof: Box::new(base_lhs_red),
            cont: Box::new(ProofStep::Cut {
                name: "e2".to_string(),
                prop: VclProp::Eq(list_sum(nil()), VclTerm::int_lit(0)),
                proof: Box::new(base_nil_sum),
                cont: Box::new(ProofStep::LinearArith {
                    goal: base_goal,
                    hyps: vec![
                        ("e1".to_string(), BigInt::from(1)),
                        ("e2".to_string(), BigInt::from(-1)),
                    ],
                }),
            }),
        };

        // Step case: cons(h, t)
        let cons_ht = VclTerm::list_cons(VclTerm::var(h_var), VclTerm::var(t_var));
        let cons_h_tys = VclTerm::list_cons(
            VclTerm::var(h_var),
            list_concat(VclTerm::var(t_var), VclTerm::var(ys_var)),
        );
        let step_lhs_eq = ProofStep::Trans(
            Box::new(ProofStep::Cong {
                template: list_sum(VclTerm::var(hole_var)),
                holes: vec![(
                    hole_var,
                    ProofStep::StepReduce {
                        from: list_concat(cons_ht.clone(), VclTerm::var(ys_var)),
                        to: cons_h_tys.clone(),
                        rule: ReduceRule::ListConcatCons,
                    },
                )],
            }),
            Box::new(ProofStep::StepReduce {
                from: list_sum(cons_h_tys),
                to: bin(
                    VclBinOp::Add,
                    VclTerm::var(h_var),
                    list_sum(list_concat(VclTerm::var(t_var), VclTerm::var(ys_var))),
                ),
                rule: ReduceRule::ListSumCons,
            }),
        );
        let step_rhs_eq = ProofStep::StepReduce {
            from: list_sum(cons_ht.clone()),
            to: bin(
                VclBinOp::Add,
                VclTerm::var(h_var),
                list_sum(VclTerm::var(t_var)),
            ),
            rule: ReduceRule::ListSumCons,
        };
        let step_goal = VclProp::Eq(
            list_sum(list_concat(cons_ht.clone(), VclTerm::var(ys_var))),
            bin(
                VclBinOp::Add,
                list_sum(cons_ht.clone()),
                list_sum(VclTerm::var(ys_var)),
            ),
        );
        let step_proof = ProofStep::Cut {
            name: "s_lhs".to_string(),
            prop: VclProp::Eq(
                list_sum(list_concat(cons_ht.clone(), VclTerm::var(ys_var))),
                bin(
                    VclBinOp::Add,
                    VclTerm::var(h_var),
                    list_sum(list_concat(VclTerm::var(t_var), VclTerm::var(ys_var))),
                ),
            ),
            proof: Box::new(step_lhs_eq),
            cont: Box::new(ProofStep::Cut {
                name: "s_rhs".to_string(),
                prop: VclProp::Eq(
                    list_sum(cons_ht),
                    bin(
                        VclBinOp::Add,
                        VclTerm::var(h_var),
                        list_sum(VclTerm::var(t_var)),
                    ),
                ),
                proof: Box::new(step_rhs_eq),
                cont: Box::new(ProofStep::LinearArith {
                    goal: step_goal,
                    hyps: vec![
                        ("s_lhs".to_string(), BigInt::from(1)),
                        ("s_rhs".to_string(), BigInt::from(-1)),
                        ("ih".to_string(), BigInt::from(1)),
                    ],
                }),
            }),
        };

        let induct_proof = ProofStep::ForallIntro {
            var: ys_var,
            ty: list_int_ty.clone(),
            body: Box::new(ProofStep::ListInduct {
                var: xs_var,
                elem_ty: VclType::Int,
                predicate: pred.clone(),
                base: Box::new(base_proof),
                head_var: h_var,
                tail_var: t_var,
                ih_name: "ih".to_string(),
                step: Box::new(step_proof),
            }),
        };

        let proof_mod = ProofModule {
            module_name: "list_sum_concat".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "sum_list::concat_additive".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![],
                statement: VclProp::Forall {
                    var: ys_var,
                    ty: list_int_ty.clone(),
                    body: Box::new(VclProp::Forall {
                        var: xs_var,
                        ty: list_int_ty,
                        body: Box::new(pred),
                    }),
                },
                proof: induct_proof,
            }],
        };

        let certs = check_proof(&env, &proof_mod, 1000).expect("list_sum_concat proof verifies");
        assert_eq!(certs.len(), 1);
        assert_eq!(certs[0].scope, "UniversalProved");
        assert!(certs[0].rules_used.iter().any(|r| r == "ListInduct"));
        assert!(certs[0].rules_used.iter().any(|r| r == "LinearArith"));
    }

    #[test]
    fn k1_1_map_induct_linearity_and_kronecker_proof() {
        let map_ty = VclType::Map(Box::new(VclType::U64), Box::new(VclType::Int));
        let empty_map = || VclTerm::MapLit {
            key_ty: VclType::U64,
            val_ty: VclType::Int,
            entries: vec![],
            origin: None,
        };
        let nil_int = || VclTerm::ListLit {
            elem_ty: VclType::Int,
            items: vec![],
            origin: None,
        };
        let map_contains = |m: VclTerm, k: VclTerm| VclTerm::Container {
            op: VclContainerOp::MapContains {
                map: Box::new(m),
                key: Box::new(k),
            },
            origin: None,
        };
        let map_set = |m: VclTerm, k: VclTerm, v: VclTerm| VclTerm::Container {
            op: VclContainerOp::MapSet {
                map: Box::new(m),
                key: Box::new(k),
                val: Box::new(v),
            },
            origin: None,
        };
        let map_values = |m: VclTerm| VclTerm::Container {
            op: VclContainerOp::MapValues { map: Box::new(m) },
            origin: None,
        };
        let list_sum = |l: VclTerm| VclTerm::Container {
            op: VclContainerOp::ListSumInt { list: Box::new(l) },
            origin: None,
        };
        let map_sum = |m: VclTerm| list_sum(map_values(m));
        let map_mv = |m: VclTerm, def: DefId, env_args: Vec<VclTerm>| VclTerm::MapMapValues {
            map: Box::new(m),
            map_def: def,
            env_args,
            origin: None,
        };

        // Program definitions:
        // DefId(0): in_fn(a: Int, k: u64, v: Int) -> Int := a
        // DefId(1): out_fn(a: Int, k: u64, v: Int) -> Int := 2 * a
        // DefId(2): delta(a: Int, k: u64, v: Int) -> Int := v + in_fn(a, k, v) - out_fn(a, k, v)
        let in_fn = VclDef {
            id: DefId(0),
            name: "in_fn".to_string(),
            version: None,
            params: vec![
                (VarId(0), "a".to_string(), VclType::Int),
                (VarId(1), "k".to_string(), VclType::U64),
                (VarId(2), "v".to_string(), VclType::Int),
            ],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::var(VarId(0)),
            origin: None,
        };
        let out_fn = VclDef {
            id: DefId(1),
            name: "out_fn".to_string(),
            version: None,
            params: vec![
                (VarId(0), "a".to_string(), VclType::Int),
                (VarId(1), "k".to_string(), VclType::U64),
                (VarId(2), "v".to_string(), VclType::Int),
            ],
            ret_ty: VclType::Int,
            requires: None,
            body: bin(VclBinOp::Mul, VclTerm::int_lit(2), VclTerm::var(VarId(0))),
            origin: None,
        };
        let delta_fn = VclDef {
            id: DefId(2),
            name: "delta_fn".to_string(),
            version: None,
            params: vec![
                (VarId(0), "a".to_string(), VclType::Int),
                (VarId(1), "k".to_string(), VclType::U64),
                (VarId(2), "v".to_string(), VclType::Int),
            ],
            ret_ty: VclType::Int,
            requires: None,
            body: bin(
                VclBinOp::Sub,
                bin(
                    VclBinOp::Add,
                    VclTerm::var(VarId(2)),
                    VclTerm::Call {
                        callee: DefId(0),
                        args: vec![
                            VclTerm::var(VarId(0)),
                            VclTerm::var(VarId(1)),
                            VclTerm::var(VarId(2)),
                        ],
                        origin: None,
                    },
                ),
                VclTerm::Call {
                    callee: DefId(1),
                    args: vec![
                        VclTerm::var(VarId(0)),
                        VclTerm::var(VarId(1)),
                        VclTerm::var(VarId(2)),
                    ],
                    origin: None,
                },
            ),
            origin: None,
        };
        let env = admit_env(&VclEnv {
            defs: vec![in_fn, out_fn, delta_fn],
            ..Default::default()
        })
        .unwrap();

        // Proof-only helper def (conservative definitional extension!):
        // DefId(100): indicator(target: u64, amt: Int, k: u64, _v: Int) -> Int := if k == target then amt else 0
        let indicator_def = VclDef {
            id: DefId(100),
            name: "indicator".to_string(),
            version: None,
            params: vec![
                (VarId(0), "target".to_string(), VclType::U64),
                (VarId(1), "amt".to_string(), VclType::Int),
                (VarId(2), "k".to_string(), VclType::U64),
                (VarId(3), "v".to_string(), VclType::Int),
            ],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::If {
                cond: Box::new(bin(
                    VclBinOp::Eq,
                    VclTerm::var(VarId(2)),
                    VclTerm::var(VarId(0)),
                )),
                then_branch: Box::new(VclTerm::var(VarId(1))),
                else_branch: Box::new(VclTerm::int_lit(0)),
                origin: None,
            },
            origin: None,
        };

        let hole_m = VarId(900);
        let hole_l = VarId(901);

        // Helper builder: proves `list_sum(map_values(Map{})) == 0`
        let prove_empty_map_sum_zero = || -> ProofStep {
            ProofStep::Trans(
                Box::new(ProofStep::Cong {
                    template: list_sum(VclTerm::var(hole_l)),
                    holes: vec![(
                        hole_l,
                        ProofStep::StepReduce {
                            from: map_values(empty_map()),
                            to: nil_int(),
                            rule: ReduceRule::MapValuesEmpty,
                        },
                    )],
                }),
                Box::new(ProofStep::StepReduce {
                    from: list_sum(nil_int()),
                    to: VclTerm::int_lit(0),
                    rule: ReduceRule::ListSumNil,
                }),
            )
        };

        // Helper builder: proves `list_sum(map_values(map_map_values(Map{}, def, env_args))) == 0`
        let prove_empty_mv_sum_zero = |def: DefId, env_args: Vec<VclTerm>| -> ProofStep {
            ProofStep::Trans(
                Box::new(ProofStep::Cong {
                    template: map_sum(VclTerm::var(hole_m)),
                    holes: vec![(
                        hole_m,
                        ProofStep::StepReduce {
                            from: map_mv(empty_map(), def, env_args),
                            to: empty_map(),
                            rule: ReduceRule::MapMapValuesEmpty,
                        },
                    )],
                }),
                Box::new(prove_empty_map_sum_zero()),
            )
        };

        // Helper builder: given `fresh_name: map_contains(rest, k) == false` in Γ,
        // proves `map_sum(map_mv(map_set(rest, k, v), def, env_args)) == def(env_args..., k, v) + map_sum(map_mv(rest, def, env_args))`
        // using Rules M2, M3, M1!
        let prove_mv_insert_sum = |rest: VclTerm,
                                   k: VclTerm,
                                   v: VclTerm,
                                   def: DefId,
                                   env_args: Vec<VclTerm>,
                                   fresh_name: &str,
                                   fresh_mv_name: &str|
         -> ProofStep {
            let mv_rest = map_mv(rest.clone(), def, env_args.clone());
            let mut call_args = env_args.clone();
            call_args.push(k.clone());
            call_args.push(v.clone());
            let f_kv = VclTerm::Call {
                callee: def,
                args: call_args,
                origin: None,
            };
            let inserted_mv = map_set(mv_rest.clone(), k.clone(), f_kv.clone());
            let m2_step = ProofStep::Cong {
                template: map_sum(VclTerm::var(hole_m)),
                holes: vec![(
                    hole_m,
                    ProofStep::StepReduce {
                        from: map_mv(map_set(rest.clone(), k.clone(), v), def, env_args),
                        to: inserted_mv.clone(),
                        rule: ReduceRule::MapMapValuesInsert,
                    },
                )],
            };
            let fresh_mv_prop = VclProp::Eq(
                map_contains(mv_rest.clone(), k.clone()),
                VclTerm::bool_lit(false),
            );
            let fresh_mv_proof = ProofStep::Trans(
                Box::new(ProofStep::StepReduce {
                    from: map_contains(mv_rest.clone(), k.clone()),
                    to: map_contains(rest, k),
                    rule: ReduceRule::MapContainsMapValues,
                }),
                Box::new(ProofStep::Assume(fresh_name.to_string())),
            );
            let m1_step = ProofStep::StepReduce {
                from: map_sum(inserted_mv),
                to: bin(VclBinOp::Add, f_kv, map_sum(mv_rest)),
                rule: ReduceRule::MapSumInsertFresh {
                    fresh_hyp: fresh_mv_name.to_string(),
                },
            };
            ProofStep::Cut {
                name: fresh_mv_name.to_string(),
                prop: fresh_mv_prop,
                proof: Box::new(fresh_mv_proof),
                cont: Box::new(ProofStep::Trans(Box::new(m2_step), Box::new(m1_step))),
            }
        };

        // ---------------------------------------------------------------------
        // Theorem 1: Map-sum linearity
        // ---------------------------------------------------------------------
        let a_var = VarId(10);
        let m_var = VarId(11);
        let rest_var = VarId(12);
        let k_var = VarId(13);
        let v_var = VarId(14);

        let lin_pred = |m: VclTerm| {
            let a = VclTerm::var(a_var);
            VclProp::Eq(
                map_sum(map_mv(m.clone(), DefId(2), vec![a.clone()])),
                bin(
                    VclBinOp::Sub,
                    bin(
                        VclBinOp::Add,
                        map_sum(m.clone()),
                        map_sum(map_mv(m.clone(), DefId(0), vec![a.clone()])),
                    ),
                    map_sum(map_mv(m, DefId(1), vec![a])),
                ),
            )
        };

        let lin_base = ProofStep::Cut {
            name: "b_delta".to_string(),
            prop: VclProp::Eq(
                map_sum(map_mv(empty_map(), DefId(2), vec![VclTerm::var(a_var)])),
                VclTerm::int_lit(0),
            ),
            proof: Box::new(prove_empty_mv_sum_zero(DefId(2), vec![VclTerm::var(a_var)])),
            cont: Box::new(ProofStep::Cut {
                name: "b_base".to_string(),
                prop: VclProp::Eq(map_sum(empty_map()), VclTerm::int_lit(0)),
                proof: Box::new(prove_empty_map_sum_zero()),
                cont: Box::new(ProofStep::Cut {
                    name: "b_in".to_string(),
                    prop: VclProp::Eq(
                        map_sum(map_mv(empty_map(), DefId(0), vec![VclTerm::var(a_var)])),
                        VclTerm::int_lit(0),
                    ),
                    proof: Box::new(prove_empty_mv_sum_zero(DefId(0), vec![VclTerm::var(a_var)])),
                    cont: Box::new(ProofStep::Cut {
                        name: "b_out".to_string(),
                        prop: VclProp::Eq(
                            map_sum(map_mv(empty_map(), DefId(1), vec![VclTerm::var(a_var)])),
                            VclTerm::int_lit(0),
                        ),
                        proof: Box::new(prove_empty_mv_sum_zero(
                            DefId(1),
                            vec![VclTerm::var(a_var)],
                        )),
                        cont: Box::new(ProofStep::LinearArith {
                            goal: lin_pred(empty_map()),
                            hyps: vec![
                                ("b_delta".to_string(), BigInt::from(1)),
                                ("b_base".to_string(), BigInt::from(-1)),
                                ("b_in".to_string(), BigInt::from(-1)),
                                ("b_out".to_string(), BigInt::from(1)),
                            ],
                        }),
                    }),
                }),
            }),
        };

        let rest_t = VclTerm::var(rest_var);
        let k_t = VclTerm::var(k_var);
        let v_t = VclTerm::var(v_var);
        let a_t = VclTerm::var(a_var);
        let inserted_t = map_set(rest_t.clone(), k_t.clone(), v_t.clone());
        let call_args = vec![a_t.clone(), k_t.clone(), v_t.clone()];

        let lin_step = ProofStep::Cut {
            name: "s_delta".to_string(),
            prop: VclProp::Eq(
                map_sum(map_mv(inserted_t.clone(), DefId(2), vec![a_t.clone()])),
                bin(
                    VclBinOp::Add,
                    VclTerm::Call {
                        callee: DefId(2),
                        args: call_args.clone(),
                        origin: None,
                    },
                    map_sum(map_mv(rest_t.clone(), DefId(2), vec![a_t.clone()])),
                ),
            ),
            proof: Box::new(prove_mv_insert_sum(
                rest_t.clone(),
                k_t.clone(),
                v_t.clone(),
                DefId(2),
                vec![a_t.clone()],
                "fresh",
                "fresh_delta",
            )),
            cont: Box::new(ProofStep::Cut {
                name: "s_delta_def".to_string(),
                prop: VclProp::Eq(
                    VclTerm::Call {
                        callee: DefId(2),
                        args: call_args.clone(),
                        origin: None,
                    },
                    bin(
                        VclBinOp::Sub,
                        bin(
                            VclBinOp::Add,
                            v_t.clone(),
                            VclTerm::Call {
                                callee: DefId(0),
                                args: call_args.clone(),
                                origin: None,
                            },
                        ),
                        VclTerm::Call {
                            callee: DefId(1),
                            args: call_args.clone(),
                            origin: None,
                        },
                    ),
                ),
                proof: Box::new(ProofStep::DefUnfold {
                    callee: DefId(2),
                    args: call_args.clone(),
                    precond_proofs: vec![],
                }),
                cont: Box::new(ProofStep::Cut {
                    name: "s_base".to_string(),
                    prop: VclProp::Eq(
                        map_sum(inserted_t.clone()),
                        bin(VclBinOp::Add, v_t.clone(), map_sum(rest_t.clone())),
                    ),
                    proof: Box::new(ProofStep::StepReduce {
                        from: map_sum(inserted_t.clone()),
                        to: bin(VclBinOp::Add, v_t.clone(), map_sum(rest_t.clone())),
                        rule: ReduceRule::MapSumInsertFresh {
                            fresh_hyp: "fresh".to_string(),
                        },
                    }),
                    cont: Box::new(ProofStep::Cut {
                        name: "s_in".to_string(),
                        prop: VclProp::Eq(
                            map_sum(map_mv(inserted_t.clone(), DefId(0), vec![a_t.clone()])),
                            bin(
                                VclBinOp::Add,
                                VclTerm::Call {
                                    callee: DefId(0),
                                    args: call_args.clone(),
                                    origin: None,
                                },
                                map_sum(map_mv(rest_t.clone(), DefId(0), vec![a_t.clone()])),
                            ),
                        ),
                        proof: Box::new(prove_mv_insert_sum(
                            rest_t.clone(),
                            k_t.clone(),
                            v_t.clone(),
                            DefId(0),
                            vec![a_t.clone()],
                            "fresh",
                            "fresh_in",
                        )),
                        cont: Box::new(ProofStep::Cut {
                            name: "s_out".to_string(),
                            prop: VclProp::Eq(
                                map_sum(map_mv(inserted_t.clone(), DefId(1), vec![a_t.clone()])),
                                bin(
                                    VclBinOp::Add,
                                    VclTerm::Call {
                                        callee: DefId(1),
                                        args: call_args,
                                        origin: None,
                                    },
                                    map_sum(map_mv(rest_t.clone(), DefId(1), vec![a_t.clone()])),
                                ),
                            ),
                            proof: Box::new(prove_mv_insert_sum(
                                rest_t,
                                k_t,
                                v_t,
                                DefId(1),
                                vec![a_t],
                                "fresh",
                                "fresh_out",
                            )),
                            cont: Box::new(ProofStep::LinearArith {
                                goal: lin_pred(inserted_t),
                                hyps: vec![
                                    ("s_delta".to_string(), BigInt::from(1)),
                                    ("s_delta_def".to_string(), BigInt::from(1)),
                                    ("s_base".to_string(), BigInt::from(-1)),
                                    ("s_in".to_string(), BigInt::from(-1)),
                                    ("s_out".to_string(), BigInt::from(1)),
                                    ("ih".to_string(), BigInt::from(1)),
                                ],
                            }),
                        }),
                    }),
                }),
            }),
        };

        let lin_theorem = TheoremDecl {
            theorem_id: "delta_fn::map_sum_linearity".to_string(),
            target_def: DefId(2),
            expected_target_digest: None,
            params: vec![(a_var, "a".to_string(), VclType::Int)],
            statement: VclProp::Forall {
                var: m_var,
                ty: map_ty.clone(),
                body: Box::new(lin_pred(VclTerm::var(m_var))),
            },
            proof: ProofStep::MapInduct {
                var: m_var,
                key_ty: VclType::U64,
                val_ty: VclType::Int,
                predicate: lin_pred(VclTerm::var(m_var)),
                base: Box::new(lin_base),
                rest_var,
                key_var: k_var,
                val_var: v_var,
                fresh_name: "fresh".to_string(),
                ih_name: "ih".to_string(),
                step: Box::new(lin_step),
            },
        };

        // ---------------------------------------------------------------------
        // Lemma + Theorem 2: Kronecker-delta sum
        // Lemma `kronecker_absent(target, amt)`:
        //   ∀m. map_contains(m, target) == false ==> map_sum(map_mv(m, indicator, [target, amt])) == 0
        // Theorem `kronecker_present(target, amt)`:
        //   ∀m. map_contains(m, target) == true ==> map_sum(map_mv(m, indicator, [target, amt])) == amt
        // ---------------------------------------------------------------------
        let target_var = VarId(20);
        let amt_var = VarId(21);
        let km_var = VarId(22);
        let krest_var = VarId(23);
        let kk_var = VarId(24);
        let kv_var = VarId(25);

        let ind_env = || vec![VclTerm::var(target_var), VclTerm::var(amt_var)];
        let ind_sum = |m: VclTerm| map_sum(map_mv(m, DefId(100), ind_env()));
        let ind_call = |k: VclTerm, v: VclTerm| VclTerm::Call {
            callee: DefId(100),
            args: vec![VclTerm::var(target_var), VclTerm::var(amt_var), k, v],
            origin: None,
        };
        let absent_pred = |m: VclTerm| {
            VclProp::Implies(
                Box::new(VclProp::Eq(
                    map_contains(m.clone(), VclTerm::var(target_var)),
                    VclTerm::bool_lit(false),
                )),
                Box::new(VclProp::Eq(ind_sum(m), VclTerm::int_lit(0))),
            )
        };
        let present_pred = |m: VclTerm| {
            VclProp::Implies(
                Box::new(VclProp::Eq(
                    map_contains(m.clone(), VclTerm::var(target_var)),
                    VclTerm::bool_lit(true),
                )),
                Box::new(VclProp::Eq(ind_sum(m), VclTerm::var(amt_var))),
            )
        };

        let krest_t = VclTerm::var(krest_var);
        let kk_t = VclTerm::var(kk_var);
        let kv_t = VclTerm::var(kv_var);
        let target_t = VclTerm::var(target_var);
        let amt_t = VclTerm::var(amt_var);
        let kins_t = map_set(krest_t.clone(), kk_t.clone(), kv_t.clone());
        let eq_k_target = bin(VclBinOp::Eq, kk_t.clone(), target_t.clone());

        // `kronecker_absent` base & step
        let absent_base = ProofStep::ImplIntro {
            hyp_name: "h_abs".to_string(),
            antecedent: VclProp::Eq(
                map_contains(empty_map(), target_t.clone()),
                VclTerm::bool_lit(false),
            ),
            body: Box::new(prove_empty_mv_sum_zero(DefId(100), ind_env())),
        };

        let contains_ins_if = VclTerm::If {
            cond: Box::new(eq_k_target.clone()),
            then_branch: Box::new(VclTerm::bool_lit(true)),
            else_branch: Box::new(map_contains(krest_t.clone(), target_t.clone())),
            origin: None,
        };
        let contains_ins_if_true = VclTerm::If {
            cond: Box::new(VclTerm::bool_lit(true)),
            then_branch: Box::new(VclTerm::bool_lit(true)),
            else_branch: Box::new(map_contains(krest_t.clone(), target_t.clone())),
            origin: None,
        };
        let contains_ins_if_false = VclTerm::If {
            cond: Box::new(VclTerm::bool_lit(false)),
            then_branch: Box::new(VclTerm::bool_lit(true)),
            else_branch: Box::new(map_contains(krest_t.clone(), target_t.clone())),
            origin: None,
        };
        let ind_if_true = VclTerm::If {
            cond: Box::new(VclTerm::bool_lit(true)),
            then_branch: Box::new(amt_t.clone()),
            else_branch: Box::new(VclTerm::int_lit(0)),
            origin: None,
        };
        let ind_if_false = VclTerm::If {
            cond: Box::new(VclTerm::bool_lit(false)),
            then_branch: Box::new(amt_t.clone()),
            else_branch: Box::new(VclTerm::int_lit(0)),
            origin: None,
        };

        // In absent step: case_split (k == target)
        // - true: map_contains(insert, target) == true contradicts h_abs (== false)!
        // - false: map_contains(rest, target) == false -> IH gives ind_sum(rest) == 0,
        //          indicator(target, amt, k, v) == 0, M2+M3+M1 + LinearArith gives 0!
        let absent_step_true = ProofStep::Contradiction {
            hyp_a: Box::new(ProofStep::Trans(
                Box::new(ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::Assume("h_eq".to_string())),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(ProofStep::StepReduce {
                        from: map_contains(kins_t.clone(), target_t.clone()),
                        to: contains_ins_if.clone(),
                        rule: ReduceRule::MapContainsInsert,
                    }),
                    result_prop: VclProp::Eq(
                        map_contains(kins_t.clone(), target_t.clone()),
                        contains_ins_if_true.clone(),
                    ),
                }),
                Box::new(ProofStep::StepReduce {
                    from: contains_ins_if_true.clone(),
                    to: VclTerm::bool_lit(true),
                    rule: ReduceRule::IfTrue,
                }),
            )),
            hyp_b: Box::new(ProofStep::Assume("h_abs".to_string())),
            target: VclProp::Eq(ind_sum(kins_t.clone()), VclTerm::int_lit(0)),
        };

        let absent_step_false = ProofStep::Cut {
            name: "h_rest_abs".to_string(),
            prop: VclProp::Eq(
                map_contains(krest_t.clone(), target_t.clone()),
                VclTerm::bool_lit(false),
            ),
            proof: Box::new(ProofStep::Trans(
                Box::new(ProofStep::Sym(Box::new(ProofStep::Trans(
                    Box::new(ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume("h_ne".to_string())),
                        dir: RewriteDir::LeftToRight,
                        base_proof: Box::new(ProofStep::StepReduce {
                            from: map_contains(kins_t.clone(), target_t.clone()),
                            to: contains_ins_if.clone(),
                            rule: ReduceRule::MapContainsInsert,
                        }),
                        result_prop: VclProp::Eq(
                            map_contains(kins_t.clone(), target_t.clone()),
                            contains_ins_if_false.clone(),
                        ),
                    }),
                    Box::new(ProofStep::StepReduce {
                        from: contains_ins_if_false.clone(),
                        to: map_contains(krest_t.clone(), target_t.clone()),
                        rule: ReduceRule::IfFalse,
                    }),
                )))),
                Box::new(ProofStep::Assume("h_abs".to_string())),
            )),
            cont: Box::new(ProofStep::Cut {
                name: "h_rest_sum".to_string(),
                prop: VclProp::Eq(ind_sum(krest_t.clone()), VclTerm::int_lit(0)),
                proof: Box::new(ProofStep::ModusPonens {
                    imp: Box::new(ProofStep::Assume("ih".to_string())),
                    ant: Box::new(ProofStep::Assume("h_rest_abs".to_string())),
                }),
                cont: Box::new(ProofStep::Cut {
                    name: "h_split".to_string(),
                    prop: VclProp::Eq(
                        ind_sum(kins_t.clone()),
                        bin(
                            VclBinOp::Add,
                            ind_call(kk_t.clone(), kv_t.clone()),
                            ind_sum(krest_t.clone()),
                        ),
                    ),
                    proof: Box::new(prove_mv_insert_sum(
                        krest_t.clone(),
                        kk_t.clone(),
                        kv_t.clone(),
                        DefId(100),
                        ind_env(),
                        "fresh",
                        "fresh_ind",
                    )),
                    cont: Box::new(ProofStep::Cut {
                        name: "h_ind_zero".to_string(),
                        prop: VclProp::Eq(
                            ind_call(kk_t.clone(), kv_t.clone()),
                            VclTerm::int_lit(0),
                        ),
                        proof: Box::new(ProofStep::Trans(
                            Box::new(ProofStep::Rewrite {
                                eq_proof: Box::new(ProofStep::Assume("h_ne".to_string())),
                                dir: RewriteDir::LeftToRight,
                                base_proof: Box::new(ProofStep::DefUnfold {
                                    callee: DefId(100),
                                    args: vec![
                                        target_t.clone(),
                                        amt_t.clone(),
                                        kk_t.clone(),
                                        kv_t.clone(),
                                    ],
                                    precond_proofs: vec![],
                                }),
                                result_prop: VclProp::Eq(
                                    ind_call(kk_t.clone(), kv_t.clone()),
                                    ind_if_false.clone(),
                                ),
                            }),
                            Box::new(ProofStep::StepReduce {
                                from: ind_if_false.clone(),
                                to: VclTerm::int_lit(0),
                                rule: ReduceRule::IfFalse,
                            }),
                        )),
                        cont: Box::new(ProofStep::LinearArith {
                            goal: VclProp::Eq(ind_sum(kins_t.clone()), VclTerm::int_lit(0)),
                            hyps: vec![
                                ("h_split".to_string(), BigInt::from(1)),
                                ("h_ind_zero".to_string(), BigInt::from(1)),
                                ("h_rest_sum".to_string(), BigInt::from(1)),
                            ],
                        }),
                    }),
                }),
            }),
        };

        let absent_lemma = LemmaDecl {
            name: "kronecker_absent".to_string(),
            params: vec![
                (target_var, "target".to_string(), VclType::U64),
                (amt_var, "amt".to_string(), VclType::Int),
            ],
            statement: VclProp::Forall {
                var: km_var,
                ty: map_ty.clone(),
                body: Box::new(absent_pred(VclTerm::var(km_var))),
            },
            proof: ProofStep::MapInduct {
                var: km_var,
                key_ty: VclType::U64,
                val_ty: VclType::Int,
                predicate: absent_pred(VclTerm::var(km_var)),
                base: Box::new(absent_base),
                rest_var: krest_var,
                key_var: kk_var,
                val_var: kv_var,
                fresh_name: "fresh".to_string(),
                ih_name: "ih".to_string(),
                step: Box::new(ProofStep::ImplIntro {
                    hyp_name: "h_abs".to_string(),
                    antecedent: VclProp::Eq(
                        map_contains(kins_t.clone(), target_t.clone()),
                        VclTerm::bool_lit(false),
                    ),
                    body: Box::new(ProofStep::CaseSplit {
                        cond: eq_k_target.clone(),
                        true_hyp: "h_eq".to_string(),
                        then_proof: Box::new(absent_step_true),
                        false_hyp: "h_ne".to_string(),
                        else_proof: Box::new(absent_step_false),
                    }),
                }),
            },
        };

        // `kronecker_present` base: map_contains(Map{}, target) == true contradicts MapContainsEmpty (== false)!
        let present_base = ProofStep::ImplIntro {
            hyp_name: "h_has".to_string(),
            antecedent: VclProp::Eq(
                map_contains(empty_map(), target_t.clone()),
                VclTerm::bool_lit(true),
            ),
            body: Box::new(ProofStep::Contradiction {
                hyp_a: Box::new(ProofStep::Assume("h_has".to_string())),
                hyp_b: Box::new(ProofStep::StepReduce {
                    from: map_contains(empty_map(), target_t.clone()),
                    to: VclTerm::bool_lit(false),
                    rule: ReduceRule::MapContainsEmpty,
                }),
                target: VclProp::Eq(ind_sum(empty_map()), amt_t.clone()),
            }),
        };

        // `kronecker_present` step, `k == target` true:
        //   BoolEqElim(h_eq) gives k == target; Rewrite fresh gives map_contains(rest, target) == false;
        //   UseLemma("kronecker_absent") + ForallElim(rest) + ModusPonens gives ind_sum(rest) == 0;
        //   DefUnfold(indicator) + IfTrue gives indicator == amt;
        //   M2+M3+M1 + LinearArith gives ind_sum(insert) == amt!
        let present_step_true = ProofStep::Cut {
            name: "h_rest_abs".to_string(),
            prop: VclProp::Eq(
                map_contains(krest_t.clone(), target_t.clone()),
                VclTerm::bool_lit(false),
            ),
            proof: Box::new(ProofStep::Rewrite {
                eq_proof: Box::new(ProofStep::BoolEqElim(Box::new(ProofStep::Assume(
                    "h_eq".to_string(),
                )))),
                dir: RewriteDir::LeftToRight,
                base_proof: Box::new(ProofStep::Assume("fresh".to_string())),
                result_prop: VclProp::Eq(
                    map_contains(krest_t.clone(), target_t.clone()),
                    VclTerm::bool_lit(false),
                ),
            }),
            cont: Box::new(ProofStep::Cut {
                name: "h_rest_sum".to_string(),
                prop: VclProp::Eq(ind_sum(krest_t.clone()), VclTerm::int_lit(0)),
                proof: Box::new(ProofStep::ModusPonens {
                    imp: Box::new(ProofStep::ForallElim {
                        forall_proof: Box::new(ProofStep::UseLemma {
                            name: "kronecker_absent".to_string(),
                            args: vec![target_t.clone(), amt_t.clone()],
                        }),
                        witness: krest_t.clone(),
                    }),
                    ant: Box::new(ProofStep::Assume("h_rest_abs".to_string())),
                }),
                cont: Box::new(ProofStep::Cut {
                    name: "h_split".to_string(),
                    prop: VclProp::Eq(
                        ind_sum(kins_t.clone()),
                        bin(
                            VclBinOp::Add,
                            ind_call(kk_t.clone(), kv_t.clone()),
                            ind_sum(krest_t.clone()),
                        ),
                    ),
                    proof: Box::new(prove_mv_insert_sum(
                        krest_t.clone(),
                        kk_t.clone(),
                        kv_t.clone(),
                        DefId(100),
                        ind_env(),
                        "fresh",
                        "fresh_ind",
                    )),
                    cont: Box::new(ProofStep::Cut {
                        name: "h_ind_amt".to_string(),
                        prop: VclProp::Eq(ind_call(kk_t.clone(), kv_t.clone()), amt_t.clone()),
                        proof: Box::new(ProofStep::Trans(
                            Box::new(ProofStep::Rewrite {
                                eq_proof: Box::new(ProofStep::Assume("h_eq".to_string())),
                                dir: RewriteDir::LeftToRight,
                                base_proof: Box::new(ProofStep::DefUnfold {
                                    callee: DefId(100),
                                    args: vec![
                                        target_t.clone(),
                                        amt_t.clone(),
                                        kk_t.clone(),
                                        kv_t.clone(),
                                    ],
                                    precond_proofs: vec![],
                                }),
                                result_prop: VclProp::Eq(
                                    ind_call(kk_t.clone(), kv_t.clone()),
                                    ind_if_true,
                                ),
                            }),
                            Box::new(ProofStep::StepReduce {
                                from: VclTerm::If {
                                    cond: Box::new(VclTerm::bool_lit(true)),
                                    then_branch: Box::new(amt_t.clone()),
                                    else_branch: Box::new(VclTerm::int_lit(0)),
                                    origin: None,
                                },
                                to: amt_t.clone(),
                                rule: ReduceRule::IfTrue,
                            }),
                        )),
                        cont: Box::new(ProofStep::LinearArith {
                            goal: VclProp::Eq(ind_sum(kins_t.clone()), amt_t.clone()),
                            hyps: vec![
                                ("h_split".to_string(), BigInt::from(1)),
                                ("h_ind_amt".to_string(), BigInt::from(1)),
                                ("h_rest_sum".to_string(), BigInt::from(1)),
                            ],
                        }),
                    }),
                }),
            }),
        };

        // `kronecker_present` step, `k == target` false:
        //   map_contains(rest, target) == true -> IH gives ind_sum(rest) == amt;
        //   indicator == 0; M2+M3+M1 + LinearArith gives amt!
        let present_step_false = ProofStep::Cut {
            name: "h_rest_has".to_string(),
            prop: VclProp::Eq(
                map_contains(krest_t.clone(), target_t.clone()),
                VclTerm::bool_lit(true),
            ),
            proof: Box::new(ProofStep::Trans(
                Box::new(ProofStep::Sym(Box::new(ProofStep::Trans(
                    Box::new(ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume("h_ne".to_string())),
                        dir: RewriteDir::LeftToRight,
                        base_proof: Box::new(ProofStep::StepReduce {
                            from: map_contains(kins_t.clone(), target_t.clone()),
                            to: contains_ins_if,
                            rule: ReduceRule::MapContainsInsert,
                        }),
                        result_prop: VclProp::Eq(
                            map_contains(kins_t.clone(), target_t.clone()),
                            contains_ins_if_false.clone(),
                        ),
                    }),
                    Box::new(ProofStep::StepReduce {
                        from: contains_ins_if_false,
                        to: map_contains(krest_t.clone(), target_t.clone()),
                        rule: ReduceRule::IfFalse,
                    }),
                )))),
                Box::new(ProofStep::Assume("h_has".to_string())),
            )),
            cont: Box::new(ProofStep::Cut {
                name: "h_rest_sum".to_string(),
                prop: VclProp::Eq(ind_sum(krest_t.clone()), amt_t.clone()),
                proof: Box::new(ProofStep::ModusPonens {
                    imp: Box::new(ProofStep::Assume("ih".to_string())),
                    ant: Box::new(ProofStep::Assume("h_rest_has".to_string())),
                }),
                cont: Box::new(ProofStep::Cut {
                    name: "h_split".to_string(),
                    prop: VclProp::Eq(
                        ind_sum(kins_t.clone()),
                        bin(
                            VclBinOp::Add,
                            ind_call(kk_t.clone(), kv_t.clone()),
                            ind_sum(krest_t.clone()),
                        ),
                    ),
                    proof: Box::new(prove_mv_insert_sum(
                        krest_t,
                        kk_t.clone(),
                        kv_t.clone(),
                        DefId(100),
                        ind_env(),
                        "fresh",
                        "fresh_ind",
                    )),
                    cont: Box::new(ProofStep::Cut {
                        name: "h_ind_zero".to_string(),
                        prop: VclProp::Eq(
                            ind_call(kk_t.clone(), kv_t.clone()),
                            VclTerm::int_lit(0),
                        ),
                        proof: Box::new(ProofStep::Trans(
                            Box::new(ProofStep::Rewrite {
                                eq_proof: Box::new(ProofStep::Assume("h_ne".to_string())),
                                dir: RewriteDir::LeftToRight,
                                base_proof: Box::new(ProofStep::DefUnfold {
                                    callee: DefId(100),
                                    args: vec![target_t.clone(), amt_t.clone(), kk_t, kv_t],
                                    precond_proofs: vec![],
                                }),
                                result_prop: VclProp::Eq(
                                    ind_call(VclTerm::var(kk_var), VclTerm::var(kv_var)),
                                    ind_if_false.clone(),
                                ),
                            }),
                            Box::new(ProofStep::StepReduce {
                                from: ind_if_false,
                                to: VclTerm::int_lit(0),
                                rule: ReduceRule::IfFalse,
                            }),
                        )),
                        cont: Box::new(ProofStep::LinearArith {
                            goal: VclProp::Eq(ind_sum(kins_t.clone()), amt_t.clone()),
                            hyps: vec![
                                ("h_split".to_string(), BigInt::from(1)),
                                ("h_ind_zero".to_string(), BigInt::from(1)),
                                ("h_rest_sum".to_string(), BigInt::from(1)),
                            ],
                        }),
                    }),
                }),
            }),
        };

        let kronecker_theorem = TheoremDecl {
            theorem_id: "delta_fn::map_kronecker_sum".to_string(),
            target_def: DefId(2),
            expected_target_digest: None,
            params: vec![
                (target_var, "target".to_string(), VclType::U64),
                (amt_var, "amt".to_string(), VclType::Int),
            ],
            statement: VclProp::Forall {
                var: km_var,
                ty: map_ty,
                body: Box::new(present_pred(VclTerm::var(km_var))),
            },
            proof: ProofStep::MapInduct {
                var: km_var,
                key_ty: VclType::U64,
                val_ty: VclType::Int,
                predicate: present_pred(VclTerm::var(km_var)),
                base: Box::new(present_base),
                rest_var: krest_var,
                key_var: kk_var,
                val_var: kv_var,
                fresh_name: "fresh".to_string(),
                ih_name: "ih".to_string(),
                step: Box::new(ProofStep::ImplIntro {
                    hyp_name: "h_has".to_string(),
                    antecedent: VclProp::Eq(
                        map_contains(kins_t, target_t),
                        VclTerm::bool_lit(true),
                    ),
                    body: Box::new(ProofStep::CaseSplit {
                        cond: eq_k_target,
                        true_hyp: "h_eq".to_string(),
                        then_proof: Box::new(present_step_true),
                        false_hyp: "h_ne".to_string(),
                        else_proof: Box::new(present_step_false),
                    }),
                }),
            },
        };

        let proof_mod = ProofModule {
            module_name: "map_algebra_suite".to_string(),
            helper_defs: vec![indicator_def],
            lemmas: vec![absent_lemma],
            theorems: vec![lin_theorem, kronecker_theorem],
        };

        let certs =
            check_proof(&env, &proof_mod, 1000).expect("map linearity + kronecker proofs verify");
        assert_eq!(certs.len(), 2);
        // Both certificates MUST bind to original program env_digest (unaffected by helper_defs)!
        for c in &certs {
            assert_eq!(c.scope, "UniversalProved");
            assert_eq!(c.env_digest, env.env_digest());
            assert_eq!(c.target_digest, env.get(DefId(2)).unwrap().digest);
            assert!(c.rules_used.iter().any(|r| r == "MapInduct"));
            assert!(
                c.rules_used
                    .iter()
                    .any(|r| r == "StepReduce::MapSumInsertFresh")
            );
            assert!(
                c.rules_used
                    .iter()
                    .any(|r| r == "StepReduce::MapMapValuesInsert")
            );
            assert!(
                c.rules_used
                    .iter()
                    .any(|r| r == "StepReduce::MapContainsMapValues")
            );
        }
        assert!(certs[1].rules_used.iter().any(|r| r == "UseLemma"));
        assert!(certs[1].rules_used.iter().any(|r| r == "CaseSplit"));
    }

    #[test]
    fn k1_1_forged_proof_rejections_t24() {
        let map_ty = VclType::Map(Box::new(VclType::U64), Box::new(VclType::Int));
        let list_int_ty = VclType::List(Box::new(VclType::Int));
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

        // 1. Forged ListInduct with wrong base case (`0 == 0` instead of `list_sum([]) == 1`)
        let forged_list_induct = ProofModule {
            module_name: "forged_list_base".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "bad_list_base".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![],
                statement: VclProp::Forall {
                    var: VarId(10),
                    ty: list_int_ty,
                    body: Box::new(VclProp::Eq(
                        VclTerm::Container {
                            op: VclContainerOp::ListSumInt {
                                list: Box::new(VclTerm::var(VarId(10))),
                            },
                            origin: None,
                        },
                        VclTerm::int_lit(1),
                    )),
                },
                proof: ProofStep::ListInduct {
                    var: VarId(10),
                    elem_ty: VclType::Int,
                    predicate: VclProp::Eq(
                        VclTerm::Container {
                            op: VclContainerOp::ListSumInt {
                                list: Box::new(VclTerm::var(VarId(10))),
                            },
                            origin: None,
                        },
                        VclTerm::int_lit(1),
                    ),
                    base: Box::new(ProofStep::Refl(VclTerm::int_lit(0))),
                    head_var: VarId(11),
                    tail_var: VarId(12),
                    ih_name: "ih".to_string(),
                    step: Box::new(ProofStep::Assume("ih".to_string())),
                },
            }],
        };
        assert!(matches!(
            check_proof(&env, &forged_list_induct, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));

        // 2. Forged MapSumInsertFresh (M1) WITHOUT a valid `map_contains(rest, k) == false` hyp
        let m_var = VarId(20);
        let k_var = VarId(21);
        let v_var = VarId(22);
        let map_sum = |m: VclTerm| VclTerm::Container {
            op: VclContainerOp::ListSumInt {
                list: Box::new(VclTerm::Container {
                    op: VclContainerOp::MapValues { map: Box::new(m) },
                    origin: None,
                }),
            },
            origin: None,
        };
        let map_set_t = VclTerm::Container {
            op: VclContainerOp::MapSet {
                map: Box::new(VclTerm::var(m_var)),
                key: Box::new(VclTerm::var(k_var)),
                val: Box::new(VclTerm::var(v_var)),
            },
            origin: None,
        };
        let m1_goal = VclProp::Eq(
            map_sum(map_set_t.clone()),
            bin(
                VclBinOp::Add,
                VclTerm::var(v_var),
                map_sum(VclTerm::var(m_var)),
            ),
        );
        // 2a. Missing fresh hyp entirely
        let forged_m1_missing = ProofModule {
            module_name: "forged_m1_missing".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "bad_m1_missing".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![
                    (m_var, "m".to_string(), map_ty.clone()),
                    (k_var, "k".to_string(), VclType::U64),
                    (v_var, "v".to_string(), VclType::Int),
                ],
                statement: m1_goal.clone(),
                proof: ProofStep::StepReduce {
                    from: map_sum(map_set_t.clone()),
                    to: bin(
                        VclBinOp::Add,
                        VclTerm::var(v_var),
                        map_sum(VclTerm::var(m_var)),
                    ),
                    rule: ReduceRule::MapSumInsertFresh {
                        fresh_hyp: "nonexistent".to_string(),
                    },
                },
            }],
        };
        assert!(matches!(
            check_proof(&env, &forged_m1_missing, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));

        // 2b. Passing a bogus hypothesis `map_contains(m, k) == true` as `fresh_hyp`
        let forged_m1_wrong_hyp = ProofModule {
            module_name: "forged_m1_wrong".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "bad_m1_wrong".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![
                    (m_var, "m".to_string(), map_ty),
                    (k_var, "k".to_string(), VclType::U64),
                    (v_var, "v".to_string(), VclType::Int),
                ],
                statement: VclProp::Implies(
                    Box::new(VclProp::Eq(
                        VclTerm::Container {
                            op: VclContainerOp::MapContains {
                                map: Box::new(VclTerm::var(m_var)),
                                key: Box::new(VclTerm::var(k_var)),
                            },
                            origin: None,
                        },
                        VclTerm::bool_lit(true),
                    )),
                    Box::new(m1_goal),
                ),
                proof: ProofStep::ImplIntro {
                    hyp_name: "not_fresh".to_string(),
                    antecedent: VclProp::Eq(
                        VclTerm::Container {
                            op: VclContainerOp::MapContains {
                                map: Box::new(VclTerm::var(m_var)),
                                key: Box::new(VclTerm::var(k_var)),
                            },
                            origin: None,
                        },
                        VclTerm::bool_lit(true),
                    ),
                    body: Box::new(ProofStep::StepReduce {
                        from: map_sum(map_set_t),
                        to: bin(
                            VclBinOp::Add,
                            VclTerm::var(v_var),
                            map_sum(VclTerm::var(m_var)),
                        ),
                        rule: ReduceRule::MapSumInsertFresh {
                            fresh_hyp: "not_fresh".to_string(),
                        },
                    }),
                },
            }],
        };
        assert!(matches!(
            check_proof(&env, &forged_m1_wrong_hyp, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));

        // 3. Forged LinearArith:
        // 3a. Negative weight on an inequality hyp (tries to prove x <= 0 from x >= 0 via w = -1)
        let x_v = VarId(30);
        let forged_lia_neg_weight = ProofModule {
            module_name: "forged_lia_neg".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "bad_lia_neg".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![(x_v, "x".to_string(), VclType::Int)],
                statement: VclProp::Implies(
                    Box::new(VclProp::BoolTrue(bin(
                        VclBinOp::Ge,
                        VclTerm::var(x_v),
                        VclTerm::int_lit(0),
                    ))),
                    Box::new(VclProp::BoolTrue(bin(
                        VclBinOp::Le,
                        VclTerm::var(x_v),
                        VclTerm::int_lit(0),
                    ))),
                ),
                proof: ProofStep::ImplIntro {
                    hyp_name: "h_ge".to_string(),
                    antecedent: VclProp::BoolTrue(bin(
                        VclBinOp::Ge,
                        VclTerm::var(x_v),
                        VclTerm::int_lit(0),
                    )),
                    body: Box::new(ProofStep::LinearArith {
                        goal: VclProp::BoolTrue(bin(
                            VclBinOp::Le,
                            VclTerm::var(x_v),
                            VclTerm::int_lit(0),
                        )),
                        hyps: vec![("h_ge".to_string(), BigInt::from(-1))],
                    }),
                },
            }],
        };
        assert!(matches!(
            check_proof(&env, &forged_lia_neg_weight, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));

        // 3b. Non-zero residual (tries to prove x == x + 1)
        let forged_lia_residual = ProofModule {
            module_name: "forged_lia_res".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "bad_lia_res".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![(x_v, "x".to_string(), VclType::Int)],
                statement: VclProp::Eq(
                    VclTerm::var(x_v),
                    bin(VclBinOp::Add, VclTerm::var(x_v), VclTerm::int_lit(1)),
                ),
                proof: ProofStep::LinearArith {
                    goal: VclProp::Eq(
                        VclTerm::var(x_v),
                        bin(VclBinOp::Add, VclTerm::var(x_v), VclTerm::int_lit(1)),
                    ),
                    hyps: vec![],
                },
            }],
        };
        assert!(matches!(
            check_proof(&env, &forged_lia_residual, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));

        // 4a. Forward / cyclic UseLemma rejected
        let forged_cyclic_lemma = ProofModule {
            module_name: "forged_cycle".to_string(),
            helper_defs: vec![],
            lemmas: vec![LemmaDecl {
                name: "self_loop".to_string(),
                params: vec![],
                statement: VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(1)),
                proof: ProofStep::UseLemma {
                    name: "self_loop".to_string(),
                    args: vec![],
                },
            }],
            theorems: vec![],
        };
        assert!(matches!(
            check_proof(&env, &forged_cyclic_lemma, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));

        let forged_forward_lemma = ProofModule {
            module_name: "forged_forward".to_string(),
            helper_defs: vec![],
            lemmas: vec![
                LemmaDecl {
                    name: "l1".to_string(),
                    params: vec![],
                    statement: VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(0)),
                    proof: ProofStep::UseLemma {
                        name: "l2".to_string(),
                        args: vec![],
                    },
                },
                LemmaDecl {
                    name: "l2".to_string(),
                    params: vec![],
                    statement: VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(0)),
                    proof: ProofStep::Refl(VclTerm::int_lit(0)),
                },
            ],
            theorems: vec![],
        };
        assert!(matches!(
            check_proof(&env, &forged_forward_lemma, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));

        // 4b. helper_defs attempting to shadow existing DefId(0) rejected
        let forged_shadow_helper = ProofModule {
            module_name: "forged_shadow".to_string(),
            helper_defs: vec![VclDef {
                id: DefId(0),
                name: "evil_id".to_string(),
                version: None,
                params: vec![(VarId(0), "x".to_string(), VclType::Int)],
                ret_ty: VclType::Int,
                requires: None,
                body: VclTerm::int_lit(0),
                origin: None,
            }],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "shadowed".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![],
                statement: VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(0)),
                proof: ProofStep::Refl(VclTerm::int_lit(0)),
            }],
        };
        assert!(matches!(
            check_proof(&env, &forged_shadow_helper, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));

        // 5. Extra soundness checks: ForallIntro shadowing active hyp var & non-exhaustive MatchSplit
        let forged_forall_shadow = ProofModule {
            module_name: "forged_forall_shadow".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "bad_forall".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![(x_v, "x".to_string(), VclType::Int)],
                statement: VclProp::Implies(
                    Box::new(VclProp::Eq(VclTerm::var(x_v), VclTerm::int_lit(0))),
                    Box::new(VclProp::Forall {
                        var: x_v,
                        ty: VclType::Int,
                        body: Box::new(VclProp::Eq(VclTerm::var(x_v), VclTerm::int_lit(0))),
                    }),
                ),
                proof: ProofStep::ImplIntro {
                    hyp_name: "h".to_string(),
                    antecedent: VclProp::Eq(VclTerm::var(x_v), VclTerm::int_lit(0)),
                    body: Box::new(ProofStep::ForallIntro {
                        var: x_v,
                        ty: VclType::Int,
                        body: Box::new(ProofStep::Assume("h".to_string())),
                    }),
                },
            }],
        };
        assert!(matches!(
            check_proof(&env, &forged_forall_shadow, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));

        let forged_nonexhaustive_match = ProofModule {
            module_name: "forged_match".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "bad_match".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![(VarId(40), "b".to_string(), VclType::Bool)],
                statement: VclProp::Eq(VclTerm::var(VarId(40)), VclTerm::bool_lit(true)),
                proof: ProofStep::MatchSplit {
                    scrutinee: VclTerm::var(VarId(40)),
                    arms: vec![MatchSplitArm {
                        pattern: VclPattern::Lit(VclValue::Bool(true)),
                        eq_hyp_name: "hb".to_string(),
                        proof: ProofStep::Assume("hb".to_string()),
                    }],
                },
            }],
        };
        assert!(matches!(
            check_proof(&env, &forged_nonexhaustive_match, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));

        // 6. Stale target digest mismatch returns GoalBindingMismatch
        let stale_digest_mod = ProofModule {
            module_name: "stale_digest".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "stale".to_string(),
                target_def: DefId(0),
                expected_target_digest: Some("0000deadbeef".to_string()),
                params: vec![],
                statement: VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(0)),
                proof: ProofStep::Refl(VclTerm::int_lit(0)),
            }],
        };
        assert!(matches!(
            check_proof(&env, &stale_digest_mod, 500).unwrap_err(),
            KernelError::GoalBindingMismatch { .. }
        ));

        // 7. Rewrite capture forgery rejected (bound var shadowing outer eq var)
        let let_bound_lhs = VclTerm::Let {
            var: x_v,
            ty: VclType::Int,
            val: Box::new(VclTerm::int_lit(5)),
            body: Box::new(VclTerm::var(x_v)),
            origin: None,
        };
        let let_bound_forged = VclTerm::Let {
            var: x_v,
            ty: VclType::Int,
            val: Box::new(VclTerm::int_lit(5)),
            body: Box::new(VclTerm::int_lit(0)),
            origin: None,
        };
        let forged_rewrite_capture = ProofModule {
            module_name: "forged_rewrite_capture".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "bad_rewrite_capture".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![(x_v, "x".to_string(), VclType::Int)],
                statement: VclProp::Implies(
                    Box::new(VclProp::Eq(VclTerm::var(x_v), VclTerm::int_lit(0))),
                    Box::new(VclProp::Eq(let_bound_lhs.clone(), let_bound_forged.clone())),
                ),
                proof: ProofStep::ImplIntro {
                    hyp_name: "hx".to_string(),
                    antecedent: VclProp::Eq(VclTerm::var(x_v), VclTerm::int_lit(0)),
                    body: Box::new(ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Assume("hx".to_string())),
                        dir: RewriteDir::LeftToRight,
                        base_proof: Box::new(ProofStep::Refl(let_bound_lhs.clone())),
                        result_prop: VclProp::Eq(let_bound_lhs, let_bound_forged),
                    }),
                },
            }],
        };
        assert!(matches!(
            check_proof(&env, &forged_rewrite_capture, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));

        // 8. EvalEq rejects stuck closed division by zero
        let stuck = bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::int_lit(0));
        let forged_stuck_eval = ProofModule {
            module_name: "forged_stuck_eval".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "bad_eval_stuck".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![],
                statement: VclProp::Eq(stuck.clone(), stuck.clone()),
                proof: ProofStep::EvalEq {
                    lhs: stuck.clone(),
                    rhs: stuck,
                },
            }],
        };
        assert!(matches!(
            check_proof(&env, &forged_stuck_eval, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));
    }

    #[test]
    fn k1_1_match_split_fold_until_and_guarded_def_unfold() {
        let outcome_id = EnumId(0);
        let outcome_ty = VclType::Enum(outcome_id);
        let step_ty = VclType::Step {
            ret_ty: Box::new(outcome_ty.clone()),
            state_ty: Box::new(VclType::Unit),
        };
        let list_int_ty = VclType::List(Box::new(VclType::Int));

        // DefId(0): safe_div(a: Int, b: Int) -> Int requires b != 0 := a / b
        let safe_div = VclDef {
            id: DefId(0),
            name: "safe_div".to_string(),
            version: None,
            params: vec![
                (VarId(0), "a".to_string(), VclType::Int),
                (VarId(1), "b".to_string(), VclType::Int),
            ],
            ret_ty: VclType::Int,
            requires: Some(bin(
                VclBinOp::Ne,
                VclTerm::var(VarId(1)),
                VclTerm::int_lit(0),
            )),
            body: bin(
                VclBinOp::Div,
                VclTerm::var(VarId(0)),
                VclTerm::var(VarId(1)),
            ),
            origin: None,
        };
        // DefId(1): step_reject(_st: (), x: Int) -> Step<Outcome, ()> :=
        //   if x < 0 then Return(Reject) else Continue(())
        let step_reject = VclDef {
            id: DefId(1),
            name: "step_reject".to_string(),
            version: None,
            params: vec![
                (VarId(0), "st".to_string(), VclType::Unit),
                (VarId(1), "x".to_string(), VclType::Int),
            ],
            ret_ty: step_ty,
            requires: None,
            body: VclTerm::If {
                cond: Box::new(bin(
                    VclBinOp::Lt,
                    VclTerm::var(VarId(1)),
                    VclTerm::int_lit(0),
                )),
                then_branch: Box::new(VclTerm::StepReturn {
                    ret_ty: outcome_ty.clone(),
                    state_ty: VclType::Unit,
                    value: Box::new(VclTerm::EnumLit {
                        id: outcome_id,
                        variant_idx: 1,
                        payload: None,
                        origin: None,
                    }),
                    origin: None,
                }),
                else_branch: Box::new(VclTerm::StepContinue {
                    ret_ty: outcome_ty.clone(),
                    state_ty: VclType::Unit,
                    state: Box::new(VclTerm::unit_lit()),
                    origin: None,
                }),
                origin: None,
            },
            origin: None,
        };

        let env = admit_env(&VclEnv {
            enums: vec![VclEnumDecl {
                id: outcome_id,
                name: "Outcome".to_string(),
                variants: vec![
                    ("Commit".to_string(), Some(VclType::Int)),
                    ("Reject".to_string(), None),
                ],
            }],
            defs: vec![safe_div, step_reject],
            ..Default::default()
        })
        .unwrap();

        // 1. Guarded DefUnfold succeeds when precondition is discharged, fails when omitted
        let a_v = VarId(10);
        let b_v = VarId(11);
        let req_prop = VclProp::BoolTrue(bin(VclBinOp::Ne, VclTerm::var(b_v), VclTerm::int_lit(0)));
        let unfold_stmt = VclProp::Implies(
            Box::new(req_prop.clone()),
            Box::new(VclProp::Eq(
                VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::var(a_v), VclTerm::var(b_v)],
                    origin: None,
                },
                bin(VclBinOp::Div, VclTerm::var(a_v), VclTerm::var(b_v)),
            )),
        );
        let ok_unfold = ProofModule {
            module_name: "guarded_unfold".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "safe_div::unfold".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![
                    (a_v, "a".to_string(), VclType::Int),
                    (b_v, "b".to_string(), VclType::Int),
                ],
                statement: unfold_stmt.clone(),
                proof: ProofStep::ImplIntro {
                    hyp_name: "hb".to_string(),
                    antecedent: req_prop.clone(),
                    body: Box::new(ProofStep::DefUnfold {
                        callee: DefId(0),
                        args: vec![VclTerm::var(a_v), VclTerm::var(b_v)],
                        precond_proofs: vec![ProofStep::Assume("hb".to_string())],
                    }),
                },
            }],
        };
        assert!(check_proof(&env, &ok_unfold, 500).is_ok());

        let bad_unfold = ProofModule {
            module_name: "unguarded_unfold".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "safe_div::bad_unfold".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![
                    (a_v, "a".to_string(), VclType::Int),
                    (b_v, "b".to_string(), VclType::Int),
                ],
                statement: unfold_stmt,
                proof: ProofStep::ImplIntro {
                    hyp_name: "hb".to_string(),
                    antecedent: req_prop,
                    body: Box::new(ProofStep::DefUnfold {
                        callee: DefId(0),
                        args: vec![VclTerm::var(a_v), VclTerm::var(b_v)],
                        precond_proofs: vec![],
                    }),
                },
            }],
        };
        assert!(matches!(
            check_proof(&env, &bad_unfold, 500).unwrap_err(),
            KernelError::ProofRejected { .. }
        ));

        // 2. MatchSplit on Step<Outcome, ()> + FoldUntilCons (alpha-equivalent pattern vars!) + MatchCtor
        let h_v = VarId(20);
        let t_v = VarId(21);
        let r_pat_v = VarId(30);
        let s_pat_v = VarId(31);
        let fold_cons = VclTerm::FoldUntil {
            coll: Box::new(VclTerm::list_cons(VclTerm::var(h_v), VclTerm::var(t_v))),
            init: Box::new(VclTerm::unit_lit()),
            step_def: DefId(1),
            env_args: vec![],
            origin: None,
        };
        let step_call = VclTerm::Call {
            callee: DefId(1),
            args: vec![VclTerm::unit_lit(), VclTerm::var(h_v)],
            origin: None,
        };
        let reduced_match = VclTerm::Match {
            scrutinee: Box::new(step_call),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(r_pat_v))),
                    guard: None,
                    body: VclTerm::StepReturn {
                        ret_ty: outcome_ty.clone(),
                        state_ty: VclType::Unit,
                        value: Box::new(VclTerm::var(r_pat_v)),
                        origin: None,
                    },
                },
                VclMatchArm {
                    pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(s_pat_v))),
                    guard: None,
                    body: VclTerm::FoldUntil {
                        coll: Box::new(VclTerm::var(t_v)),
                        init: Box::new(VclTerm::var(s_pat_v)),
                        step_def: DefId(1),
                        env_args: vec![],
                        origin: None,
                    },
                },
            ],
            origin: None,
        };

        // MatchSplit on Outcome enum + MatchCtor + EvalEq
        let out_v = VarId(40);
        let commit_payload_v = VarId(41);
        let is_ok_match = |scrut: VclTerm| VclTerm::Match {
            scrutinee: Box::new(scrut),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::EnumVariant {
                        enum_id: outcome_id,
                        variant_idx: 0,
                        payload: Some(Box::new(VclPattern::Bind(VarId(50)))),
                    },
                    guard: None,
                    body: bin(
                        VclBinOp::Eq,
                        VclTerm::var(VarId(50)),
                        VclTerm::var(VarId(50)),
                    ),
                },
                VclMatchArm {
                    pattern: VclPattern::EnumVariant {
                        enum_id: outcome_id,
                        variant_idx: 1,
                        payload: None,
                    },
                    guard: None,
                    body: VclTerm::bool_lit(true),
                },
            ],
            origin: None,
        };

        let commit_ctor = VclTerm::EnumLit {
            id: outcome_id,
            variant_idx: 0,
            payload: Some(Box::new(VclTerm::var(commit_payload_v))),
            origin: None,
        };
        let reject_ctor = VclTerm::EnumLit {
            id: outcome_id,
            variant_idx: 1,
            payload: None,
            origin: None,
        };

        let match_split_mod = ProofModule {
            module_name: "match_and_fold_suite".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![
                TheoremDecl {
                    theorem_id: "step_reject::fold_cons_unfold".to_string(),
                    target_def: DefId(1),
                    expected_target_digest: None,
                    params: vec![
                        (h_v, "h".to_string(), VclType::Int),
                        (t_v, "t".to_string(), list_int_ty),
                    ],
                    statement: VclProp::Eq(fold_cons.clone(), reduced_match.clone()),
                    proof: ProofStep::StepReduce {
                        from: fold_cons,
                        to: reduced_match,
                        rule: ReduceRule::FoldUntilCons,
                    },
                },
                TheoremDecl {
                    theorem_id: "step_reject::outcome_match_true".to_string(),
                    target_def: DefId(1),
                    expected_target_digest: None,
                    params: vec![(out_v, "o".to_string(), outcome_ty)],
                    statement: VclProp::BoolTrue(is_ok_match(VclTerm::var(out_v))),
                    proof: ProofStep::MatchSplit {
                        scrutinee: VclTerm::var(out_v),
                        arms: vec![
                            MatchSplitArm {
                                pattern: VclPattern::EnumVariant {
                                    enum_id: outcome_id,
                                    variant_idx: 0,
                                    payload: Some(Box::new(VclPattern::Bind(commit_payload_v))),
                                },
                                eq_hyp_name: "h_commit".to_string(),
                                proof: ProofStep::BoolTrueIntro(Box::new(ProofStep::Trans(
                                    Box::new(ProofStep::Rewrite {
                                        eq_proof: Box::new(ProofStep::Assume(
                                            "h_commit".to_string(),
                                        )),
                                        dir: RewriteDir::LeftToRight,
                                        base_proof: Box::new(ProofStep::Refl(is_ok_match(
                                            VclTerm::var(out_v),
                                        ))),
                                        result_prop: VclProp::Eq(
                                            is_ok_match(VclTerm::var(out_v)),
                                            is_ok_match(commit_ctor.clone()),
                                        ),
                                    }),
                                    Box::new(ProofStep::Trans(
                                        Box::new(ProofStep::StepReduce {
                                            from: is_ok_match(commit_ctor),
                                            to: bin(
                                                VclBinOp::Eq,
                                                VclTerm::var(commit_payload_v),
                                                VclTerm::var(commit_payload_v),
                                            ),
                                            rule: ReduceRule::MatchCtor,
                                        }),
                                        Box::new(ProofStep::StepReduce {
                                            from: bin(
                                                VclBinOp::Eq,
                                                VclTerm::var(commit_payload_v),
                                                VclTerm::var(commit_payload_v),
                                            ),
                                            to: VclTerm::bool_lit(true),
                                            rule: ReduceRule::BoolEqRefl,
                                        }),
                                    )),
                                ))),
                            },
                            MatchSplitArm {
                                pattern: VclPattern::EnumVariant {
                                    enum_id: outcome_id,
                                    variant_idx: 1,
                                    payload: None,
                                },
                                eq_hyp_name: "h_reject".to_string(),
                                proof: ProofStep::BoolTrueIntro(Box::new(ProofStep::Trans(
                                    Box::new(ProofStep::Rewrite {
                                        eq_proof: Box::new(ProofStep::Assume(
                                            "h_reject".to_string(),
                                        )),
                                        dir: RewriteDir::LeftToRight,
                                        base_proof: Box::new(ProofStep::Refl(is_ok_match(
                                            VclTerm::var(out_v),
                                        ))),
                                        result_prop: VclProp::Eq(
                                            is_ok_match(VclTerm::var(out_v)),
                                            is_ok_match(reject_ctor.clone()),
                                        ),
                                    }),
                                    Box::new(ProofStep::StepReduce {
                                        from: is_ok_match(reject_ctor),
                                        to: VclTerm::bool_lit(true),
                                        rule: ReduceRule::MatchCtor,
                                    }),
                                ))),
                            },
                        ],
                    },
                },
            ],
        };

        let certs = check_proof(&env, &match_split_mod, 500)
            .expect("FoldUntilCons + MatchSplit + MatchCtor + BoolEqRefl verify");
        assert_eq!(certs.len(), 2);
        assert!(
            certs[0]
                .rules_used
                .iter()
                .any(|r| r == "StepReduce::FoldUntilCons")
        );
        assert!(certs[1].rules_used.iter().any(|r| r == "MatchSplit"));
        assert!(
            certs[1]
                .rules_used
                .iter()
                .any(|r| r == "StepReduce::MatchCtor")
        );
        assert!(
            certs[1]
                .rules_used
                .iter()
                .any(|r| r == "StepReduce::BoolEqRefl")
        );
    }

    // =========================================================================
    // K1.2 Stage A1: Recursive Value Well-Formedness (T26 + composite values)
    // =========================================================================

    #[test]
    fn k1_2_stage_a1_recursive_value_well_formedness_and_t26() {
        use std::collections::BTreeMap;

        let pair_id = StructId(0);
        let single_id = EnumId(0);
        let opt_like_id = EnumId(1);

        let base_env = admit_env(&VclEnv {
            source_policy_digest: None,
            structs: vec![VclStructDecl {
                id: pair_id,
                name: "Pair".to_string(),
                fields: vec![
                    ("a".to_string(), VclType::Int),
                    ("b".to_string(), VclType::Bool),
                ],
            }],
            enums: vec![
                VclEnumDecl {
                    id: single_id,
                    name: "Single".to_string(),
                    variants: vec![("Only".to_string(), None)],
                },
                VclEnumDecl {
                    id: opt_like_id,
                    name: "Tagged".to_string(),
                    variants: vec![
                        ("Empty".to_string(), None),
                        ("Wrap".to_string(), Some(VclType::Int)),
                    ],
                },
            ],
            defs: vec![VclDef {
                id: DefId(0),
                name: "zero".to_string(),
                version: None,
                params: vec![],
                ret_ty: VclType::Int,
                requires: None,
                body: VclTerm::int_lit(0),
                origin: None,
            }],
        })
        .unwrap();

        // 1. T26: Nonexistent variant index 1 on Single { Only } must be rejected before MatchSplit,
        // and valid variant index 0 must also fail to prove 0 = 1. Both direct & JSON round-trip agree.
        for idx in [0usize, 1usize] {
            let stmt = VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(1));
            let pm = ProofModule {
                module_name: "t26_check".to_string(),
                helper_defs: vec![],
                lemmas: vec![],
                theorems: vec![TheoremDecl {
                    theorem_id: "zero::t26".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: stmt.clone(),
                    proof: ProofStep::MatchSplit {
                        scrutinee: VclTerm::Lit {
                            value: VclValue::Enum {
                                id: single_id,
                                variant_idx: idx,
                                payload: None,
                            },
                            origin: None,
                        },
                        arms: vec![MatchSplitArm {
                            pattern: VclPattern::EnumVariant {
                                enum_id: single_id,
                                variant_idx: 0,
                                payload: None,
                            },
                            eq_hyp_name: "h".to_string(),
                            proof: ProofStep::Contradiction {
                                hyp_a: Box::new(ProofStep::Assume("h".to_string())),
                                hyp_b: Box::new(ProofStep::Refl(VclTerm::int_lit(0))),
                                target: stmt,
                            },
                        }],
                    },
                }],
            };
            let direct = check_proof(&base_env, &pm, 2_000);
            let json = serde_json::to_string(&pm).unwrap();
            let decoded: ProofModule = serde_json::from_str(&json).unwrap();
            let rt = check_proof(&base_env, &decoded, 2_000);
            assert_eq!(direct, rt);
            assert!(direct.is_err(), "accepted 0 = 1 with Single variant {idx}");
            if idx == 1 {
                let err_msg = direct.unwrap_err().to_string();
                assert!(
                    err_msg.contains("Enum#0") && err_msg.contains("variant index"),
                    "expected Enum variant diagnostic, got: {err_msg}"
                );
            }
        }

        // 2. Positive single-variant MatchSplit proof: forall s: Single, s == Single::Only.
        let s_var = VarId(1);
        let only_lit = VclTerm::Lit {
            value: VclValue::Enum {
                id: single_id,
                variant_idx: 0,
                payload: None,
            },
            origin: None,
        };
        let valid_single_pm = ProofModule {
            module_name: "single_only_ok".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "zero::single_only".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![(s_var, "s".to_string(), VclType::Enum(single_id))],
                statement: VclProp::Eq(VclTerm::var(s_var), only_lit.clone()),
                proof: ProofStep::MatchSplit {
                    scrutinee: VclTerm::var(s_var),
                    arms: vec![MatchSplitArm {
                        pattern: VclPattern::EnumVariant {
                            enum_id: single_id,
                            variant_idx: 0,
                            payload: None,
                        },
                        eq_hyp_name: "hs".to_string(),
                        proof: ProofStep::Trans(
                            Box::new(ProofStep::Assume("hs".to_string())),
                            Box::new(ProofStep::EvalEq {
                                lhs: VclTerm::EnumLit {
                                    id: single_id,
                                    variant_idx: 0,
                                    payload: None,
                                    origin: None,
                                },
                                rhs: only_lit,
                            }),
                        ),
                    }],
                },
            }],
        };
        assert!(
            check_proof(&base_env, &valid_single_pm, 2_000).is_ok(),
            "valid single-variant MatchSplit must pass"
        );

        // 3. Valid disjoint-constructor Contradiction still works:
        //    Tagged::Empty == Tagged::Wrap(1) ==> 0 == 1
        let disjoint_pm = ProofModule {
            module_name: "disjoint_ok".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "zero::disjoint".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![],
                statement: VclProp::Implies(
                    Box::new(VclProp::Eq(
                        VclTerm::Lit {
                            value: VclValue::Enum {
                                id: opt_like_id,
                                variant_idx: 0,
                                payload: None,
                            },
                            origin: None,
                        },
                        VclTerm::Lit {
                            value: VclValue::Enum {
                                id: opt_like_id,
                                variant_idx: 1,
                                payload: Some(Box::new(VclValue::Int(BigInt::from(1)))),
                            },
                            origin: None,
                        },
                    )),
                    Box::new(VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(1))),
                ),
                proof: ProofStep::ImplIntro {
                    hyp_name: "h_bad".to_string(),
                    antecedent: VclProp::Eq(
                        VclTerm::Lit {
                            value: VclValue::Enum {
                                id: opt_like_id,
                                variant_idx: 0,
                                payload: None,
                            },
                            origin: None,
                        },
                        VclTerm::Lit {
                            value: VclValue::Enum {
                                id: opt_like_id,
                                variant_idx: 1,
                                payload: Some(Box::new(VclValue::Int(BigInt::from(1)))),
                            },
                            origin: None,
                        },
                    ),
                    body: Box::new(ProofStep::Contradiction {
                        hyp_a: Box::new(ProofStep::Assume("h_bad".to_string())),
                        hyp_b: Box::new(ProofStep::Refl(VclTerm::int_lit(0))),
                        target: VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(1)),
                    }),
                },
            }],
        };
        assert!(check_proof(&base_env, &disjoint_pm, 2_000).is_ok());

        // 4. Exhaustive invalid composite VclValues rejected across eval_closed, check_proof,
        //    helper_defs, and VclPattern::Lit.
        let mut bad_map_key_entry = BTreeMap::new();
        bad_map_key_entry.insert(VclValue::Bool(true), VclValue::Int(BigInt::from(1)));

        let mut bad_map_val_entry = BTreeMap::new();
        bad_map_val_entry.insert(VclValue::Int(BigInt::from(1)), VclValue::Bool(false));

        let invalid_values: Vec<(&str, VclValue, &str)> = vec![
            (
                "enum_oob",
                VclValue::Enum {
                    id: single_id,
                    variant_idx: 1,
                    payload: None,
                },
                "Enum#0",
            ),
            (
                "enum_unexpected_payload",
                VclValue::Enum {
                    id: opt_like_id,
                    variant_idx: 0,
                    payload: Some(Box::new(VclValue::Int(BigInt::from(1)))),
                },
                "Enum#1::0",
            ),
            (
                "enum_missing_payload",
                VclValue::Enum {
                    id: opt_like_id,
                    variant_idx: 1,
                    payload: None,
                },
                "Enum#1::1",
            ),
            (
                "enum_wrong_payload_ty",
                VclValue::Enum {
                    id: opt_like_id,
                    variant_idx: 1,
                    payload: Some(Box::new(VclValue::Bool(true))),
                },
                "Enum#1::1",
            ),
            (
                "struct_wrong_arity",
                VclValue::Struct {
                    id: pair_id,
                    fields: vec![VclValue::Int(BigInt::from(1))],
                },
                "Struct#0",
            ),
            (
                "struct_wrong_field_ty",
                VclValue::Struct {
                    id: pair_id,
                    fields: vec![
                        VclValue::Int(BigInt::from(1)),
                        VclValue::Int(BigInt::from(2)),
                    ],
                },
                "Struct#0 field #1",
            ),
            (
                "tuple_nested_bad_enum",
                VclValue::Tuple(vec![
                    VclValue::Int(BigInt::from(7)),
                    VclValue::Enum {
                        id: single_id,
                        variant_idx: 2,
                        payload: None,
                    },
                ]),
                "Tuple element #1",
            ),
            (
                "option_wrong_payload",
                VclValue::Option {
                    elem_ty: VclType::Int,
                    value: Some(Box::new(VclValue::Bool(false))),
                },
                "Option::Some",
            ),
            (
                "option_none_unknown_type",
                VclValue::Option {
                    elem_ty: VclType::Struct(StructId(99)),
                    value: None,
                },
                "unknown VCL struct",
            ),
            (
                "step_return_wrong_payload",
                VclValue::Step {
                    ret_ty: VclType::Int,
                    state_ty: VclType::Bool,
                    is_return: true,
                    payload: Box::new(VclValue::Bool(true)),
                },
                "Step::Return",
            ),
            (
                "step_continue_wrong_payload",
                VclValue::Step {
                    ret_ty: VclType::Int,
                    state_ty: VclType::Bool,
                    is_return: false,
                    payload: Box::new(VclValue::Int(BigInt::from(3))),
                },
                "Step::Continue",
            ),
            (
                "list_wrong_elem",
                VclValue::List {
                    elem_ty: VclType::Int,
                    items: vec![VclValue::Int(BigInt::from(1)), VclValue::Bool(true)],
                },
                "List element #1",
            ),
            (
                "map_empty_invalid_key_type",
                VclValue::Map {
                    key_ty: VclType::List(Box::new(VclType::Int)),
                    val_ty: VclType::Int,
                    entries: BTreeMap::new(),
                },
                "invalid Map key type",
            ),
            (
                "map_wrong_key_value",
                VclValue::Map {
                    key_ty: VclType::Int,
                    val_ty: VclType::Int,
                    entries: bad_map_key_entry,
                },
                "Map entry #0 key",
            ),
            (
                "map_wrong_val_value",
                VclValue::Map {
                    key_ty: VclType::Int,
                    val_ty: VclType::Int,
                    entries: bad_map_val_entry,
                },
                "Map entry #0 value",
            ),
        ];

        for (label, bad_val, expected_substr) in invalid_values {
            let lit = VclTerm::Lit {
                value: bad_val.clone(),
                origin: None,
            };
            // a) eval_closed must reject
            let err = eval_closed(&base_env, &lit, 100)
                .expect_err(&format!("eval_closed must reject {label}"));
            assert!(
                err.to_string().contains(expected_substr),
                "{label}: expected '{expected_substr}' in '{err}'"
            );

            // b) ProofModule Refl must reject (both direct & JSON round-trip)
            let pm = ProofModule {
                module_name: format!("bad_val_{label}"),
                helper_defs: vec![],
                lemmas: vec![],
                theorems: vec![TheoremDecl {
                    theorem_id: format!("zero::{label}"),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(lit.clone(), lit.clone()),
                    proof: ProofStep::Refl(lit.clone()),
                }],
            };
            let direct = check_proof(&base_env, &pm, 100);
            let json = serde_json::to_string(&pm).unwrap();
            let decoded: ProofModule = serde_json::from_str(&json).unwrap();
            assert_eq!(check_proof(&base_env, &decoded, 100), direct);
            assert!(direct.is_err(), "check_proof must reject {label}");

            // c) helper_defs embedding bad_val must be rejected
            let helper_pm = ProofModule {
                module_name: format!("bad_helper_{label}"),
                helper_defs: vec![VclDef {
                    id: DefId(10),
                    name: "bad_helper".to_string(),
                    version: None,
                    params: vec![],
                    ret_ty: bad_val.ty(),
                    requires: None,
                    body: lit.clone(),
                    origin: None,
                }],
                lemmas: vec![],
                theorems: vec![TheoremDecl {
                    theorem_id: format!("zero::helper_{label}"),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(0)),
                    proof: ProofStep::Refl(VclTerm::int_lit(0)),
                }],
            };
            assert!(
                check_proof(&base_env, &helper_pm, 100).is_err(),
                "helper_defs must reject {label}"
            );

            // d) VclPattern::Lit embedding bad_val in Match must be rejected
            let match_term = VclTerm::Match {
                scrutinee: Box::new(VclTerm::Lit {
                    value: VclValue::Enum {
                        id: single_id,
                        variant_idx: 0,
                        payload: None,
                    },
                    origin: None,
                }),
                arms: vec![
                    VclMatchArm {
                        pattern: VclPattern::Lit(bad_val),
                        guard: None,
                        body: VclTerm::int_lit(0),
                    },
                    VclMatchArm {
                        pattern: VclPattern::Wildcard,
                        guard: None,
                        body: VclTerm::int_lit(0),
                    },
                ],
                origin: None,
            };
            assert!(
                eval_closed(&base_env, &match_term, 100).is_err(),
                "VclPattern::Lit must reject {label}"
            );
        }

        // e) Specifically test VclPattern::Lit with matching outer type (`Single`) but invalid variant_idx 1!
        let bad_pat_match = VclTerm::Match {
            scrutinee: Box::new(VclTerm::Lit {
                value: VclValue::Enum {
                    id: single_id,
                    variant_idx: 0,
                    payload: None,
                },
                origin: None,
            }),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::Lit(VclValue::Enum {
                        id: single_id,
                        variant_idx: 1,
                        payload: None,
                    }),
                    guard: None,
                    body: VclTerm::int_lit(1),
                },
                VclMatchArm {
                    pattern: VclPattern::Wildcard,
                    guard: None,
                    body: VclTerm::int_lit(0),
                },
            ],
            origin: None,
        };
        let err = eval_closed(&base_env, &bad_pat_match, 100).unwrap_err();
        assert!(
            err.to_string().contains("Enum#0"),
            "VclPattern::Lit invalid enum variant must report Enum#0, got: {err}"
        );
    }

    // =========================================================================
    // K1.2 Stage A2: Fallible Fresh-Variable Allocator & Capture Avoidance (T27)
    // =========================================================================

    #[test]
    fn k1_2_stage_a2_t27_capture_avoidance_and_fresh_allocator() {
        use std::collections::{BTreeMap, BTreeSet};

        let env = admit_env(&VclEnv {
            enums: vec![VclEnumDecl {
                id: EnumId(0),
                name: "PairWrap".to_string(),
                variants: vec![(
                    "Both".to_string(),
                    Some(VclType::Tuple(vec![VclType::Int, VclType::Int])),
                )],
            }],
            defs: vec![
                VclDef {
                    id: DefId(0),
                    name: "zero".to_string(),
                    version: None,
                    params: vec![],
                    ret_ty: VclType::Int,
                    requires: None,
                    body: VclTerm::int_lit(0),
                    origin: None,
                },
                VclDef {
                    id: DefId(1),
                    name: "step_cont".to_string(),
                    version: None,
                    params: vec![
                        (VarId(1), "st".to_string(), VclType::Int),
                        (VarId(2), "el".to_string(), VclType::Int),
                    ],
                    ret_ty: VclType::Step {
                        ret_ty: Box::new(VclType::Int),
                        state_ty: Box::new(VclType::Int),
                    },
                    requires: None,
                    body: VclTerm::StepContinue {
                        ret_ty: VclType::Int,
                        state_ty: VclType::Int,
                        state: Box::new(bin(
                            VclBinOp::Add,
                            VclTerm::var(VarId(1)),
                            VclTerm::var(VarId(2)),
                        )),
                        origin: None,
                    },
                    origin: None,
                },
            ],
            ..Default::default()
        })
        .unwrap();

        // 1. Exact T27 exploit at VarId(2), VarId(u32::MAX - 1), and VarId(u32::MAX) — all rejected!
        for y in [VarId(2), VarId(u32::MAX - 1), VarId(u32::MAX)] {
            let x = VarId(1);
            let local = |body: VclTerm| VclTerm::Let {
                var: y,
                ty: VclType::Int,
                val: Box::new(VclTerm::int_lit(1)),
                body: Box::new(body),
                origin: None,
            };
            let lemma = LemmaDecl {
                name: "keep".to_string(),
                params: vec![(x, "x".to_string(), VclType::Int)],
                statement: VclProp::Eq(local(VclTerm::var(x)), VclTerm::var(x)),
                proof: ProofStep::StepReduce {
                    from: local(VclTerm::var(x)),
                    to: VclTerm::var(x),
                    rule: ReduceRule::LetBeta,
                },
            };
            let instance = ProofStep::ForallElim {
                forall_proof: Box::new(ProofStep::ForallIntro {
                    var: y,
                    ty: VclType::Int,
                    body: Box::new(ProofStep::UseLemma {
                        name: "keep".to_string(),
                        args: vec![VclTerm::var(y)],
                    }),
                }),
                witness: VclTerm::int_lit(0),
            };
            let beta = ProofStep::StepReduce {
                from: local(VclTerm::var(y)),
                to: VclTerm::int_lit(1),
                rule: ReduceRule::LetBeta,
            };
            let pm = ProofModule {
                module_name: format!("t27_{}", y.0),
                helper_defs: vec![],
                lemmas: vec![lemma.clone()],
                theorems: vec![TheoremDecl {
                    theorem_id: "zero::t27".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(1)),
                    proof: ProofStep::Trans(
                        Box::new(ProofStep::Sym(Box::new(instance.clone()))),
                        Box::new(beta),
                    ),
                }],
            };
            let direct = check_proof(&env, &pm, 20_000);
            let json = serde_json::to_string(&pm).unwrap();
            let decoded: ProofModule = serde_json::from_str(&json).unwrap();
            assert_eq!(check_proof(&env, &decoded, 20_000), direct);
            assert!(direct.is_err(), "T27 must reject 0=1 for {y:?}");

            // Valid non-capturing specialization at y = u32::MAX proves (let z = 1 in 0) = 0!
            let z = VarId(42);
            let expected_prop = VclProp::Eq(
                VclTerm::Let {
                    var: z,
                    ty: VclType::Int,
                    val: Box::new(VclTerm::int_lit(1)),
                    body: Box::new(VclTerm::int_lit(0)),
                    origin: None,
                },
                VclTerm::int_lit(0),
            );
            let ok_pm = ProofModule {
                module_name: format!("t27_ok_{}", y.0),
                helper_defs: vec![],
                lemmas: vec![lemma],
                theorems: vec![TheoremDecl {
                    theorem_id: "zero::t27_ok".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: expected_prop,
                    proof: instance,
                }],
            };
            assert!(
                check_proof(&env, &ok_pm, 20_000).is_ok(),
                "non-capturing instantiation at {y:?} must succeed"
            );
        }

        // 2. Bounded FreshVarAllocator exhaustion returns Err instead of colliding or panicking.
        let mut alloc = crate::proof::FreshVarAllocator::with_max_id(
            BTreeSet::from([VarId(0), VarId(2), VarId(3)]),
            3,
        );
        assert_eq!(alloc.alloc().unwrap(), VarId(1));
        assert!(
            matches!(alloc.alloc(), Err(KernelError::ProofRejected { .. })),
            "exhausted allocator must fail cleanly"
        );

        // 3. Consecutive allocations at u32::MAX - 1 and u32::MAX:
        //    (a) FoldUntilCons needs 2 fresh pattern binders when term already uses u32::MAX - 1 and u32::MAX.
        let h_max = VarId(u32::MAX - 1);
        let t_max = VarId(u32::MAX);
        let fold_from = VclTerm::FoldUntil {
            coll: Box::new(VclTerm::list_cons(VclTerm::var(h_max), VclTerm::var(t_max))),
            init: Box::new(VclTerm::int_lit(0)),
            step_def: DefId(1),
            env_args: vec![],
            origin: None,
        };
        let fold_to = VclTerm::Match {
            scrutinee: Box::new(VclTerm::Call {
                callee: DefId(1),
                args: vec![VclTerm::int_lit(0), VclTerm::var(h_max)],
                origin: None,
            }),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(VarId(10)))),
                    guard: None,
                    body: VclTerm::StepReturn {
                        ret_ty: VclType::Int,
                        state_ty: VclType::Int,
                        value: Box::new(VclTerm::var(VarId(10))),
                        origin: None,
                    },
                },
                VclMatchArm {
                    pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(VarId(11)))),
                    guard: None,
                    body: VclTerm::FoldUntil {
                        coll: Box::new(VclTerm::var(t_max)),
                        init: Box::new(VclTerm::var(VarId(11))),
                        step_def: DefId(1),
                        env_args: vec![],
                        origin: None,
                    },
                },
            ],
            origin: None,
        };
        let fold_pm = ProofModule {
            module_name: "fold_max_ids".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "step_cont::fold_max".to_string(),
                target_def: DefId(1),
                expected_target_digest: None,
                params: vec![
                    (h_max, "h".to_string(), VclType::Int),
                    (
                        t_max,
                        "t".to_string(),
                        VclType::List(Box::new(VclType::Int)),
                    ),
                ],
                statement: VclProp::Eq(fold_from.clone(), fold_to.clone()),
                proof: ProofStep::StepReduce {
                    from: fold_from,
                    to: fold_to,
                    rule: ReduceRule::FoldUntilCons,
                },
            }],
        };
        assert!(
            check_proof(&env, &fold_pm, 2_000).is_ok(),
            "FoldUntilCons must allocate two distinct fresh vars even at u32::MAX"
        );

        //    (b) MatchSplit with two wildcards in a tuple payload when outer scope has u32::MAX - 1 & u32::MAX.
        let p_max = VarId(u32::MAX);
        let dummy_max_m1 = VarId(u32::MAX - 1);
        let ms_pm = ProofModule {
            module_name: "match_split_two_wildcards_max".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "zero::ms_wildcards".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![
                    (p_max, "p".to_string(), VclType::Enum(EnumId(0))),
                    (dummy_max_m1, "d".to_string(), VclType::Int),
                ],
                statement: VclProp::Eq(VclTerm::var(dummy_max_m1), VclTerm::var(dummy_max_m1)),
                proof: ProofStep::MatchSplit {
                    scrutinee: VclTerm::var(p_max),
                    arms: vec![MatchSplitArm {
                        pattern: VclPattern::EnumVariant {
                            enum_id: EnumId(0),
                            variant_idx: 0,
                            payload: Some(Box::new(VclPattern::Tuple(vec![
                                VclPattern::Wildcard,
                                VclPattern::Wildcard,
                            ]))),
                        },
                        eq_hyp_name: "hp".to_string(),
                        proof: ProofStep::Refl(VclTerm::var(dummy_max_m1)),
                    }],
                },
            }],
        };
        assert!(
            check_proof(&env, &ms_pm, 2_000).is_ok(),
            "MatchSplit with two wildcards must allocate distinct fresh vars at u32::MAX"
        );

        // 4. Nested let / forall / tuple-match simultaneous capture-avoiding substitution
        //    and alpha-equivalence + free-variable preservation property checks.
        let a = VarId(u32::MAX - 1);
        let b = VarId(u32::MAX);
        let c = VarId(5);

        // Nested let shadowing same binder b = u32::MAX twice + tuple match binding (a, b)
        let nested_term = VclTerm::Let {
            var: b,
            ty: VclType::Int,
            val: Box::new(VclTerm::var(a)),
            body: Box::new(VclTerm::Let {
                var: b,
                ty: VclType::Int,
                val: Box::new(bin(VclBinOp::Add, VclTerm::var(b), VclTerm::var(c))),
                body: Box::new(VclTerm::Match {
                    scrutinee: Box::new(VclTerm::TupleLit {
                        items: vec![VclTerm::var(b), VclTerm::var(c)],
                        origin: None,
                    }),
                    arms: vec![VclMatchArm {
                        pattern: VclPattern::Tuple(vec![VclPattern::Bind(a), VclPattern::Bind(b)]),
                        guard: Some(bin(VclBinOp::Eq, VclTerm::var(a), VclTerm::var(c))),
                        body: bin(
                            VclBinOp::Add,
                            bin(VclBinOp::Add, VclTerm::var(a), VclTerm::var(b)),
                            VclTerm::var(c),
                        ),
                    }],
                    origin: None,
                }),
                origin: None,
            }),
            origin: None,
        };

        // Alpha-equivalent variant with different bound VarIds
        let nested_term_alpha = VclTerm::Let {
            var: VarId(100),
            ty: VclType::Int,
            val: Box::new(VclTerm::var(a)),
            body: Box::new(VclTerm::Let {
                var: VarId(101),
                ty: VclType::Int,
                val: Box::new(bin(
                    VclBinOp::Add,
                    VclTerm::var(VarId(100)),
                    VclTerm::var(c),
                )),
                body: Box::new(VclTerm::Match {
                    scrutinee: Box::new(VclTerm::TupleLit {
                        items: vec![VclTerm::var(VarId(101)), VclTerm::var(c)],
                        origin: None,
                    }),
                    arms: vec![VclMatchArm {
                        pattern: VclPattern::Tuple(vec![
                            VclPattern::Bind(VarId(102)),
                            VclPattern::Bind(VarId(103)),
                        ]),
                        guard: Some(bin(VclBinOp::Eq, VclTerm::var(VarId(102)), VclTerm::var(c))),
                        body: bin(
                            VclBinOp::Add,
                            bin(
                                VclBinOp::Add,
                                VclTerm::var(VarId(102)),
                                VclTerm::var(VarId(103)),
                            ),
                            VclTerm::var(c),
                        ),
                    }],
                    origin: None,
                }),
                origin: None,
            }),
            origin: None,
        };
        assert!(terms_alpha_eq(&nested_term, &nested_term_alpha));

        // Simultaneous substitution swapping/introducing free a & b into scope with binders a & b!
        let mut subst = BTreeMap::new();
        subst.insert(c, bin(VclBinOp::Add, VclTerm::var(a), VclTerm::var(b)));
        subst.insert(a, VclTerm::var(b));

        let res1 = try_subst_term_many(&nested_term, &subst).unwrap();
        let res2 = try_subst_term_many(&nested_term_alpha, &subst).unwrap();
        assert!(
            terms_alpha_eq(&res1, &res2),
            "substitution must preserve alpha-equivalence across nested binders at u32::MAX"
        );

        // Nested Forall substitution with u32::MAX binder
        let forall_prop = VclProp::Forall {
            var: b,
            ty: VclType::Int,
            body: Box::new(VclProp::Forall {
                var: a,
                ty: VclType::Int,
                body: Box::new(VclProp::Eq(
                    bin(VclBinOp::Add, VclTerm::var(a), VclTerm::var(b)),
                    VclTerm::var(c),
                )),
            }),
        };
        let forall_prop_alpha = VclProp::Forall {
            var: VarId(200),
            ty: VclType::Int,
            body: Box::new(VclProp::Forall {
                var: VarId(201),
                ty: VclType::Int,
                body: Box::new(VclProp::Eq(
                    bin(
                        VclBinOp::Add,
                        VclTerm::var(VarId(201)),
                        VclTerm::var(VarId(200)),
                    ),
                    VclTerm::var(c),
                )),
            }),
        };
        assert!(props_alpha_eq(&forall_prop, &forall_prop_alpha));
        let p_res1 = try_subst_prop_many(&forall_prop, &subst).unwrap();
        let p_res2 = try_subst_prop_many(&forall_prop_alpha, &subst).unwrap();
        assert!(
            props_alpha_eq(&p_res1, &p_res2),
            "forall substitution must preserve alpha-equivalence without capture at u32::MAX"
        );
        // Verify inner RHS is NOT captured: instantiating both outer foralls at 0 must still have
        // RHS equal to `a + b` (not `0 + 0`)!
        if let VclProp::Forall {
            var: b_new,
            body: b1,
            ..
        } = &p_res1
            && let VclProp::Forall {
                var: a_new,
                body: b2,
                ..
            } = b1.as_ref()
        {
            assert_ne!(*b_new, b);
            assert_ne!(*b_new, a);
            assert_ne!(*a_new, a);
            assert_ne!(*a_new, b);
            assert_ne!(*a_new, *b_new);
            assert_eq!(
                **b2,
                VclProp::Eq(
                    bin(VclBinOp::Add, VclTerm::var(*a_new), VclTerm::var(*b_new)),
                    bin(VclBinOp::Add, VclTerm::var(a), VclTerm::var(b)),
                )
            );
        } else {
            panic!("expected nested Forall");
        }
    }

    // =========================================================================
    // K1.2 Stage B1-B4: Domain, Shadowing, and Strict Evaluation (T30-T33)
    // =========================================================================

    #[test]
    fn k1_2_stage_b_preconditions_shadowing_and_strict_eval_t30_to_t33() {
        let x = VarId(1);
        let y = VarId(2);

        // --- T30 & T31: literal disequality precondition `requires x != 1` ---
        let f_ne_1 = VclDef {
            id: DefId(0),
            name: "f".to_string(),
            version: None,
            params: vec![(x, "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: Some(bin(VclBinOp::Ne, VclTerm::var(x), VclTerm::int_lit(1))),
            body: VclTerm::var(x),
            origin: None,
        };
        let make_caller = |arg: VclTerm| VclDef {
            id: DefId(1),
            name: "g".to_string(),
            version: None,
            params: vec![],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Let {
                var: y,
                ty: VclType::Int,
                val: Box::new(VclTerm::Call {
                    callee: DefId(0),
                    args: vec![arg],
                    origin: None,
                }),
                body: Box::new(VclTerm::int_lit(7)),
                origin: None,
            },
            origin: None,
        };

        // T30: g() calling f(1) must be rejected by admit_env with UnresolvedCalleePrecondition
        let t30 = admit_env(&VclEnv {
            defs: vec![f_ne_1.clone(), make_caller(VclTerm::int_lit(1))],
            ..Default::default()
        });
        assert!(matches!(
            t30,
            Err(KernelError::UnresolvedCalleePrecondition { ref caller, ref callee, .. })
                if caller == "g" && callee == "f"
        ));

        // T31: g() calling f(2) must be admitted and evaluate to 7
        let t31_env = admit_env(&VclEnv {
            defs: vec![f_ne_1.clone(), make_caller(VclTerm::int_lit(2))],
            ..Default::default()
        })
        .expect("2 != 1 must satisfy requires x != 1");
        let (val, _) = eval_closed(
            &t31_env,
            &VclTerm::Call {
                callee: DefId(1),
                args: vec![],
                origin: None,
            },
            1_000,
        )
        .unwrap();
        assert_eq!(val, VclValue::Int(BigInt::from(7)));

        // Syntactically distinct symbolic terms must NOT satisfy `!=`!
        let f_two_ne = VclDef {
            id: DefId(0),
            name: "f_ne".to_string(),
            version: None,
            params: vec![
                (x, "x".to_string(), VclType::Int),
                (y, "y".to_string(), VclType::Int),
            ],
            ret_ty: VclType::Int,
            requires: Some(bin(VclBinOp::Ne, VclTerm::var(x), VclTerm::var(y))),
            body: VclTerm::var(x),
            origin: None,
        };
        let g_sym = VclDef {
            id: DefId(1),
            name: "g_sym".to_string(),
            version: None,
            params: vec![
                (x, "a".to_string(), VclType::Int),
                (y, "b".to_string(), VclType::Int),
            ],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::var(x), VclTerm::var(y)],
                origin: None,
            },
            origin: None,
        };
        assert!(matches!(
            admit_env(&VclEnv {
                defs: vec![f_two_ne, g_sym],
                ..Default::default()
            }),
            Err(KernelError::UnresolvedCalleePrecondition { .. })
        ));

        // Caller/callee VarId namespace collision on non-canonical Match arg must NOT discharge requires!
        let f_nz = VclDef {
            id: DefId(0),
            name: "f_nz".to_string(),
            version: None,
            params: vec![(x, "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: Some(bin(VclBinOp::Ne, VclTerm::var(x), VclTerm::int_lit(0))),
            body: bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::var(x)),
            origin: None,
        };
        let g_collision = VclDef {
            id: DefId(1),
            name: "g_coll".to_string(),
            version: None,
            params: vec![(x, "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: Some(bin(VclBinOp::Ne, VclTerm::var(x), VclTerm::int_lit(0))),
            body: VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::Match {
                    scrutinee: Box::new(VclTerm::int_lit(0)),
                    arms: vec![VclMatchArm {
                        pattern: VclPattern::Wildcard,
                        guard: None,
                        body: VclTerm::int_lit(0),
                    }],
                    origin: None,
                }],
                origin: None,
            },
            origin: None,
        };
        assert!(matches!(
            admit_env(&VclEnv {
                defs: vec![f_nz, g_collision],
                ..Default::default()
            }),
            Err(KernelError::UnresolvedCalleePrecondition { .. })
        ));

        // --- T32: Lexical shadowing isolation in Match, Let, aliases, and guards ---
        let make_shadow_def = |body: VclTerm| VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "shadow".to_string(),
                version: None,
                params: vec![(x, "x".to_string(), VclType::Int)],
                ret_ty: VclType::Int,
                requires: Some(bin(VclBinOp::Ne, VclTerm::var(x), VclTerm::int_lit(0))),
                body,
                origin: None,
            }],
            ..Default::default()
        };

        // (a) Exact T32: match 0 { x => 1 / x }
        let t32_match = VclTerm::Match {
            scrutinee: Box::new(VclTerm::int_lit(0)),
            arms: vec![VclMatchArm {
                pattern: VclPattern::Bind(x),
                guard: None,
                body: bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::var(x)),
            }],
            origin: None,
        };
        assert!(matches!(
            admit_env(&make_shadow_def(t32_match)),
            Err(KernelError::UnresolvedDomainCheck { op: "div", .. })
        ));

        // (b) let x = 0 in 1 / x
        let t32_let = VclTerm::Let {
            var: x,
            ty: VclType::Int,
            val: Box::new(VclTerm::int_lit(0)),
            body: Box::new(bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::var(x))),
            origin: None,
        };
        assert!(matches!(
            admit_env(&make_shadow_def(t32_let)),
            Err(KernelError::UnresolvedDomainCheck { op: "div", .. })
        ));

        // (c) Self-referential shadowing: let x = x - 1 in 1 / x
        let t32_self_let = VclTerm::Let {
            var: x,
            ty: VclType::Int,
            val: Box::new(bin(VclBinOp::Sub, VclTerm::var(x), VclTerm::int_lit(1))),
            body: Box::new(bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::var(x))),
            origin: None,
        };
        assert!(matches!(
            admit_env(&make_shadow_def(t32_self_let)),
            Err(KernelError::UnresolvedDomainCheck { op: "div", .. })
        ));

        // (d) Alias invalidation when shadowed: let y = x in (let x = 0 in 1 / y)
        let t32_alias = VclTerm::Let {
            var: y,
            ty: VclType::Int,
            val: Box::new(VclTerm::var(x)),
            body: Box::new(VclTerm::Let {
                var: x,
                ty: VclType::Int,
                val: Box::new(VclTerm::int_lit(0)),
                body: Box::new(bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::var(y))),
                origin: None,
            }),
            origin: None,
        };
        assert!(matches!(
            admit_env(&make_shadow_def(t32_alias)),
            Err(KernelError::UnresolvedDomainCheck { op: "div", .. })
        ));

        // (e) Guard cannot inherit outer x != 0 when arm binds x
        let t32_guard = VclTerm::Match {
            scrutinee: Box::new(VclTerm::int_lit(0)),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::Bind(x),
                    guard: Some(bin(
                        VclBinOp::Eq,
                        bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::var(x)),
                        VclTerm::int_lit(1),
                    )),
                    body: VclTerm::int_lit(0),
                },
                VclMatchArm {
                    pattern: VclPattern::Wildcard,
                    guard: None,
                    body: VclTerm::int_lit(0),
                },
            ],
            origin: None,
        };
        assert!(matches!(
            admit_env(&make_shadow_def(t32_guard)),
            Err(KernelError::UnresolvedDomainCheck { op: "div", .. })
        ));

        // (f) Valid inner guard `x != 0` DOES justify dividing by inner x
        let valid_guard = VclTerm::Match {
            scrutinee: Box::new(VclTerm::int_lit(0)),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::Bind(x),
                    guard: Some(bin(VclBinOp::Ne, VclTerm::var(x), VclTerm::int_lit(0))),
                    body: bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::var(x)),
                },
                VclMatchArm {
                    pattern: VclPattern::Wildcard,
                    guard: None,
                    body: VclTerm::int_lit(0),
                },
            ],
            origin: None,
        };
        assert!(admit_env(&make_shadow_def(valid_guard)).is_ok());

        // --- T33: Strict evaluation alignment in proofs + short-circuit control ---
        let seven_env = admit_env(&VclEnv {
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
            ..Default::default()
        })
        .unwrap();

        let call_seven = VclTerm::Call {
            callee: DefId(0),
            args: vec![],
            origin: None,
        };
        let div_zero = bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::int_lit(0));
        let strict_let = VclTerm::Let {
            var: x,
            ty: VclType::Int,
            val: Box::new(div_zero.clone()),
            body: Box::new(call_seven.clone()),
            origin: None,
        };

        // T33 route 1: LetBeta + DefUnfold must be rejected
        let t33_let_beta = ProofModule {
            module_name: "t33_let_beta".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "seven::t33_beta".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![],
                statement: VclProp::Eq(strict_let.clone(), VclTerm::int_lit(7)),
                proof: ProofStep::Trans(
                    Box::new(ProofStep::StepReduce {
                        from: strict_let.clone(),
                        to: call_seven.clone(),
                        rule: ReduceRule::LetBeta,
                    }),
                    Box::new(ProofStep::DefUnfold {
                        callee: DefId(0),
                        args: vec![],
                        precond_proofs: vec![],
                    }),
                ),
            }],
        };
        assert!(check_proof(&seven_env, &t33_let_beta, 5_000).is_err());

        // T33 route 2: EvalEq must also be rejected
        let t33_eval_eq = ProofModule {
            module_name: "t33_eval_eq".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "seven::t33_eval".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![],
                statement: VclProp::Eq(strict_let.clone(), VclTerm::int_lit(7)),
                proof: ProofStep::EvalEq {
                    lhs: strict_let,
                    rhs: VclTerm::int_lit(7),
                },
            }],
        };
        assert!(check_proof(&seven_env, &t33_eval_eq, 5_000).is_err());

        // Additional strictness traps: Refl(1/0), LinearArith((1/0)+1 == 1+(1/0)),
        // ForallElim/UseLemma with 1/0, TupleProj((7, 1/0).0), MatchCtor(match 1/0 { _ => 7 }).
        let strict_traps: Vec<(&str, Vec<LemmaDecl>, VclProp, ProofStep)> = vec![
            (
                "refl_div_zero",
                vec![],
                VclProp::Eq(div_zero.clone(), div_zero.clone()),
                ProofStep::Refl(div_zero.clone()),
            ),
            (
                "lia_div_zero_atom",
                vec![],
                VclProp::Eq(
                    bin(VclBinOp::Add, div_zero.clone(), VclTerm::int_lit(1)),
                    bin(VclBinOp::Add, VclTerm::int_lit(1), div_zero.clone()),
                ),
                ProofStep::LinearArith {
                    goal: VclProp::Eq(
                        bin(VclBinOp::Add, div_zero.clone(), VclTerm::int_lit(1)),
                        bin(VclBinOp::Add, VclTerm::int_lit(1), div_zero.clone()),
                    ),
                    hyps: vec![],
                },
            ),
            (
                "tuple_proj_strict",
                vec![],
                VclProp::Eq(
                    VclTerm::TupleProj {
                        tuple: Box::new(VclTerm::TupleLit {
                            items: vec![VclTerm::int_lit(7), div_zero.clone()],
                            origin: None,
                        }),
                        index: 0,
                        origin: None,
                    },
                    VclTerm::int_lit(7),
                ),
                ProofStep::StepReduce {
                    from: VclTerm::TupleProj {
                        tuple: Box::new(VclTerm::TupleLit {
                            items: vec![VclTerm::int_lit(7), div_zero.clone()],
                            origin: None,
                        }),
                        index: 0,
                        origin: None,
                    },
                    to: VclTerm::int_lit(7),
                    rule: ReduceRule::TupleProj,
                },
            ),
            (
                "match_ctor_strict",
                vec![],
                VclProp::Eq(
                    VclTerm::Match {
                        scrutinee: Box::new(div_zero.clone()),
                        arms: vec![VclMatchArm {
                            pattern: VclPattern::Wildcard,
                            guard: None,
                            body: VclTerm::int_lit(7),
                        }],
                        origin: None,
                    },
                    VclTerm::int_lit(7),
                ),
                ProofStep::StepReduce {
                    from: VclTerm::Match {
                        scrutinee: Box::new(div_zero.clone()),
                        arms: vec![VclMatchArm {
                            pattern: VclPattern::Wildcard,
                            guard: None,
                            body: VclTerm::int_lit(7),
                        }],
                        origin: None,
                    },
                    to: VclTerm::int_lit(7),
                    rule: ReduceRule::MatchCtor,
                },
            ),
            (
                "use_lemma_div_zero_arg",
                vec![LemmaDecl {
                    name: "const7".to_string(),
                    params: vec![(x, "x".to_string(), VclType::Int)],
                    statement: VclProp::Eq(
                        VclTerm::Let {
                            var: y,
                            ty: VclType::Int,
                            val: Box::new(VclTerm::var(x)),
                            body: Box::new(VclTerm::int_lit(7)),
                            origin: None,
                        },
                        VclTerm::int_lit(7),
                    ),
                    proof: ProofStep::StepReduce {
                        from: VclTerm::Let {
                            var: y,
                            ty: VclType::Int,
                            val: Box::new(VclTerm::var(x)),
                            body: Box::new(VclTerm::int_lit(7)),
                            origin: None,
                        },
                        to: VclTerm::int_lit(7),
                        rule: ReduceRule::LetBeta,
                    },
                }],
                VclProp::Eq(
                    VclTerm::Let {
                        var: y,
                        ty: VclType::Int,
                        val: Box::new(div_zero.clone()),
                        body: Box::new(VclTerm::int_lit(7)),
                        origin: None,
                    },
                    VclTerm::int_lit(7),
                ),
                ProofStep::UseLemma {
                    name: "const7".to_string(),
                    args: vec![div_zero.clone()],
                },
            ),
            (
                "impl_intro_undefined_ant",
                vec![],
                VclProp::Implies(
                    Box::new(VclProp::Eq(div_zero.clone(), VclTerm::int_lit(0))),
                    Box::new(VclProp::Eq(VclTerm::int_lit(7), VclTerm::int_lit(7))),
                ),
                ProofStep::ImplIntro {
                    hyp_name: "h".to_string(),
                    antecedent: VclProp::Eq(div_zero.clone(), VclTerm::int_lit(0)),
                    body: Box::new(ProofStep::Refl(VclTerm::int_lit(7))),
                },
            ),
        ];
        for (name, lemmas, stmt, proof) in strict_traps {
            let pm = ProofModule {
                module_name: name.to_string(),
                helper_defs: vec![],
                lemmas,
                theorems: vec![TheoremDecl {
                    theorem_id: format!("seven::{name}"),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: stmt,
                    proof,
                }],
            };
            assert!(
                check_proof(&seven_env, &pm, 5_000).is_err(),
                "strict trap '{name}' must be rejected by check_proof"
            );
        }

        // Control: `if false then 1 / 0 else 7` MUST pass admit_env, eval_closed (== 7),
        // AND check_proof (both IfFalse and EvalEq)!
        let if_false_term = VclTerm::If {
            cond: Box::new(VclTerm::bool_lit(false)),
            then_branch: Box::new(div_zero.clone()),
            else_branch: Box::new(VclTerm::int_lit(7)),
            origin: None,
        };
        let sc_env = admit_env(&VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "sc".to_string(),
                version: None,
                params: vec![],
                ret_ty: VclType::Int,
                requires: None,
                body: if_false_term.clone(),
                origin: None,
            }],
            ..Default::default()
        })
        .expect("if false then 1/0 else 7 must be admitted");
        let (sc_val, _) = eval_closed(&sc_env, &if_false_term, 1_000).unwrap();
        assert_eq!(sc_val, VclValue::Int(BigInt::from(7)));

        let sc_pm = ProofModule {
            module_name: "short_circuit_ok".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![
                TheoremDecl {
                    theorem_id: "sc::if_false_reduce".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(if_false_term.clone(), VclTerm::int_lit(7)),
                    proof: ProofStep::StepReduce {
                        from: if_false_term.clone(),
                        to: VclTerm::int_lit(7),
                        rule: ReduceRule::IfFalse,
                    },
                },
                TheoremDecl {
                    theorem_id: "sc::if_false_eval".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(if_false_term.clone(), VclTerm::int_lit(7)),
                    proof: ProofStep::EvalEq {
                        lhs: if_false_term,
                        rhs: VclTerm::int_lit(7),
                    },
                },
                TheoremDecl {
                    theorem_id: "sc::and_false".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(
                        VclTerm::and_short_circuit(
                            VclTerm::bool_lit(false),
                            bin(VclBinOp::Eq, div_zero.clone(), VclTerm::int_lit(0)),
                            None,
                        ),
                        VclTerm::bool_lit(false),
                    ),
                    proof: ProofStep::StepReduce {
                        from: VclTerm::and_short_circuit(
                            VclTerm::bool_lit(false),
                            bin(VclBinOp::Eq, div_zero.clone(), VclTerm::int_lit(0)),
                            None,
                        ),
                        to: VclTerm::bool_lit(false),
                        rule: ReduceRule::IfFalse,
                    },
                },
                TheoremDecl {
                    theorem_id: "sc::or_true".to_string(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(
                        VclTerm::or_short_circuit(
                            VclTerm::bool_lit(true),
                            bin(VclBinOp::Eq, div_zero.clone(), VclTerm::int_lit(0)),
                            None,
                        ),
                        VclTerm::bool_lit(true),
                    ),
                    proof: ProofStep::StepReduce {
                        from: VclTerm::or_short_circuit(
                            VclTerm::bool_lit(true),
                            bin(VclBinOp::Eq, div_zero, VclTerm::int_lit(0)),
                            None,
                        ),
                        to: VclTerm::bool_lit(true),
                        rule: ReduceRule::IfTrue,
                    },
                },
            ],
        };
        assert!(check_proof(&sc_env, &sc_pm, 5_000).is_ok());
    }

    // =========================================================================
    // K1.2 Stage B5: Differential Soundness Suite (`check_proof` vs `eval_closed`)
    // =========================================================================

    #[test]
    fn k1_2_stage_b5_differential_check_proof_vs_eval_closed() {
        let pair_id = StructId(0);
        let res_id = EnumId(0);
        let x = VarId(1);
        let y = VarId(2);
        let k = VarId(3);
        let v = VarId(4);

        let env = admit_env(&VclEnv {
            source_policy_digest: None,
            structs: vec![VclStructDecl {
                id: pair_id,
                name: "Pair".to_string(),
                fields: vec![
                    ("fst".to_string(), VclType::Int),
                    ("snd".to_string(), VclType::Int),
                ],
            }],
            enums: vec![VclEnumDecl {
                id: res_id,
                name: "Res".to_string(),
                variants: vec![
                    ("Ok".to_string(), Some(VclType::Int)),
                    ("Err".to_string(), None),
                ],
            }],
            defs: vec![
                VclDef {
                    id: DefId(0),
                    name: "inc".to_string(),
                    version: None,
                    params: vec![(x, "x".to_string(), VclType::Int)],
                    ret_ty: VclType::Int,
                    requires: None,
                    body: bin(VclBinOp::Add, VclTerm::var(x), VclTerm::int_lit(1)),
                    origin: None,
                },
                VclDef {
                    id: DefId(1),
                    name: "nonneg_pred".to_string(),
                    version: None,
                    params: vec![(x, "x".to_string(), VclType::Int)],
                    ret_ty: VclType::Bool,
                    requires: None,
                    body: bin(VclBinOp::Ge, VclTerm::var(x), VclTerm::int_lit(0)),
                    origin: None,
                },
                VclDef {
                    id: DefId(2),
                    name: "add_acc".to_string(),
                    version: None,
                    params: vec![
                        (x, "acc".to_string(), VclType::Int),
                        (y, "el".to_string(), VclType::Int),
                    ],
                    ret_ty: VclType::Int,
                    requires: None,
                    body: bin(VclBinOp::Add, VclTerm::var(x), VclTerm::var(y)),
                    origin: None,
                },
                VclDef {
                    id: DefId(3),
                    name: "bump_val".to_string(),
                    version: None,
                    params: vec![
                        (k, "k".to_string(), VclType::Int),
                        (v, "v".to_string(), VclType::Int),
                    ],
                    ret_ty: VclType::Int,
                    requires: None,
                    body: bin(VclBinOp::Add, VclTerm::var(v), VclTerm::int_lit(10)),
                    origin: None,
                },
                VclDef {
                    id: DefId(4),
                    name: "ne_one".to_string(),
                    version: None,
                    params: vec![(x, "x".to_string(), VclType::Int)],
                    ret_ty: VclType::Int,
                    requires: Some(bin(VclBinOp::Ne, VclTerm::var(x), VclTerm::int_lit(1))),
                    body: bin(VclBinOp::Mul, VclTerm::var(x), VclTerm::int_lit(2)),
                    origin: None,
                },
            ],
        })
        .unwrap();

        let empty_list = VclTerm::ListLit {
            elem_ty: VclType::Int,
            items: vec![],
            origin: None,
        };
        let empty_map = VclTerm::MapLit {
            key_ty: VclType::Int,
            val_ty: VclType::Int,
            entries: vec![],
            origin: None,
        };
        let div0 = bin(VclBinOp::Div, VclTerm::int_lit(1), VclTerm::int_lit(0));
        let mod0 = bin(VclBinOp::Mod, VclTerm::int_lit(5), VclTerm::int_lit(0));
        let cons_neg = VclTerm::list_cons(
            VclTerm::int_lit(-3),
            VclTerm::ListLit {
                elem_ty: VclType::Int,
                items: vec![VclTerm::int_lit(0), VclTerm::int_lit(4)],
                origin: None,
            },
        );
        let map_one = VclTerm::Container {
            op: VclContainerOp::MapSet {
                map: Box::new(empty_map.clone()),
                key: Box::new(VclTerm::int_lit(1)),
                val: Box::new(VclTerm::int_lit(-5)),
            },
            origin: None,
        };

        // Mix of valid closed reductions AND invalid/stuck candidates.
        // Invariant checked on EVERY entry:
        //   - If check_proof accepts Eq(lhs, rhs), BOTH eval_closed(lhs) and eval_closed(rhs)
        //     MUST succeed and return the EXACT same VclValue!
        //   - If eval_closed(lhs) or eval_closed(rhs) is StuckDomainError / PreconditionViolated,
        //     check_proof MUST reject!
        let cases: Vec<(&str, VclTerm, VclTerm, ProofStep, bool)> = vec![
            (
                "let_beta_neg",
                VclTerm::Let {
                    var: x,
                    ty: VclType::Int,
                    val: Box::new(VclTerm::int_lit(-7)),
                    body: Box::new(bin(VclBinOp::Add, VclTerm::var(x), VclTerm::int_lit(7))),
                    origin: None,
                },
                bin(VclBinOp::Add, VclTerm::int_lit(-7), VclTerm::int_lit(7)),
                ProofStep::StepReduce {
                    from: VclTerm::Let {
                        var: x,
                        ty: VclType::Int,
                        val: Box::new(VclTerm::int_lit(-7)),
                        body: Box::new(bin(VclBinOp::Add, VclTerm::var(x), VclTerm::int_lit(7))),
                        origin: None,
                    },
                    to: bin(VclBinOp::Add, VclTerm::int_lit(-7), VclTerm::int_lit(7)),
                    rule: ReduceRule::LetBeta,
                },
                true,
            ),
            (
                "if_true_sc",
                VclTerm::If {
                    cond: Box::new(VclTerm::bool_lit(true)),
                    then_branch: Box::new(VclTerm::int_lit(0)),
                    else_branch: Box::new(div0.clone()),
                    origin: None,
                },
                VclTerm::int_lit(0),
                ProofStep::StepReduce {
                    from: VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(true)),
                        then_branch: Box::new(VclTerm::int_lit(0)),
                        else_branch: Box::new(div0.clone()),
                        origin: None,
                    },
                    to: VclTerm::int_lit(0),
                    rule: ReduceRule::IfTrue,
                },
                true,
            ),
            (
                "if_false_sc",
                VclTerm::If {
                    cond: Box::new(VclTerm::bool_lit(false)),
                    then_branch: Box::new(mod0.clone()),
                    else_branch: Box::new(VclTerm::int_lit(-1)),
                    origin: None,
                },
                VclTerm::int_lit(-1),
                ProofStep::StepReduce {
                    from: VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(false)),
                        then_branch: Box::new(mod0.clone()),
                        else_branch: Box::new(VclTerm::int_lit(-1)),
                        origin: None,
                    },
                    to: VclTerm::int_lit(-1),
                    rule: ReduceRule::IfFalse,
                },
                true,
            ),
            (
                "nested_match_ctor",
                VclTerm::Match {
                    scrutinee: Box::new(VclTerm::EnumLit {
                        id: res_id,
                        variant_idx: 0,
                        payload: Some(Box::new(VclTerm::int_lit(-4))),
                        origin: None,
                    }),
                    arms: vec![
                        VclMatchArm {
                            pattern: VclPattern::EnumVariant {
                                enum_id: res_id,
                                variant_idx: 1,
                                payload: None,
                            },
                            guard: None,
                            body: VclTerm::int_lit(0),
                        },
                        VclMatchArm {
                            pattern: VclPattern::EnumVariant {
                                enum_id: res_id,
                                variant_idx: 0,
                                payload: Some(Box::new(VclPattern::Bind(x))),
                            },
                            guard: None,
                            body: bin(VclBinOp::Add, VclTerm::var(x), VclTerm::int_lit(10)),
                        },
                    ],
                    origin: None,
                },
                bin(VclBinOp::Add, VclTerm::int_lit(-4), VclTerm::int_lit(10)),
                ProofStep::StepReduce {
                    from: VclTerm::Match {
                        scrutinee: Box::new(VclTerm::EnumLit {
                            id: res_id,
                            variant_idx: 0,
                            payload: Some(Box::new(VclTerm::int_lit(-4))),
                            origin: None,
                        }),
                        arms: vec![
                            VclMatchArm {
                                pattern: VclPattern::EnumVariant {
                                    enum_id: res_id,
                                    variant_idx: 1,
                                    payload: None,
                                },
                                guard: None,
                                body: VclTerm::int_lit(0),
                            },
                            VclMatchArm {
                                pattern: VclPattern::EnumVariant {
                                    enum_id: res_id,
                                    variant_idx: 0,
                                    payload: Some(Box::new(VclPattern::Bind(x))),
                                },
                                guard: None,
                                body: bin(VclBinOp::Add, VclTerm::var(x), VclTerm::int_lit(10)),
                            },
                        ],
                        origin: None,
                    },
                    to: bin(VclBinOp::Add, VclTerm::int_lit(-4), VclTerm::int_lit(10)),
                    rule: ReduceRule::MatchCtor,
                },
                true,
            ),
            (
                "struct_field_proj",
                VclTerm::FieldProj {
                    base: Box::new(VclTerm::StructLit {
                        id: pair_id,
                        fields: vec![VclTerm::int_lit(-2), VclTerm::int_lit(9)],
                        origin: None,
                    }),
                    field_idx: 1,
                    origin: None,
                },
                VclTerm::int_lit(9),
                ProofStep::StepReduce {
                    from: VclTerm::FieldProj {
                        base: Box::new(VclTerm::StructLit {
                            id: pair_id,
                            fields: vec![VclTerm::int_lit(-2), VclTerm::int_lit(9)],
                            origin: None,
                        }),
                        field_idx: 1,
                        origin: None,
                    },
                    to: VclTerm::int_lit(9),
                    rule: ReduceRule::FieldProj,
                },
                true,
            ),
            (
                "list_sum_nil",
                VclTerm::Container {
                    op: VclContainerOp::ListSumInt {
                        list: Box::new(empty_list.clone()),
                    },
                    origin: None,
                },
                VclTerm::int_lit(0),
                ProofStep::StepReduce {
                    from: VclTerm::Container {
                        op: VclContainerOp::ListSumInt {
                            list: Box::new(empty_list.clone()),
                        },
                        origin: None,
                    },
                    to: VclTerm::int_lit(0),
                    rule: ReduceRule::ListSumNil,
                },
                true,
            ),
            (
                "list_sum_cons",
                VclTerm::Container {
                    op: VclContainerOp::ListSumInt {
                        list: Box::new(cons_neg.clone()),
                    },
                    origin: None,
                },
                bin(
                    VclBinOp::Add,
                    VclTerm::int_lit(-3),
                    VclTerm::Container {
                        op: VclContainerOp::ListSumInt {
                            list: Box::new(VclTerm::ListLit {
                                elem_ty: VclType::Int,
                                items: vec![VclTerm::int_lit(0), VclTerm::int_lit(4)],
                                origin: None,
                            }),
                        },
                        origin: None,
                    },
                ),
                ProofStep::StepReduce {
                    from: VclTerm::Container {
                        op: VclContainerOp::ListSumInt {
                            list: Box::new(cons_neg.clone()),
                        },
                        origin: None,
                    },
                    to: bin(
                        VclBinOp::Add,
                        VclTerm::int_lit(-3),
                        VclTerm::Container {
                            op: VclContainerOp::ListSumInt {
                                list: Box::new(VclTerm::ListLit {
                                    elem_ty: VclType::Int,
                                    items: vec![VclTerm::int_lit(0), VclTerm::int_lit(4)],
                                    origin: None,
                                }),
                            },
                            origin: None,
                        },
                    ),
                    rule: ReduceRule::ListSumCons,
                },
                true,
            ),
            (
                "list_filter_cons",
                VclTerm::ListFilter {
                    list: Box::new(cons_neg.clone()),
                    pred_def: DefId(1),
                    env_args: vec![],
                    origin: None,
                },
                VclTerm::If {
                    cond: Box::new(VclTerm::Call {
                        callee: DefId(1),
                        args: vec![VclTerm::int_lit(-3)],
                        origin: None,
                    }),
                    then_branch: Box::new(VclTerm::list_cons(
                        VclTerm::int_lit(-3),
                        VclTerm::ListFilter {
                            list: Box::new(VclTerm::ListLit {
                                elem_ty: VclType::Int,
                                items: vec![VclTerm::int_lit(0), VclTerm::int_lit(4)],
                                origin: None,
                            }),
                            pred_def: DefId(1),
                            env_args: vec![],
                            origin: None,
                        },
                    )),
                    else_branch: Box::new(VclTerm::ListFilter {
                        list: Box::new(VclTerm::ListLit {
                            elem_ty: VclType::Int,
                            items: vec![VclTerm::int_lit(0), VclTerm::int_lit(4)],
                            origin: None,
                        }),
                        pred_def: DefId(1),
                        env_args: vec![],
                        origin: None,
                    }),
                    origin: None,
                },
                ProofStep::StepReduce {
                    from: VclTerm::ListFilter {
                        list: Box::new(cons_neg),
                        pred_def: DefId(1),
                        env_args: vec![],
                        origin: None,
                    },
                    to: VclTerm::If {
                        cond: Box::new(VclTerm::Call {
                            callee: DefId(1),
                            args: vec![VclTerm::int_lit(-3)],
                            origin: None,
                        }),
                        then_branch: Box::new(VclTerm::list_cons(
                            VclTerm::int_lit(-3),
                            VclTerm::ListFilter {
                                list: Box::new(VclTerm::ListLit {
                                    elem_ty: VclType::Int,
                                    items: vec![VclTerm::int_lit(0), VclTerm::int_lit(4)],
                                    origin: None,
                                }),
                                pred_def: DefId(1),
                                env_args: vec![],
                                origin: None,
                            },
                        )),
                        else_branch: Box::new(VclTerm::ListFilter {
                            list: Box::new(VclTerm::ListLit {
                                elem_ty: VclType::Int,
                                items: vec![VclTerm::int_lit(0), VclTerm::int_lit(4)],
                                origin: None,
                            }),
                            pred_def: DefId(1),
                            env_args: vec![],
                            origin: None,
                        }),
                        origin: None,
                    },
                    rule: ReduceRule::ListFilterCons,
                },
                true,
            ),
            (
                "map_contains_empty",
                VclTerm::Container {
                    op: VclContainerOp::MapContains {
                        map: Box::new(empty_map.clone()),
                        key: Box::new(VclTerm::int_lit(0)),
                    },
                    origin: None,
                },
                VclTerm::bool_lit(false),
                ProofStep::StepReduce {
                    from: VclTerm::Container {
                        op: VclContainerOp::MapContains {
                            map: Box::new(empty_map.clone()),
                            key: Box::new(VclTerm::int_lit(0)),
                        },
                        origin: None,
                    },
                    to: VclTerm::bool_lit(false),
                    rule: ReduceRule::MapContainsEmpty,
                },
                true,
            ),
            (
                "map_map_values_insert",
                VclTerm::MapMapValues {
                    map: Box::new(map_one.clone()),
                    map_def: DefId(3),
                    env_args: vec![],
                    origin: None,
                },
                VclTerm::Container {
                    op: VclContainerOp::MapSet {
                        map: Box::new(VclTerm::MapMapValues {
                            map: Box::new(empty_map.clone()),
                            map_def: DefId(3),
                            env_args: vec![],
                            origin: None,
                        }),
                        key: Box::new(VclTerm::int_lit(1)),
                        val: Box::new(VclTerm::Call {
                            callee: DefId(3),
                            args: vec![VclTerm::int_lit(1), VclTerm::int_lit(-5)],
                            origin: None,
                        }),
                    },
                    origin: None,
                },
                ProofStep::StepReduce {
                    from: VclTerm::MapMapValues {
                        map: Box::new(map_one),
                        map_def: DefId(3),
                        env_args: vec![],
                        origin: None,
                    },
                    to: VclTerm::Container {
                        op: VclContainerOp::MapSet {
                            map: Box::new(VclTerm::MapMapValues {
                                map: Box::new(empty_map),
                                map_def: DefId(3),
                                env_args: vec![],
                                origin: None,
                            }),
                            key: Box::new(VclTerm::int_lit(1)),
                            val: Box::new(VclTerm::Call {
                                callee: DefId(3),
                                args: vec![VclTerm::int_lit(1), VclTerm::int_lit(-5)],
                                origin: None,
                            }),
                        },
                        origin: None,
                    },
                    rule: ReduceRule::MapMapValuesInsert,
                },
                true,
            ),
            (
                "guarded_def_unfold_valid",
                VclTerm::Call {
                    callee: DefId(4),
                    args: vec![VclTerm::int_lit(2)],
                    origin: None,
                },
                bin(VclBinOp::Mul, VclTerm::int_lit(2), VclTerm::int_lit(2)),
                ProofStep::DefUnfold {
                    callee: DefId(4),
                    args: vec![VclTerm::int_lit(2)],
                    precond_proofs: vec![ProofStep::EvalEq {
                        lhs: bin(VclBinOp::Ne, VclTerm::int_lit(2), VclTerm::int_lit(1)),
                        rhs: VclTerm::bool_lit(true),
                    }],
                },
                true,
            ),
            // Negative / stuck cases: must be rejected by BOTH check_proof and eval_closed
            (
                "stuck_let_div0",
                VclTerm::Let {
                    var: x,
                    ty: VclType::Int,
                    val: Box::new(div0.clone()),
                    body: Box::new(VclTerm::int_lit(5)),
                    origin: None,
                },
                VclTerm::int_lit(5),
                ProofStep::StepReduce {
                    from: VclTerm::Let {
                        var: x,
                        ty: VclType::Int,
                        val: Box::new(div0.clone()),
                        body: Box::new(VclTerm::int_lit(5)),
                        origin: None,
                    },
                    to: VclTerm::int_lit(5),
                    rule: ReduceRule::LetBeta,
                },
                false,
            ),
            (
                "stuck_if_true_div0",
                VclTerm::If {
                    cond: Box::new(VclTerm::bool_lit(true)),
                    then_branch: Box::new(div0.clone()),
                    else_branch: Box::new(VclTerm::int_lit(5)),
                    origin: None,
                },
                div0.clone(),
                ProofStep::StepReduce {
                    from: VclTerm::If {
                        cond: Box::new(VclTerm::bool_lit(true)),
                        then_branch: Box::new(div0.clone()),
                        else_branch: Box::new(VclTerm::int_lit(5)),
                        origin: None,
                    },
                    to: div0,
                    rule: ReduceRule::IfTrue,
                },
                false,
            ),
            (
                "stuck_precond_ne_one",
                VclTerm::Call {
                    callee: DefId(4),
                    args: vec![VclTerm::int_lit(1)],
                    origin: None,
                },
                VclTerm::Call {
                    callee: DefId(4),
                    args: vec![VclTerm::int_lit(1)],
                    origin: None,
                },
                ProofStep::Refl(VclTerm::Call {
                    callee: DefId(4),
                    args: vec![VclTerm::int_lit(1)],
                    origin: None,
                }),
                false,
            ),
            (
                "stuck_u64_overflow",
                VclTerm::Let {
                    var: x,
                    ty: VclType::U64,
                    val: Box::new(bin(
                        VclBinOp::Add,
                        VclTerm::u64_lit(u64::MAX),
                        VclTerm::u64_lit(1),
                    )),
                    body: Box::new(VclTerm::int_lit(7)),
                    origin: None,
                },
                VclTerm::int_lit(7),
                ProofStep::StepReduce {
                    from: VclTerm::Let {
                        var: x,
                        ty: VclType::U64,
                        val: Box::new(bin(
                            VclBinOp::Add,
                            VclTerm::u64_lit(u64::MAX),
                            VclTerm::u64_lit(1),
                        )),
                        body: Box::new(VclTerm::int_lit(7)),
                        origin: None,
                    },
                    to: VclTerm::int_lit(7),
                    rule: ReduceRule::LetBeta,
                },
                false,
            ),
        ];

        for (label, lhs, rhs, step, expect_proved) in cases {
            let pm = ProofModule {
                module_name: format!("diff_{label}"),
                helper_defs: vec![],
                lemmas: vec![],
                theorems: vec![TheoremDecl {
                    theorem_id: format!("inc::{label}"),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(lhs.clone(), rhs.clone()),
                    proof: step,
                }],
            };
            let proved = check_proof(&env, &pm, 20_000);
            let eval_l = eval_closed(&env, &lhs, 20_000);
            let eval_r = eval_closed(&env, &rhs, 20_000);

            assert_eq!(
                proved.is_ok(),
                expect_proved,
                "case '{label}': unexpected check_proof result: {proved:?}"
            );
            if proved.is_ok() {
                let (lv, _) = eval_l.unwrap_or_else(|e| {
                    panic!("SOUNDNESS VIOLATION in '{label}': proved lhs stuck in eval_closed: {e}")
                });
                let (rv, _) = eval_r.unwrap_or_else(|e| {
                    panic!("SOUNDNESS VIOLATION in '{label}': proved rhs stuck in eval_closed: {e}")
                });
                assert_eq!(
                    lv, rv,
                    "SOUNDNESS VIOLATION in '{label}': proved equality disagreed in eval_closed"
                );
            } else {
                let either_stuck = matches!(
                    eval_l,
                    Err(KernelError::StuckDomainError { .. }
                        | KernelError::PreconditionViolated { .. })
                ) || matches!(
                    eval_r,
                    Err(KernelError::StuckDomainError { .. }
                        | KernelError::PreconditionViolated { .. })
                );
                assert!(
                    either_stuck,
                    "negative case '{label}' expected stuck/precond error in eval_closed, got l={eval_l:?}, r={eval_r:?}"
                );
            }
        }
    }

    #[test]
    fn k1_2_stage_c_proof_obligations_and_alpha_invariant_digest() {
        let x = VarId(1);
        let y = VarId(2);
        let id_def = VclDef {
            id: DefId(0),
            name: "id_fn".to_string(),
            version: Some("v1".to_string()),
            params: vec![(x, "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::var(x),
            origin: None,
        };
        let env = admit_env(&VclEnv {
            defs: vec![id_def],
            ..Default::default()
        })
        .unwrap();

        let ob_id = ObligationId {
            property_kind: PropertyKind::ContractLaw,
            target_name: "id_fn".to_string(),
            target_version: Some("v1".to_string()),
            contract_name: "id_contract".to_string(),
            contract_version: Some("v1".to_string()),
            law_name: "identity".to_string(),
        };
        let goal_x = VclProp::Forall {
            var: x,
            ty: VclType::Int,
            body: Box::new(VclProp::Eq(
                VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::var(x)],
                    origin: None,
                },
                VclTerm::var(x),
            )),
        };
        let goal_y = VclProp::Forall {
            var: y,
            ty: VclType::Int,
            body: Box::new(VclProp::Eq(
                VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::var(y)],
                    origin: None,
                },
                VclTerm::var(y),
            )),
        };
        let ob_x = ProofObligation {
            id: ob_id.clone(),
            target_def: DefId(0),
            goal: goal_x,
        };
        let ob_y = ProofObligation {
            id: ob_id.clone(),
            target_def: DefId(0),
            goal: goal_y,
        };
        // Alpha-renamed goals must share the exact same obligation digest!
        assert_eq!(
            compute_obligation_digest(&env, &ob_x),
            compute_obligation_digest(&env, &ob_y)
        );

        // 1. Matching theorem discharges ContractLaw obligation.
        let good_pm = ProofModule {
            module_name: "id_proof".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "id_fn::identity".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![(y, "z".to_string(), VclType::Int)],
                statement: VclProp::Eq(
                    VclTerm::Call {
                        callee: DefId(0),
                        args: vec![VclTerm::var(y)],
                        origin: None,
                    },
                    VclTerm::var(y),
                ),
                proof: ProofStep::DefUnfold {
                    callee: DefId(0),
                    args: vec![VclTerm::var(y)],
                    precond_proofs: vec![],
                },
            }],
        };
        let certs =
            check_proof_against_obligations(&env, std::slice::from_ref(&ob_x), &good_pm, 1000)
                .expect("matching ContractLaw proof must verify");
        assert_eq!(certs.len(), 1);
        assert_eq!(certs[0].vcl_version, "vcl-k2-v2");
        assert_eq!(certs[0].property_kind, PropertyKind::ContractLaw);
        assert_eq!(certs[0].obligation_id.as_ref(), Some(&ob_id));
        assert_eq!(
            certs[0].obligation_digest.as_deref(),
            Some(compute_obligation_digest(&env, &ob_x).as_str())
        );

        // 2. Without obligations, `check_proof` can only emit `UserTheorem`.
        let user_certs = check_proof(&env, &good_pm, 1000).expect("standalone proof verifies");
        assert_eq!(user_certs[0].property_kind, PropertyKind::UserTheorem);
        assert_eq!(user_certs[0].obligation_id, None);
        assert_eq!(user_certs[0].obligation_digest, None);

        // 3. Reflexive theorem with the same theorem_id CANNOT discharge ContractLaw!
        let bad_refl = ProofModule {
            module_name: "bad_refl".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "id_fn::identity".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![(x, "x".to_string(), VclType::Int)],
                statement: VclProp::Eq(
                    VclTerm::Call {
                        callee: DefId(0),
                        args: vec![VclTerm::var(x)],
                        origin: None,
                    },
                    VclTerm::Call {
                        callee: DefId(0),
                        args: vec![VclTerm::var(x)],
                        origin: None,
                    },
                ),
                proof: ProofStep::Refl(VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::var(x)],
                    origin: None,
                }),
            }],
        };
        assert!(matches!(
            check_proof_against_obligations(&env, std::slice::from_ref(&ob_x), &bad_refl, 1000),
            Err(KernelError::ProofRejected { .. })
        ));

        // 4. Duplicate obligations are rejected.
        assert!(matches!(
            check_proof_against_obligations(&env, &[ob_x.clone(), ob_y.clone()], &good_pm, 1000),
            Err(KernelError::ProofRejected { .. })
        ));

        // 5. Open (unclosed) obligation with free variable is rejected.
        let open_ob = ProofObligation {
            id: ob_id,
            target_def: DefId(0),
            goal: VclProp::Eq(VclTerm::var(x), VclTerm::var(x)),
        };
        assert!(matches!(
            check_proof_against_obligations(&env, &[open_ob], &good_pm, 1000),
            Err(KernelError::ProofRejected { .. })
        ));
    }

    #[test]
    fn k1_2_1_fail_closed_u64_domain_shadowing_and_higher_order_preconditions() {
        let x = VarId(1);
        let y = VarId(2);

        // 1. Unguarded u64 add/sub/mul/div/mod are ALL rejected fail-closed at admission.
        let unguarded_ops: [(&str, VclBinOp, VclTerm, &'static str); 5] = [
            ("add", VclBinOp::Add, VclTerm::u64_lit(1), "u64_add"),
            ("sub", VclBinOp::Sub, VclTerm::u64_lit(1), "u64_sub"),
            ("mul", VclBinOp::Mul, VclTerm::u64_lit(2), "u64_mul"),
            ("div", VclBinOp::Div, VclTerm::var(x), "u64_div"),
            ("rem", VclBinOp::Mod, VclTerm::var(x), "u64_rem"),
        ];
        for (name, op, rhs, expected_op) in unguarded_ops {
            let lhs = if matches!(op, VclBinOp::Div | VclBinOp::Mod) {
                VclTerm::u64_lit(10)
            } else {
                VclTerm::var(x)
            };
            let def = VclDef {
                id: DefId(0),
                name: format!("bad_{name}"),
                version: None,
                params: vec![(x, "x".to_string(), VclType::U64)],
                ret_ty: VclType::U64,
                requires: None,
                body: bin(op, lhs, rhs),
                origin: None,
            };
            let err = admit_env(&VclEnv {
                defs: vec![def],
                ..Default::default()
            })
            .unwrap_err();
            assert!(
                matches!(err, KernelError::UnresolvedDomainCheck { op: actual, .. } if actual == expected_op),
                "case '{name}': expected UnresolvedDomainCheck({expected_op}), got {err:?}"
            );
        }

        // 2. Guarded u64 operations (including relational `x >= y`, `x <= MAX - y`,
        //    and compound `(x - 1) + 1` under `x != 0`) are admitted and evaluate safely
        //    across all boundary inputs without ever getting stuck.
        let guarded_defs = vec![
            // if x == 0u64 { 0u64 } else { (x - 1u64) + 1u64 }
            VclDef {
                id: DefId(0),
                name: "sub_then_add".to_string(),
                version: None,
                params: vec![(x, "x".to_string(), VclType::U64)],
                ret_ty: VclType::U64,
                requires: None,
                body: VclTerm::If {
                    cond: Box::new(bin(VclBinOp::Eq, VclTerm::var(x), VclTerm::u64_lit(0))),
                    then_branch: Box::new(VclTerm::u64_lit(0)),
                    else_branch: Box::new(bin(
                        VclBinOp::Add,
                        bin(VclBinOp::Sub, VclTerm::var(x), VclTerm::u64_lit(1)),
                        VclTerm::u64_lit(1),
                    )),
                    origin: None,
                },
                origin: None,
            },
            // if x >= y { x - y } else { y - x }
            VclDef {
                id: DefId(1),
                name: "abs_diff_u64".to_string(),
                version: None,
                params: vec![
                    (x, "x".to_string(), VclType::U64),
                    (y, "y".to_string(), VclType::U64),
                ],
                ret_ty: VclType::U64,
                requires: None,
                body: VclTerm::If {
                    cond: Box::new(bin(VclBinOp::Ge, VclTerm::var(x), VclTerm::var(y))),
                    then_branch: Box::new(bin(VclBinOp::Sub, VclTerm::var(x), VclTerm::var(y))),
                    else_branch: Box::new(bin(VclBinOp::Sub, VclTerm::var(y), VclTerm::var(x))),
                    origin: None,
                },
                origin: None,
            },
            // if x <= u64::MAX - y { x + y } else { u64::MAX }
            VclDef {
                id: DefId(2),
                name: "sat_add_u64".to_string(),
                version: None,
                params: vec![
                    (x, "x".to_string(), VclType::U64),
                    (y, "y".to_string(), VclType::U64),
                ],
                ret_ty: VclType::U64,
                requires: None,
                body: VclTerm::If {
                    cond: Box::new(bin(
                        VclBinOp::Le,
                        VclTerm::var(x),
                        bin(VclBinOp::Sub, VclTerm::u64_lit(u64::MAX), VclTerm::var(y)),
                    )),
                    then_branch: Box::new(bin(VclBinOp::Add, VclTerm::var(x), VclTerm::var(y))),
                    else_branch: Box::new(VclTerm::u64_lit(u64::MAX)),
                    origin: None,
                },
                origin: None,
            },
        ];
        let env = admit_env(&VclEnv {
            defs: guarded_defs,
            ..Default::default()
        })
        .expect("guarded u64 defs must admit");
        let boundaries = [
            0u64,
            1,
            2,
            (1u64 << 63) - 1,
            1u64 << 63,
            u64::MAX - 1,
            u64::MAX,
        ];
        for &a in &boundaries {
            let (v, _) = eval_closed(
                &env,
                &VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::u64_lit(a)],
                    origin: None,
                },
                1000,
            )
            .unwrap();
            assert_eq!(v, VclValue::U64(a));
            for &b in &boundaries {
                let (vd, _) = eval_closed(
                    &env,
                    &VclTerm::Call {
                        callee: DefId(1),
                        args: vec![VclTerm::u64_lit(a), VclTerm::u64_lit(b)],
                        origin: None,
                    },
                    1000,
                )
                .unwrap();
                assert_eq!(vd, VclValue::U64(a.abs_diff(b)));
                let (vs, _) = eval_closed(
                    &env,
                    &VclTerm::Call {
                        callee: DefId(2),
                        args: vec![VclTerm::u64_lit(a), VclTerm::u64_lit(b)],
                        origin: None,
                    },
                    1000,
                )
                .unwrap();
                assert_eq!(vs, VclValue::U64(a.saturating_add(b)));
            }
        }

        // 3. Shadowing isolation for u64 bounds: outer `x != 0u64` cannot justify inner `x - 1u64`.
        let shadowed_u64 = VclDef {
            id: DefId(0),
            name: "shadowed_u64".to_string(),
            version: None,
            params: vec![(x, "x".to_string(), VclType::U64)],
            ret_ty: VclType::U64,
            requires: Some(bin(VclBinOp::Ne, VclTerm::var(x), VclTerm::u64_lit(0))),
            body: VclTerm::Match {
                scrutinee: Box::new(VclTerm::u64_lit(0)),
                arms: vec![VclMatchArm {
                    pattern: VclPattern::Bind(x),
                    guard: None,
                    body: bin(VclBinOp::Sub, VclTerm::var(x), VclTerm::u64_lit(1)),
                }],
                origin: None,
            },
            origin: None,
        };
        assert!(matches!(
            admit_env(&VclEnv {
                defs: vec![shadowed_u64],
                ..Default::default()
            }),
            Err(KernelError::UnresolvedDomainCheck { op: "u64_sub", .. })
        ));

        // 4. Proof-level u64 definedness: Refl(x - 1u64) fails without guard, succeeds under `x != 0u64 ==> ...`.
        let unguarded_pm = ProofModule {
            module_name: "u64_proof_bad".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "sub_then_add::bad".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![(x, "x".to_string(), VclType::U64)],
                statement: VclProp::Eq(
                    bin(VclBinOp::Sub, VclTerm::var(x), VclTerm::u64_lit(1)),
                    bin(VclBinOp::Sub, VclTerm::var(x), VclTerm::u64_lit(1)),
                ),
                proof: ProofStep::Refl(bin(VclBinOp::Sub, VclTerm::var(x), VclTerm::u64_lit(1))),
            }],
        };
        assert!(matches!(
            check_proof(&env, &unguarded_pm, 1000),
            Err(KernelError::ProofRejected { .. })
        ));

        let guarded_pm = ProofModule {
            module_name: "u64_proof_ok".to_string(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "sub_then_add::ok".to_string(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![(x, "x".to_string(), VclType::U64)],
                statement: VclProp::Implies(
                    Box::new(VclProp::BoolTrue(bin(
                        VclBinOp::Ne,
                        VclTerm::var(x),
                        VclTerm::u64_lit(0),
                    ))),
                    Box::new(VclProp::Eq(
                        bin(VclBinOp::Sub, VclTerm::var(x), VclTerm::u64_lit(1)),
                        bin(VclBinOp::Sub, VclTerm::var(x), VclTerm::u64_lit(1)),
                    )),
                ),
                proof: ProofStep::ImplIntro {
                    hyp_name: "h_nz".to_string(),
                    antecedent: VclProp::BoolTrue(bin(
                        VclBinOp::Ne,
                        VclTerm::var(x),
                        VclTerm::u64_lit(0),
                    )),
                    body: Box::new(ProofStep::Refl(bin(
                        VclBinOp::Sub,
                        VclTerm::var(x),
                        VclTerm::u64_lit(1),
                    ))),
                },
            }],
        };
        check_proof(&env, &guarded_pm, 1000).expect("guarded u64 Refl must verify");

        // 5. Higher-order callback with unprovable `requires` MUST be rejected fail-closed!
        let precond_map_cb = VclDef {
            id: DefId(0),
            name: "inv_nonzero".to_string(),
            version: None,
            params: vec![(x, "x".to_string(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: Some(bin(VclBinOp::Ne, VclTerm::var(x), VclTerm::int_lit(0))),
            body: bin(VclBinOp::Div, VclTerm::int_lit(10), VclTerm::var(x)),
            origin: None,
        };
        let list_var = VarId(10);
        let bad_map_caller = VclDef {
            id: DefId(1),
            name: "map_all".to_string(),
            version: None,
            params: vec![(
                list_var,
                "xs".to_string(),
                VclType::List(Box::new(VclType::Int)),
            )],
            ret_ty: VclType::List(Box::new(VclType::Int)),
            requires: None,
            body: VclTerm::ListMap {
                list: Box::new(VclTerm::var(list_var)),
                map_def: DefId(0),
                env_args: vec![],
                origin: None,
            },
            origin: None,
        };
        assert!(matches!(
            admit_env(&VclEnv {
                defs: vec![precond_map_cb, bad_map_caller],
                ..Default::default()
            }),
            Err(KernelError::UnresolvedCalleePrecondition {
                caller,
                callee,
                ..
            }) if caller == "map_all" && callee == "inv_nonzero"
        ));
    }

    #[test]
    fn k1_2_2_stage_c_all_five_combinators_preconditions_and_empty_collection_proofs() {
        let d = VarId(0);
        let x = VarId(1);
        let s = VarId(2);
        let k = VarId(3);
        let v = VarId(4);

        let d_ne_zero = || bin(VclBinOp::Ne, VclTerm::var(d), VclTerm::u64_lit(0));
        let elem_ne_zero = || bin(VclBinOp::Ne, VclTerm::var(x), VclTerm::u64_lit(0));

        // 1. ListMap callback `cb_map(d, x) requires d != 0u64 { x / d }`
        let cb_map = VclDef {
            id: DefId(0),
            name: "cb_map".to_string(),
            version: None,
            params: vec![
                (d, "d".to_string(), VclType::U64),
                (x, "x".to_string(), VclType::U64),
            ],
            ret_ty: VclType::U64,
            requires: Some(d_ne_zero()),
            body: bin(VclBinOp::Div, VclTerm::var(x), VclTerm::var(d)),
            origin: None,
        };
        // 2. ListFilter callback `cb_filter(d, x) requires d != 0u64 { x % d == 0u64 }`
        let cb_filter = VclDef {
            id: DefId(1),
            name: "cb_filter".to_string(),
            version: None,
            params: vec![
                (d, "d".to_string(), VclType::U64),
                (x, "x".to_string(), VclType::U64),
            ],
            ret_ty: VclType::Bool,
            requires: Some(d_ne_zero()),
            body: bin(
                VclBinOp::Eq,
                bin(VclBinOp::Mod, VclTerm::var(x), VclTerm::var(d)),
                VclTerm::u64_lit(0),
            ),
            origin: None,
        };
        // 3. ListFold callback `cb_fold(d, acc, x) requires d != 0u64 { acc + (x / d) }` (Int acc)
        let cb_fold = VclDef {
            id: DefId(2),
            name: "cb_fold".to_string(),
            version: None,
            params: vec![
                (d, "d".to_string(), VclType::U64),
                (s, "acc".to_string(), VclType::U64),
                (x, "x".to_string(), VclType::U64),
            ],
            ret_ty: VclType::U64,
            requires: Some(d_ne_zero()),
            body: bin(VclBinOp::Div, VclTerm::var(x), VclTerm::var(d)),
            origin: None,
        };
        // 4. FoldUntil callback `cb_until(d, state, x) requires d != 0u64 { Continue(x / d) }`
        let cb_until = VclDef {
            id: DefId(3),
            name: "cb_until".to_string(),
            version: None,
            params: vec![
                (d, "d".to_string(), VclType::U64),
                (s, "state".to_string(), VclType::U64),
                (x, "x".to_string(), VclType::U64),
            ],
            ret_ty: VclType::Step {
                ret_ty: Box::new(VclType::U64),
                state_ty: Box::new(VclType::U64),
            },
            requires: Some(d_ne_zero()),
            body: VclTerm::StepContinue {
                ret_ty: VclType::U64,
                state_ty: VclType::U64,
                state: Box::new(bin(VclBinOp::Div, VclTerm::var(x), VclTerm::var(d))),
                origin: None,
            },
            origin: None,
        };
        // 5. MapMapValues callback `cb_mv(d, k, v) requires d != 0u64 { v / d }`
        let cb_mv = VclDef {
            id: DefId(4),
            name: "cb_mv".to_string(),
            version: None,
            params: vec![
                (d, "d".to_string(), VclType::U64),
                (k, "k".to_string(), VclType::U64),
                (v, "v".to_string(), VclType::U64),
            ],
            ret_ty: VclType::U64,
            requires: Some(d_ne_zero()),
            body: bin(VclBinOp::Div, VclTerm::var(v), VclTerm::var(d)),
            origin: None,
        };
        // Element-dependent callback: `cb_elem_req(d, x) requires x != 0u64` (MUST ALWAYS REJECT!)
        let cb_elem_req = VclDef {
            id: DefId(5),
            name: "cb_elem_req".to_string(),
            version: None,
            params: vec![
                (d, "d".to_string(), VclType::U64),
                (x, "x".to_string(), VclType::U64),
            ],
            ret_ty: VclType::U64,
            requires: Some(elem_ne_zero()),
            body: bin(VclBinOp::Div, VclTerm::var(d), VclTerm::var(x)),
            origin: None,
        };

        let sample_list = || VclTerm::ListLit {
            elem_ty: VclType::U64,
            items: vec![VclTerm::u64_lit(8)],
            origin: None,
        };
        let sample_map = || VclTerm::MapLit {
            key_ty: VclType::U64,
            val_ty: VclType::U64,
            entries: vec![(VclTerm::u64_lit(1), VclTerm::u64_lit(8))],
            origin: None,
        };

        let make_combinator = |kind: usize, arg: VclTerm| -> (VclTerm, VclType) {
            match kind {
                0 => (
                    VclTerm::ListMap {
                        list: Box::new(sample_list()),
                        map_def: DefId(0),
                        env_args: vec![arg],
                        origin: None,
                    },
                    VclType::List(Box::new(VclType::U64)),
                ),
                1 => (
                    VclTerm::ListFilter {
                        list: Box::new(sample_list()),
                        pred_def: DefId(1),
                        env_args: vec![arg],
                        origin: None,
                    },
                    VclType::List(Box::new(VclType::U64)),
                ),
                2 => (
                    VclTerm::ListFold {
                        coll: Box::new(sample_list()),
                        init: Box::new(VclTerm::u64_lit(0)),
                        step_def: DefId(2),
                        env_args: vec![arg],
                        origin: None,
                    },
                    VclType::U64,
                ),
                3 => (
                    VclTerm::FoldUntil {
                        coll: Box::new(sample_list()),
                        init: Box::new(VclTerm::u64_lit(0)),
                        step_def: DefId(3),
                        env_args: vec![arg],
                        origin: None,
                    },
                    VclType::Step {
                        ret_ty: Box::new(VclType::U64),
                        state_ty: Box::new(VclType::U64),
                    },
                ),
                _ => (
                    VclTerm::MapMapValues {
                        map: Box::new(sample_map()),
                        map_def: DefId(4),
                        env_args: vec![arg],
                        origin: None,
                    },
                    VclType::Map(Box::new(VclType::U64), Box::new(VclType::U64)),
                ),
            }
        };

        let base_cbs = vec![cb_map, cb_filter, cb_fold, cb_until, cb_mv, cb_elem_req];

        for kind in 0..5 {
            // (a) Constant capture 2u64 -> admitted & evaluates cleanly
            let (body_ok, ret_ty) = make_combinator(kind, VclTerm::u64_lit(2));
            let mut defs = base_cbs.clone();
            defs.push(VclDef {
                id: DefId(10),
                name: format!("ok_const_{kind}"),
                version: None,
                params: vec![],
                ret_ty: ret_ty.clone(),
                requires: None,
                body: body_ok,
                origin: None,
            });
            let env = admit_env(&VclEnv {
                defs,
                ..Default::default()
            })
            .unwrap_or_else(|e| panic!("combinator {kind} with const 2 must admit: {e}"));
            let (val, _) = eval_closed(
                &env,
                &VclTerm::Call {
                    callee: DefId(10),
                    args: vec![],
                    origin: None,
                },
                1000,
            )
            .unwrap();
            match kind {
                0 => assert_eq!(
                    val,
                    VclValue::List {
                        elem_ty: VclType::U64,
                        items: vec![VclValue::U64(4)]
                    }
                ),
                1 => assert_eq!(
                    val,
                    VclValue::List {
                        elem_ty: VclType::U64,
                        items: vec![VclValue::U64(8)]
                    }
                ),
                2 => assert_eq!(val, VclValue::U64(4)),
                3 => assert_eq!(
                    val,
                    VclValue::Step {
                        ret_ty: VclType::U64,
                        state_ty: VclType::U64,
                        is_return: false,
                        payload: Box::new(VclValue::U64(4)),
                    }
                ),
                _ => {
                    let mut exp = std::collections::BTreeMap::new();
                    exp.insert(VclValue::U64(1), VclValue::U64(4));
                    assert_eq!(
                        val,
                        VclValue::Map {
                            key_ty: VclType::U64,
                            val_ty: VclType::U64,
                            entries: exp,
                        }
                    );
                }
            }

            // (b) Guarded variable capture `requires p != 0u64` -> admitted
            let p_var = VarId(99);
            let (body_guarded, _) = make_combinator(kind, VclTerm::var(p_var));
            let mut defs_g = base_cbs.clone();
            defs_g.push(VclDef {
                id: DefId(10),
                name: format!("ok_guarded_{kind}"),
                version: None,
                params: vec![(p_var, "p".to_string(), VclType::U64)],
                ret_ty: ret_ty.clone(),
                requires: Some(bin(VclBinOp::Ne, VclTerm::var(p_var), VclTerm::u64_lit(0))),
                body: body_guarded,
                origin: None,
            });
            admit_env(&VclEnv {
                defs: defs_g,
                ..Default::default()
            })
            .unwrap_or_else(|e| panic!("combinator {kind} with guarded capture must admit: {e}"));

            // (c) Zero capture -> REJECTED with UnresolvedCalleePrecondition
            let (body_zero, _) = make_combinator(kind, VclTerm::u64_lit(0));
            let mut defs_z = base_cbs.clone();
            defs_z.push(VclDef {
                id: DefId(10),
                name: format!("bad_zero_{kind}"),
                version: None,
                params: vec![],
                ret_ty,
                requires: None,
                body: body_zero,
                origin: None,
            });
            assert!(
                matches!(
                    admit_env(&VclEnv {
                        defs: defs_z,
                        ..Default::default()
                    }),
                    Err(KernelError::UnresolvedCalleePrecondition { .. })
                ),
                "combinator {kind} with zero capture must be rejected"
            );
        }

        // (d) Dynamic element-dependent precondition MUST NOT inherit outer caller variable with SAME VarId(1)!
        let mut defs_same_id = base_cbs.clone();
        defs_same_id.push(VclDef {
            id: DefId(10),
            name: "bad_outer_var_clash".to_string(),
            version: None,
            params: vec![(x, "x".to_string(), VclType::U64)],
            ret_ty: VclType::List(Box::new(VclType::U64)),
            requires: Some(bin(VclBinOp::Ne, VclTerm::var(x), VclTerm::u64_lit(0))),
            body: VclTerm::ListMap {
                list: Box::new(sample_list()),
                map_def: DefId(5), // requires dynamic elem `VarId(1) != 0u64`
                env_args: vec![VclTerm::u64_lit(2)],
                origin: None,
            },
            origin: None,
        });
        assert!(matches!(
            admit_env(&VclEnv {
                defs: defs_same_id,
                ..Default::default()
            }),
            Err(KernelError::UnresolvedCalleePrecondition { .. })
        ));

        // (e) Proof-level empty-collection StepReduce & Refl:
        //     - `ListMap([], cb_map, [1u64 / 0u64]) -> []` MUST be rejected (cannot drop undefined capture)!
        //     - `ListMap([], cb_map, [0u64]) -> []` MUST be rejected (violates cb_map requires)!
        //     - `ListMap([], cb_map, [2u64]) -> []` MUST succeed and agree with eval_closed!
        let env_cbs = admit_env(&VclEnv {
            defs: base_cbs,
            ..Default::default()
        })
        .unwrap();
        let empty_u64 = VclTerm::ListLit {
            elem_ty: VclType::U64,
            items: vec![],
            origin: None,
        };
        let bad_capture_div0 = VclTerm::ListMap {
            list: Box::new(empty_u64.clone()),
            map_def: DefId(0),
            env_args: vec![bin(VclBinOp::Div, VclTerm::u64_lit(1), VclTerm::u64_lit(0))],
            origin: None,
        };
        let bad_capture_zero = VclTerm::ListMap {
            list: Box::new(empty_u64.clone()),
            map_def: DefId(0),
            env_args: vec![VclTerm::u64_lit(0)],
            origin: None,
        };
        let good_capture_two = VclTerm::ListMap {
            list: Box::new(empty_u64.clone()),
            map_def: DefId(0),
            env_args: vec![VclTerm::u64_lit(2)],
            origin: None,
        };

        for (label, from_term, expect_ok) in [
            ("div0_capture", bad_capture_div0, false),
            ("zero_capture", bad_capture_zero, false),
            ("two_capture", good_capture_two, true),
        ] {
            let pm_reduce = ProofModule {
                module_name: format!("m_red_{label}"),
                helper_defs: vec![],
                lemmas: vec![],
                theorems: vec![TheoremDecl {
                    theorem_id: format!("cb_map::red_{label}"),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(from_term.clone(), empty_u64.clone()),
                    proof: ProofStep::StepReduce {
                        from: from_term.clone(),
                        to: empty_u64.clone(),
                        rule: ReduceRule::ListMapNil,
                    },
                }],
            };
            let pm_refl = ProofModule {
                module_name: format!("m_refl_{label}"),
                helper_defs: vec![],
                lemmas: vec![],
                theorems: vec![TheoremDecl {
                    theorem_id: format!("cb_map::refl_{label}"),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![],
                    statement: VclProp::Eq(from_term.clone(), from_term.clone()),
                    proof: ProofStep::Refl(from_term.clone()),
                }],
            };
            assert_eq!(
                check_proof(&env_cbs, &pm_reduce, 1000).is_ok(),
                expect_ok,
                "StepReduce case '{label}'"
            );
            assert_eq!(
                check_proof(&env_cbs, &pm_refl, 1000).is_ok(),
                expect_ok,
                "Refl case '{label}'"
            );
            if expect_ok {
                let (lv, _) = eval_closed(&env_cbs, &from_term, 1000).unwrap();
                let (rv, _) = eval_closed(&env_cbs, &empty_u64, 1000).unwrap();
                assert_eq!(lv, rv);
            }
        }
    }

    #[test]
    fn k1_2_2_t42_step_shadowing_and_partial_nonshadowed_preservation() {
        let x = VarId(0);
        let y = VarId(1);
        let zero = || VclTerm::u64_lit(0);
        let x_ne_0 = bin(VclBinOp::Ne, VclTerm::var(x), zero());
        let y_ne_0 = bin(VclBinOp::Ne, VclTerm::var(y), zero());

        // Non-canonical `if (x != 0 && y != 0) then (match true { _ => true }) else false`
        let opaque_both_nonzero = VclTerm::If {
            cond: Box::new(VclTerm::and_short_circuit(x_ne_0.clone(), y_ne_0, None)),
            then_branch: Box::new(VclTerm::Match {
                scrutinee: Box::new(VclTerm::bool_lit(true)),
                arms: vec![VclMatchArm {
                    pattern: VclPattern::Wildcard,
                    guard: None,
                    body: VclTerm::bool_lit(true),
                }],
                origin: None,
            }),
            else_branch: Box::new(VclTerm::bool_lit(false)),
            origin: None,
        };

        let make_env = |div_var: VarId, on_return_arm: bool| {
            let step = if on_return_arm {
                VclTerm::If {
                    cond: Box::new(opaque_both_nonzero.clone()),
                    then_branch: Box::new(VclTerm::StepReturn {
                        ret_ty: VclType::U64,
                        state_ty: VclType::U64,
                        value: Box::new(zero()),
                        origin: None,
                    }),
                    else_branch: Box::new(VclTerm::StepContinue {
                        ret_ty: VclType::U64,
                        state_ty: VclType::U64,
                        state: Box::new(zero()),
                        origin: None,
                    }),
                    origin: None,
                }
            } else {
                VclTerm::If {
                    cond: Box::new(opaque_both_nonzero.clone()),
                    then_branch: Box::new(VclTerm::StepContinue {
                        ret_ty: VclType::U64,
                        state_ty: VclType::U64,
                        state: Box::new(zero()),
                        origin: None,
                    }),
                    else_branch: Box::new(VclTerm::StepReturn {
                        ret_ty: VclType::U64,
                        state_ty: VclType::U64,
                        value: Box::new(zero()),
                        origin: None,
                    }),
                    origin: None,
                }
            };
            let arm_div = bin(VclBinOp::Div, VclTerm::u64_lit(1), VclTerm::var(div_var));
            let arms = if on_return_arm {
                vec![
                    VclMatchArm {
                        pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(x))),
                        guard: None,
                        body: arm_div,
                    },
                    VclMatchArm {
                        pattern: VclPattern::StepContinue(Box::new(VclPattern::Wildcard)),
                        guard: None,
                        body: zero(),
                    },
                ]
            } else {
                vec![
                    VclMatchArm {
                        pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(x))),
                        guard: None,
                        body: arm_div,
                    },
                    VclMatchArm {
                        pattern: VclPattern::StepReturn(Box::new(VclPattern::Wildcard)),
                        guard: None,
                        body: zero(),
                    },
                ]
            };
            VclEnv {
                defs: vec![VclDef {
                    id: DefId(0),
                    name: "g".into(),
                    version: None,
                    origin: None,
                    params: vec![(x, "x".into(), VclType::U64), (y, "y".into(), VclType::U64)],
                    ret_ty: VclType::U64,
                    requires: None,
                    body: VclTerm::Match {
                        scrutinee: Box::new(step),
                        arms,
                        origin: None,
                    },
                }],
                ..Default::default()
            }
        };

        // 1. Dividing by shadowed binder `x` MUST be rejected on both `StepContinue(x)` and `StepReturn(x)`.
        assert!(matches!(
            admit_env(&make_env(x, false)),
            Err(KernelError::UnresolvedDomainCheck { op: "u64_div", .. })
        ));
        assert!(matches!(
            admit_env(&make_env(x, true)),
            Err(KernelError::UnresolvedDomainCheck { op: "u64_div", .. })
        ));

        // 2. Dividing by unshadowed outer variable `y` MUST still be admitted (facts about `y` survive `without_vars({x})`).
        let adm_cont_y = admit_env(&make_env(y, false)).expect("unshadowed y != 0 must survive");
        let (v1, _) = eval_closed(
            &adm_cont_y,
            &VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::u64_lit(1), VclTerm::u64_lit(1)],
                origin: None,
            },
            1000,
        )
        .unwrap();
        assert_eq!(v1, VclValue::U64(1));
        assert!(admit_env(&make_env(y, true)).is_ok());
    }

    #[test]
    fn k1_2_2_t47_rhs_transitive_target_reference_rejection() {
        let x = VarId(0);
        // DefId(0): target(x: Int) -> Int := x + 3
        let target = VclDef {
            id: DefId(0),
            name: "target".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: bin(VclBinOp::Add, VclTerm::var(x), VclTerm::int_lit(3)),
        };
        // DefId(1): helper_calls_target(x: Int) -> Int := target(x)
        let helper_calls_target = VclDef {
            id: DefId(1),
            name: "helper_calls_target".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::var(x)],
                origin: None,
            },
        };
        // DefId(2): wrapper_calls_helper(x: Int) -> Int := helper_calls_target(x)
        let wrapper_calls_helper = VclDef {
            id: DefId(2),
            name: "wrapper_calls_helper".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Call {
                callee: DefId(1),
                args: vec![VclTerm::var(x)],
                origin: None,
            },
        };
        // DefId(3): req_refs_target(x: Int) -> Int requires target(x) == 4 := 4
        let req_refs_target = VclDef {
            id: DefId(3),
            name: "req_refs_target".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: Some(bin(
                VclBinOp::Eq,
                VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::var(x)],
                    origin: None,
                },
                VclTerm::int_lit(4),
            )),
            body: VclTerm::int_lit(4),
        };
        // DefId(4): indep(x: Int) -> Int := x + 3 (independent of target)
        let indep = VclDef {
            id: DefId(4),
            name: "indep".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: bin(VclBinOp::Add, VclTerm::var(x), VclTerm::int_lit(3)),
        };
        // Via-style wrapper defs: target$adapter_ok (5), target$obs (6), target$dec_eval (7)
        let target_adapter_ok = VclDef {
            id: DefId(5),
            name: "target$adapter_ok".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Bool,
            requires: None,
            body: VclTerm::bool_lit(true),
        };
        let target_obs = VclDef {
            id: DefId(6),
            name: "target$obs".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::var(x)],
                origin: None,
            },
        };
        let target_dec_eval = VclDef {
            id: DefId(7),
            name: "target$dec_eval".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Tuple(vec![VclType::Bool, VclType::Int]),
            requires: None,
            body: VclTerm::TupleLit {
                items: vec![
                    VclTerm::Call {
                        callee: DefId(5),
                        args: vec![VclTerm::var(x)],
                        origin: None,
                    },
                    VclTerm::Call {
                        callee: DefId(6),
                        args: vec![VclTerm::var(x)],
                        origin: None,
                    },
                ],
                origin: None,
            },
        };

        let env = admit_env(&VclEnv {
            defs: vec![
                target,
                helper_calls_target,
                wrapper_calls_helper,
                req_refs_target,
                indep,
                target_adapter_ok,
                target_obs,
                target_dec_eval,
            ],
            ..Default::default()
        })
        .unwrap();

        let mk_goal = |target_def: DefId, rhs: VclTerm| VclGoal {
            goal_id: "t47".into(),
            target_def,
            expected_target_version: None,
            expected_target_digest: None,
            lhs: VclTerm::Call {
                callee: target_def,
                args: vec![VclTerm::int_lit(1)],
                origin: None,
            },
            rhs,
        };

        // 1. Direct call to target
        assert!(matches!(
            check_eval_eq(
                &env,
                &mk_goal(
                    DefId(0),
                    VclTerm::Call {
                        callee: DefId(0),
                        args: vec![VclTerm::int_lit(1)],
                        origin: None,
                    }
                ),
                1_000
            ),
            Err(KernelError::GoalBindingMismatch { .. })
        ));
        // 2. Transitive helper chain (`wrapper_calls_helper -> helper_calls_target -> target`)
        assert!(matches!(
            check_eval_eq(
                &env,
                &mk_goal(
                    DefId(0),
                    VclTerm::Call {
                        callee: DefId(2),
                        args: vec![VclTerm::int_lit(1)],
                        origin: None,
                    }
                ),
                1_000
            ),
            Err(KernelError::GoalBindingMismatch { .. })
        ));
        // 3. Combinator callback (`ListMap` with `helper_calls_target`)
        let map_rhs = VclTerm::Container {
            op: VclContainerOp::ListSumInt {
                list: Box::new(VclTerm::ListMap {
                    list: Box::new(VclTerm::ListLit {
                        elem_ty: VclType::Int,
                        items: vec![VclTerm::int_lit(1)],
                        origin: None,
                    }),
                    map_def: DefId(1),
                    env_args: vec![],
                    origin: None,
                }),
            },
            origin: None,
        };
        assert!(matches!(
            check_eval_eq(&env, &mk_goal(DefId(0), map_rhs), 1_000),
            Err(KernelError::GoalBindingMismatch { .. })
        ));
        // 4. Transitive reference via callee `requires`
        assert!(matches!(
            check_eval_eq(
                &env,
                &mk_goal(
                    DefId(0),
                    VclTerm::Call {
                        callee: DefId(3),
                        args: vec![VclTerm::int_lit(1)],
                        origin: None,
                    }
                ),
                1_000
            ),
            Err(KernelError::GoalBindingMismatch { .. })
        ));
        // 5. Independent helper is STILL allowed!
        assert!(
            check_eval_eq(
                &env,
                &mk_goal(
                    DefId(0),
                    VclTerm::Call {
                        callee: DefId(4),
                        args: vec![VclTerm::int_lit(1)],
                        origin: None,
                    }
                ),
                1_000
            )
            .is_ok()
        );
        // 6. Via wrapper (`target$dec_eval`) forbids `target`, `target$adapter_ok`, and `target$obs`.
        for via_rhs in [
            VclTerm::TupleLit {
                items: vec![
                    VclTerm::bool_lit(true),
                    VclTerm::Call {
                        callee: DefId(0),
                        args: vec![VclTerm::int_lit(1)],
                        origin: None,
                    },
                ],
                origin: None,
            },
            VclTerm::TupleLit {
                items: vec![
                    VclTerm::Call {
                        callee: DefId(5),
                        args: vec![VclTerm::int_lit(1)],
                        origin: None,
                    },
                    VclTerm::int_lit(4),
                ],
                origin: None,
            },
            VclTerm::TupleLit {
                items: vec![
                    VclTerm::bool_lit(true),
                    VclTerm::Call {
                        callee: DefId(6),
                        args: vec![VclTerm::int_lit(1)],
                        origin: None,
                    },
                ],
                origin: None,
            },
        ] {
            assert!(matches!(
                check_eval_eq(&env, &mk_goal(DefId(7), via_rhs), 1_000),
                Err(KernelError::GoalBindingMismatch { .. })
            ));
        }
        // Independent RHS on via wrapper passes.
        let ok_via_rhs = VclTerm::TupleLit {
            items: vec![
                VclTerm::bool_lit(true),
                VclTerm::Call {
                    callee: DefId(4),
                    args: vec![VclTerm::int_lit(1)],
                    origin: None,
                },
            ],
            origin: None,
        };
        assert!(check_eval_eq(&env, &mk_goal(DefId(7), ok_via_rhs), 1_000).is_ok());
    }

    #[test]
    fn k1_2_2_t48_deep_let_and_match_chains_stack_safe() {
        const DEPTH: u32 = 1_500;
        let x = VarId(0);

        // 1. Deep `Let` chain of depth 1,500 computing a list of 1,500 elements and returning its len.
        let mut items = Vec::with_capacity(DEPTH as usize);
        for i in 1..=DEPTH {
            items.push(VclTerm::var(VarId(i)));
        }
        let mut let_body = VclTerm::Container {
            op: VclContainerOp::ListLen {
                list: Box::new(VclTerm::ListLit {
                    elem_ty: VclType::Int,
                    items,
                    origin: None,
                }),
            },
            origin: None,
        };
        for i in (1..=DEPTH).rev() {
            let_body = VclTerm::Let {
                var: VarId(i),
                ty: VclType::Int,
                val: Box::new(bin(VclBinOp::Add, VclTerm::int_lit(1), VclTerm::int_lit(1))),
                body: Box::new(let_body),
                origin: None,
            };
        }

        // 2. Deep `Match` chain of depth 1,500 over `Step<Int, Int>` branches.
        let mut match_body = VclTerm::int_lit(i64::from(DEPTH));
        for i in (1..=DEPTH).rev() {
            let scrut = VclTerm::If {
                cond: Box::new(bin(VclBinOp::Eq, VclTerm::var(x), VclTerm::u64_lit(0))),
                then_branch: Box::new(VclTerm::StepReturn {
                    ret_ty: VclType::Int,
                    state_ty: VclType::Int,
                    value: Box::new(VclTerm::int_lit(7)),
                    origin: None,
                }),
                else_branch: Box::new(VclTerm::StepContinue {
                    ret_ty: VclType::Int,
                    state_ty: VclType::Int,
                    state: Box::new(VclTerm::int_lit(2)),
                    origin: None,
                }),
                origin: None,
            };
            match_body = VclTerm::Match {
                scrutinee: Box::new(scrut),
                arms: vec![
                    VclMatchArm {
                        pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(VarId(
                            10_000 + i,
                        )))),
                        guard: None,
                        body: VclTerm::var(VarId(10_000 + i)),
                    },
                    VclMatchArm {
                        pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(VarId(i)))),
                        guard: None,
                        body: match_body,
                    },
                ],
                origin: None,
            };
        }

        let env = VclEnv {
            defs: vec![
                VclDef {
                    id: DefId(0),
                    name: "deep_lets".into(),
                    version: None,
                    origin: None,
                    params: vec![(x, "x".into(), VclType::U64)],
                    ret_ty: VclType::Int,
                    requires: None,
                    body: let_body,
                },
                VclDef {
                    id: DefId(1),
                    name: "deep_matches".into(),
                    version: None,
                    origin: None,
                    params: vec![(x, "x".into(), VclType::U64)],
                    ret_ty: VclType::Int,
                    requires: None,
                    body: match_body,
                },
            ],
            ..Default::default()
        };

        // Must admit, format, and evaluate both deep chains cleanly without stack overflow.
        let adm = admit_env(&env).expect("deep Let and Match chains must admit cleanly");
        assert!(!format_def(&env.defs[0], &env).is_empty());
        assert!(!format_def(&env.defs[1], &env).is_empty());

        let (v_let, _) = eval_closed(
            &adm,
            &VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::u64_lit(1)],
                origin: None,
            },
            50_000,
        )
        .unwrap();
        assert_eq!(v_let, VclValue::Int(BigInt::from(DEPTH)));

        let (v_early, _) = eval_closed(
            &adm,
            &VclTerm::Call {
                callee: DefId(1),
                args: vec![VclTerm::u64_lit(0)],
                origin: None,
            },
            50_000,
        )
        .unwrap();
        assert_eq!(v_early, VclValue::Int(BigInt::from(7)));

        let (v_norm, _) = eval_closed(
            &adm,
            &VclTerm::Call {
                callee: DefId(1),
                args: vec![VclTerm::u64_lit(1)],
                origin: None,
            },
            50_000,
        )
        .unwrap();
        assert_eq!(v_norm, VclValue::Int(BigInt::from(DEPTH)));
    }

    #[test]
    fn k2_0_eval_pred_and_t47_transitive_ban() {
        let x = VarId(0);
        let res = VarId(100);

        let target = VclDef {
            id: DefId(0),
            name: "target".into(),
            version: Some("v1".into()),
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: bin(VclBinOp::Add, VclTerm::var(x), VclTerm::int_lit(3)),
        };
        let helper_calls_target = VclDef {
            id: DefId(1),
            name: "helper_calls_target".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::var(x)],
                origin: None,
            },
        };
        let wrapper_calls_helper = VclDef {
            id: DefId(2),
            name: "wrapper_calls_helper".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Call {
                callee: DefId(1),
                args: vec![VclTerm::var(x)],
                origin: None,
            },
        };
        let req_refs_target = VclDef {
            id: DefId(3),
            name: "req_refs_target".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: Some(bin(
                VclBinOp::Eq,
                VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::var(x)],
                    origin: None,
                },
                VclTerm::int_lit(4),
            )),
            body: VclTerm::int_lit(4),
        };
        let indep_check = VclDef {
            id: DefId(4),
            name: "indep_check".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Bool,
            requires: None,
            body: bin(VclBinOp::Eq, VclTerm::var(x), VclTerm::int_lit(4)),
        };
        let target_adapter_ok = VclDef {
            id: DefId(5),
            name: "target$adapter_ok".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Bool,
            requires: None,
            body: VclTerm::bool_lit(true),
        };
        let target_obs = VclDef {
            id: DefId(6),
            name: "target$obs".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::var(x)],
                origin: None,
            },
        };
        let target_dec_eval = VclDef {
            id: DefId(7),
            name: "target$dec_eval".into(),
            version: Some("v1".into()),
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Tuple(vec![VclType::Bool, VclType::Int]),
            requires: None,
            body: VclTerm::TupleLit {
                items: vec![
                    VclTerm::Call {
                        callee: DefId(5),
                        args: vec![VclTerm::var(x)],
                        origin: None,
                    },
                    VclTerm::Call {
                        callee: DefId(6),
                        args: vec![VclTerm::var(x)],
                        origin: None,
                    },
                ],
                origin: None,
            },
        };

        let env = admit_env(&VclEnv {
            defs: vec![
                target,
                helper_calls_target,
                wrapper_calls_helper,
                req_refs_target,
                indep_check,
                target_adapter_ok,
                target_obs,
                target_dec_eval,
            ],
            ..Default::default()
        })
        .unwrap();

        let mk_pred_goal = |target_def: DefId, predicate: VclTerm| VclPredGoal {
            goal_id: "pred_goal".into(),
            target_def,
            expected_target_version: Some("v1".into()),
            expected_target_digest: Some(env.get(target_def).unwrap().digest.clone()),
            lhs: VclTerm::Call {
                callee: target_def,
                args: vec![VclTerm::int_lit(1)],
                origin: None,
            },
            result_var: res,
            predicate,
        };

        // 1. Positive predicate goal passes and records target's canonical value.
        let ok_pred = VclTerm::and_short_circuit(
            bin(VclBinOp::Gt, VclTerm::var(res), VclTerm::int_lit(0)),
            VclTerm::Call {
                callee: DefId(4),
                args: vec![VclTerm::var(res)],
                origin: None,
            },
            None,
        );
        let cert = check_eval_pred(&env, &mk_pred_goal(DefId(0), ok_pred.clone()), 1_000)
            .expect("valid expect_where predicate must verify");
        assert_eq!(cert.vcl_version, VCL_VERSION);
        assert_eq!(cert.vcl_version, "vcl-k2-v2");
        assert_eq!(cert.target_def, DefId(0));
        assert_eq!(cert.target_name, "target");
        assert_eq!(cert.target_version.as_deref(), Some("v1"));
        assert_eq!(cert.target_digest, env.get(DefId(0)).unwrap().digest);
        assert_eq!(cert.env_digest, env.env_digest());
        assert_eq!(cert.canonical_value, VclValue::Int(BigInt::from(4)));
        assert!(cert.lhs_steps > 0);
        assert!(cert.rhs_steps > 0);

        // 2. Predicate evaluating to false is rejected with EvalNotEqual(false, true).
        let false_pred = bin(VclBinOp::Gt, VclTerm::var(res), VclTerm::int_lit(10));
        let err = check_eval_pred(&env, &mk_pred_goal(DefId(0), false_pred), 1_000).unwrap_err();
        assert_eq!(
            err,
            KernelError::EvalNotEqual {
                goal_id: "pred_goal".into(),
                lhs_value: Box::new(VclValue::Bool(false)),
                rhs_value: Box::new(VclValue::Bool(true)),
            }
        );

        // 3. Non-Bool predicate is rejected with TypeMismatch.
        assert!(matches!(
            check_eval_pred(&env, &mk_pred_goal(DefId(0), VclTerm::var(res)), 1_000),
            Err(KernelError::TypeMismatch { .. })
        ));

        // 4. Version/digest mismatch and non-direct lhs are rejected with GoalBindingMismatch.
        let mut bad_ver = mk_pred_goal(DefId(0), ok_pred.clone());
        bad_ver.expected_target_version = Some("v2".into());
        assert!(matches!(
            check_eval_pred(&env, &bad_ver, 1_000),
            Err(KernelError::GoalBindingMismatch { .. })
        ));
        let mut bad_digest = mk_pred_goal(DefId(0), ok_pred.clone());
        bad_digest.expected_target_digest = Some("deadbeef".into());
        assert!(matches!(
            check_eval_pred(&env, &bad_digest, 1_000),
            Err(KernelError::GoalBindingMismatch { .. })
        ));
        let mut bad_lhs = mk_pred_goal(DefId(0), ok_pred);
        bad_lhs.lhs = VclTerm::int_lit(4);
        assert!(matches!(
            check_eval_pred(&env, &bad_lhs, 1_000),
            Err(KernelError::GoalBindingMismatch { .. })
        ));

        // 5. T47 self-reference ban on predicate: direct, transitive, combinator callback, requires.
        let direct_self = bin(
            VclBinOp::Eq,
            VclTerm::var(res),
            VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::int_lit(1)],
                origin: None,
            },
        );
        let transitive_self = bin(
            VclBinOp::Eq,
            VclTerm::var(res),
            VclTerm::Call {
                callee: DefId(2),
                args: vec![VclTerm::int_lit(1)],
                origin: None,
            },
        );
        let callback_self = bin(
            VclBinOp::Eq,
            VclTerm::var(res),
            VclTerm::Container {
                op: VclContainerOp::ListSumInt {
                    list: Box::new(VclTerm::ListMap {
                        list: Box::new(VclTerm::ListLit {
                            elem_ty: VclType::Int,
                            items: vec![VclTerm::int_lit(1)],
                            origin: None,
                        }),
                        map_def: DefId(1),
                        env_args: vec![],
                        origin: None,
                    }),
                },
                origin: None,
            },
        );
        let requires_self = bin(
            VclBinOp::Eq,
            VclTerm::var(res),
            VclTerm::Call {
                callee: DefId(3),
                args: vec![VclTerm::int_lit(1)],
                origin: None,
            },
        );
        for bad_pred in [direct_self, transitive_self, callback_self, requires_self] {
            assert!(matches!(
                check_eval_pred(&env, &mk_pred_goal(DefId(0), bad_pred), 1_000),
                Err(KernelError::GoalBindingMismatch { .. })
            ));
        }

        // 6. Via wrapper (`target$dec_eval`) forbids `target`, `target$adapter_ok`, `target$obs`.
        for via_bad_pred in [
            bin(
                VclBinOp::Eq,
                VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::var(res)),
                    index: 1,
                    origin: None,
                },
                VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::int_lit(1)],
                    origin: None,
                },
            ),
            bin(
                VclBinOp::Eq,
                VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::var(res)),
                    index: 0,
                    origin: None,
                },
                VclTerm::Call {
                    callee: DefId(5),
                    args: vec![VclTerm::int_lit(1)],
                    origin: None,
                },
            ),
            bin(
                VclBinOp::Eq,
                VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::var(res)),
                    index: 1,
                    origin: None,
                },
                VclTerm::Call {
                    callee: DefId(6),
                    args: vec![VclTerm::int_lit(1)],
                    origin: None,
                },
            ),
        ] {
            assert!(matches!(
                check_eval_pred(&env, &mk_pred_goal(DefId(7), via_bad_pred), 1_000),
                Err(KernelError::GoalBindingMismatch { .. })
            ));
        }

        // Independent predicate on via wrapper verifies and binds `(true, 4)`.
        let ok_via_pred = VclTerm::and_short_circuit(
            VclTerm::TupleProj {
                tuple: Box::new(VclTerm::var(res)),
                index: 0,
                origin: None,
            },
            VclTerm::Call {
                callee: DefId(4),
                args: vec![VclTerm::TupleProj {
                    tuple: Box::new(VclTerm::var(res)),
                    index: 1,
                    origin: None,
                }],
                origin: None,
            },
            None,
        );
        let via_cert = check_eval_pred(&env, &mk_pred_goal(DefId(7), ok_via_pred), 1_000)
            .expect("independent via predicate must verify");
        assert_eq!(
            via_cert.canonical_value,
            VclValue::Tuple(vec![VclValue::Bool(true), VclValue::Int(BigInt::from(4))])
        );
    }

    #[test]
    fn k2_0_property_kinds_and_obligation_binding() {
        let x = VarId(1);
        let y = VarId(2);
        let z = VarId(3);

        // DefId(0): cand(x: Int) -> Int := x
        let cand_def = VclDef {
            id: DefId(0),
            name: "cand".into(),
            version: Some("v1".into()),
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::var(x),
        };
        // DefId(1): cand$adapter_ok(x: Int) -> Bool := true
        let adapter_ok_def = VclDef {
            id: DefId(1),
            name: "cand$adapter_ok".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int)],
            ret_ty: VclType::Bool,
            requires: None,
            body: VclTerm::bool_lit(true),
        };
        // DefId(2): witness(x: Int, y: Int) -> Bool := y == x
        let witness_def = VclDef {
            id: DefId(2),
            name: "witness".into(),
            version: None,
            origin: None,
            params: vec![(x, "x".into(), VclType::Int), (y, "y".into(), VclType::Int)],
            ret_ty: VclType::Bool,
            requires: None,
            body: bin(VclBinOp::Eq, VclTerm::var(y), VclTerm::var(x)),
        };

        let env = admit_env(&VclEnv {
            defs: vec![cand_def, adapter_ok_def, witness_def],
            ..Default::default()
        })
        .unwrap();

        // Check Display for every PropertyKind variant.
        assert_eq!(PropertyKind::ContractLaw.to_string(), "ContractLaw");
        assert_eq!(PropertyKind::ContractEnsures.to_string(), "ContractEnsures");
        assert_eq!(PropertyKind::AdapterOk.to_string(), "AdapterOk");
        assert_eq!(
            PropertyKind::CheckerSoundness.to_string(),
            "CheckerSoundness"
        );
        assert_eq!(PropertyKind::UserTheorem.to_string(), "UserTheorem");

        let law_id = ObligationId {
            property_kind: PropertyKind::ContractLaw,
            target_name: "cand".into(),
            target_version: Some("v1".into()),
            contract_name: "id_c".into(),
            contract_version: Some("v1".into()),
            law_name: "ensures_0".into(),
        };
        let ensures_id = ObligationId {
            property_kind: PropertyKind::ContractEnsures,
            target_name: "cand".into(),
            target_version: Some("v1".into()),
            contract_name: "id_c".into(),
            contract_version: Some("v1".into()),
            law_name: "ensures_0".into(),
        };
        let adapter_id = ObligationId {
            property_kind: PropertyKind::AdapterOk,
            target_name: "cand".into(),
            target_version: Some("v1".into()),
            contract_name: "id_c".into(),
            contract_version: Some("v1".into()),
            law_name: String::new(),
        };
        let checker_id = ObligationId {
            property_kind: PropertyKind::CheckerSoundness,
            target_name: "cand".into(),
            target_version: Some("v1".into()),
            contract_name: "id_c".into(),
            contract_version: Some("v1".into()),
            law_name: "ensures_0".into(),
        };
        let user_id = ObligationId {
            property_kind: PropertyKind::UserTheorem,
            target_name: "cand".into(),
            target_version: Some("v1".into()),
            contract_name: "id_c".into(),
            contract_version: Some("v1".into()),
            law_name: "ensures_0".into(),
        };

        assert_eq!(law_id.display_id(), "law:id_c@v1/ensures_0@cand@v1");
        assert_eq!(ensures_id.display_id(), "ensures:id_c@v1/ensures_0@cand@v1");
        assert_eq!(adapter_id.display_id(), "adapter_ok:id_c@v1@cand@v1");
        assert_eq!(
            checker_id.display_id(),
            "checker_soundness:id_c@v1/ensures_0@cand@v1"
        );
        assert_eq!(user_id.display_id(), "theorem:id_c@v1/ensures_0@cand@v1");

        assert_eq!(law_id.theorem_key(), "cand::ensures_0");
        assert_eq!(ensures_id.theorem_key(), "cand::ensures::ensures_0");
        assert_eq!(adapter_id.theorem_key(), "cand::adapter_ok");
        assert_eq!(
            checker_id.theorem_key(),
            "cand::checker_soundness::ensures_0"
        );
        assert_eq!(user_id.theorem_key(), "cand::ensures_0");

        let ensures_goal = VclProp::Forall {
            var: x,
            ty: VclType::Int,
            body: Box::new(VclProp::Eq(
                VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::var(x)],
                    origin: None,
                },
                VclTerm::var(x),
            )),
        };
        let adapter_goal = VclProp::Forall {
            var: x,
            ty: VclType::Int,
            body: Box::new(VclProp::BoolTrue(VclTerm::Call {
                callee: DefId(1),
                args: vec![VclTerm::var(x)],
                origin: None,
            })),
        };
        let checker_goal = VclProp::Forall {
            var: x,
            ty: VclType::Int,
            body: Box::new(VclProp::Forall {
                var: y,
                ty: VclType::Int,
                body: Box::new(VclProp::Implies(
                    Box::new(VclProp::BoolTrue(VclTerm::Call {
                        callee: DefId(2),
                        args: vec![VclTerm::var(x), VclTerm::var(y)],
                        origin: None,
                    })),
                    Box::new(VclProp::BoolTrue(VclTerm::Call {
                        callee: DefId(2),
                        args: vec![VclTerm::var(x), VclTerm::var(y)],
                        origin: None,
                    })),
                )),
            }),
        };

        let ob_law_same_goal = ProofObligation {
            id: law_id.clone(),
            target_def: DefId(0),
            goal: ensures_goal.clone(),
        };
        let ob_ensures = ProofObligation {
            id: ensures_id.clone(),
            target_def: DefId(0),
            goal: ensures_goal,
        };
        let ob_adapter = ProofObligation {
            id: adapter_id.clone(),
            target_def: DefId(0),
            goal: adapter_goal,
        };
        let ob_checker = ProofObligation {
            id: checker_id.clone(),
            target_def: DefId(0),
            goal: checker_goal,
        };

        // Even with identical goal and law_name, distinct PropertyKind yields distinct digest!
        let d_law = compute_obligation_digest(&env, &ob_law_same_goal);
        let d_ensures = compute_obligation_digest(&env, &ob_ensures);
        let d_adapter = compute_obligation_digest(&env, &ob_adapter);
        let d_checker = compute_obligation_digest(&env, &ob_checker);
        assert_ne!(d_law, d_ensures);
        assert_ne!(d_ensures, d_adapter);
        assert_ne!(d_ensures, d_checker);
        assert_ne!(d_adapter, d_checker);

        // UserTheorem is rejected as a ProofObligation input.
        let bad_user_ob = ProofObligation {
            id: user_id,
            target_def: DefId(0),
            goal: ob_ensures.goal.clone(),
        };
        let empty_pm = ProofModule {
            module_name: "empty".into(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![],
        };
        assert!(matches!(
            check_proof_against_obligations(&env, &[bad_user_ob], &empty_pm, 1_000),
            Err(KernelError::ProofRejected { .. })
        ));

        // Prove ContractEnsures (via theorem_key), AdapterOk (via theorem_key),
        // and CheckerSoundness (via display_id) simultaneously!
        let obligations = vec![ob_ensures.clone(), ob_adapter.clone(), ob_checker.clone()];
        let pm = ProofModule {
            module_name: "k2_obligations".into(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![
                TheoremDecl {
                    theorem_id: ensures_id.theorem_key(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![(z, "z".into(), VclType::Int)],
                    statement: VclProp::Eq(
                        VclTerm::Call {
                            callee: DefId(0),
                            args: vec![VclTerm::var(z)],
                            origin: None,
                        },
                        VclTerm::var(z),
                    ),
                    proof: ProofStep::DefUnfold {
                        callee: DefId(0),
                        args: vec![VclTerm::var(z)],
                        precond_proofs: vec![],
                    },
                },
                TheoremDecl {
                    theorem_id: adapter_id.theorem_key(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![(z, "z".into(), VclType::Int)],
                    statement: VclProp::BoolTrue(VclTerm::Call {
                        callee: DefId(1),
                        args: vec![VclTerm::var(z)],
                        origin: None,
                    }),
                    proof: ProofStep::BoolTrueIntro(Box::new(ProofStep::DefUnfold {
                        callee: DefId(1),
                        args: vec![VclTerm::var(z)],
                        precond_proofs: vec![],
                    })),
                },
                TheoremDecl {
                    theorem_id: checker_id.display_id(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![(x, "x".into(), VclType::Int), (y, "y".into(), VclType::Int)],
                    statement: VclProp::Implies(
                        Box::new(VclProp::BoolTrue(VclTerm::Call {
                            callee: DefId(2),
                            args: vec![VclTerm::var(x), VclTerm::var(y)],
                            origin: None,
                        })),
                        Box::new(VclProp::BoolTrue(VclTerm::Call {
                            callee: DefId(2),
                            args: vec![VclTerm::var(x), VclTerm::var(y)],
                            origin: None,
                        })),
                    ),
                    proof: ProofStep::ImplIntro {
                        hyp_name: "h_w".into(),
                        antecedent: VclProp::BoolTrue(VclTerm::Call {
                            callee: DefId(2),
                            args: vec![VclTerm::var(x), VclTerm::var(y)],
                            origin: None,
                        }),
                        body: Box::new(ProofStep::Assume("h_w".into())),
                    },
                },
            ],
        };

        let certs = check_proof_against_obligations(&env, &obligations, &pm, 1_000)
            .expect("ContractEnsures, AdapterOk, and CheckerSoundness must all verify");
        assert_eq!(certs.len(), 3);

        assert_eq!(certs[0].vcl_version, "vcl-k2-v2");
        assert_eq!(certs[0].property_kind, PropertyKind::ContractEnsures);
        assert_eq!(certs[0].obligation_id.as_ref(), Some(&ensures_id));
        assert_eq!(
            certs[0].obligation_digest.as_deref(),
            Some(d_ensures.as_str())
        );
        assert_eq!(certs[0].proof_source.as_deref(), Some("vpf"));

        assert_eq!(certs[1].property_kind, PropertyKind::AdapterOk);
        assert_eq!(certs[1].obligation_id.as_ref(), Some(&adapter_id));
        assert_eq!(
            certs[1].obligation_digest.as_deref(),
            Some(d_adapter.as_str())
        );
        assert_eq!(certs[1].proof_source.as_deref(), Some("vpf"));

        assert_eq!(certs[2].property_kind, PropertyKind::CheckerSoundness);
        assert_eq!(certs[2].obligation_id.as_ref(), Some(&checker_id));
        assert_eq!(
            certs[2].obligation_digest.as_deref(),
            Some(d_checker.as_str())
        );
        assert_eq!(certs[2].proof_source.as_deref(), Some("vpf"));

        // Verify serde roundtrip AND #[serde(default)] when proof_source is absent.
        let mut cert_json: serde_json::Value = serde_json::to_value(&certs[0]).unwrap();
        assert_eq!(cert_json["proof_source"], "vpf");
        cert_json.as_object_mut().unwrap().remove("proof_source");
        let decoded_without_source: UniversalCertificate =
            serde_json::from_value(cert_json).unwrap();
        assert_eq!(decoded_without_source.proof_source, None);

        // Anti-spoofing (T28): reflexive/mismatched proof claiming ANY non-UserTheorem
        // obligation key or display_id MUST be rejected.
        for spoof_id in [
            ensures_id.theorem_key(),
            ensures_id.display_id(),
            adapter_id.theorem_key(),
            adapter_id.display_id(),
            checker_id.theorem_key(),
            checker_id.display_id(),
        ] {
            let spoof_pm = ProofModule {
                module_name: "spoof".into(),
                helper_defs: vec![],
                lemmas: vec![],
                theorems: vec![TheoremDecl {
                    theorem_id: spoof_id.clone(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![(x, "x".into(), VclType::Int)],
                    statement: VclProp::Eq(VclTerm::var(x), VclTerm::var(x)),
                    proof: ProofStep::Refl(VclTerm::var(x)),
                }],
            };
            assert!(
                matches!(
                    check_proof_against_obligations(&env, &obligations, &spoof_pm, 1_000),
                    Err(KernelError::ProofRejected { .. })
                ),
                "spoofed theorem '{spoof_id}' must be rejected"
            );
        }
    }

    #[test]
    fn k2_0_l1_path_witness_positive_and_invalidation() {
        let xs = VarId(1);
        let ys = VarId(2);
        let v = VarId(3);
        let xs2 = VarId(4);
        let p_ret = VarId(10);
        let p_cont = VarId(11);
        let p_ret2 = VarId(12);
        let p_cont2 = VarId(13);
        let ok_var = VarId(14);
        let b = VarId(15);

        let list_int = VclType::List(Box::new(VclType::Int));

        // DefId(0): pred_p(xs: List<Int>) -> Bool := list_len(xs) >= 1
        let pred_p = VclDef {
            id: DefId(0),
            name: "pred_p".into(),
            version: None,
            origin: None,
            params: vec![(xs, "xs".into(), list_int.clone())],
            ret_ty: VclType::Bool,
            requires: None,
            body: bin(
                VclBinOp::Ge,
                VclTerm::Container {
                    op: VclContainerOp::ListLen {
                        list: Box::new(VclTerm::var(xs)),
                    },
                    origin: None,
                },
                VclTerm::int_lit(1),
            ),
        };
        // DefId(1): pred_q(ys: List<Int>) -> Bool := list_len(ys) >= 2
        let pred_q = VclDef {
            id: DefId(1),
            name: "pred_q".into(),
            version: None,
            origin: None,
            params: vec![(ys, "ys".into(), list_int.clone())],
            ret_ty: VclType::Bool,
            requires: None,
            body: bin(
                VclBinOp::Ge,
                VclTerm::Container {
                    op: VclContainerOp::ListLen {
                        list: Box::new(VclTerm::var(ys)),
                    },
                    origin: None,
                },
                VclTerm::int_lit(2),
            ),
        };
        // DefId(2): callee_both(xs, ys) requires pred_p(xs) && pred_q(ys) := list_len(xs) + list_len(ys)
        let callee_both = VclDef {
            id: DefId(2),
            name: "callee_both".into(),
            version: None,
            origin: None,
            params: vec![
                (xs, "xs".into(), list_int.clone()),
                (ys, "ys".into(), list_int.clone()),
            ],
            ret_ty: VclType::Int,
            requires: Some(VclTerm::and_short_circuit(
                VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::var(xs)],
                    origin: None,
                },
                VclTerm::Call {
                    callee: DefId(1),
                    args: vec![VclTerm::var(ys)],
                    origin: None,
                },
                None,
            )),
            body: bin(
                VclBinOp::Add,
                VclTerm::Container {
                    op: VclContainerOp::ListLen {
                        list: Box::new(VclTerm::var(xs)),
                    },
                    origin: None,
                },
                VclTerm::Container {
                    op: VclContainerOp::ListLen {
                        list: Box::new(VclTerm::var(ys)),
                    },
                    origin: None,
                },
            ),
        };
        // DefId(3): callee_p(xs) requires pred_p(xs) := list_len(xs)
        let callee_p = VclDef {
            id: DefId(3),
            name: "callee_p".into(),
            version: None,
            origin: None,
            params: vec![(xs, "xs".into(), list_int.clone())],
            ret_ty: VclType::Int,
            requires: Some(VclTerm::Call {
                callee: DefId(0),
                args: vec![VclTerm::var(xs)],
                origin: None,
            }),
            body: VclTerm::Container {
                op: VclContainerOp::ListLen {
                    list: Box::new(VclTerm::var(xs)),
                },
                origin: None,
            },
        };
        // DefId(4): callee_either(xs, ys) requires pred_p(xs) || pred_q(ys) := 1
        let callee_either = VclDef {
            id: DefId(4),
            name: "callee_either".into(),
            version: None,
            origin: None,
            params: vec![
                (xs, "xs".into(), list_int.clone()),
                (ys, "ys".into(), list_int.clone()),
            ],
            ret_ty: VclType::Int,
            requires: Some(VclTerm::or_short_circuit(
                VclTerm::Call {
                    callee: DefId(0),
                    args: vec![VclTerm::var(xs)],
                    origin: None,
                },
                VclTerm::Call {
                    callee: DefId(1),
                    args: vec![VclTerm::var(ys)],
                    origin: None,
                },
                None,
            )),
            body: VclTerm::int_lit(1),
        };
        // DefId(5): needs_false(b: Bool) requires !b := 0
        let needs_false = VclDef {
            id: DefId(5),
            name: "needs_false".into(),
            version: None,
            origin: None,
            params: vec![(b, "b".into(), VclType::Bool)],
            ret_ty: VclType::Int,
            requires: Some(VclTerm::Unary {
                op: VclUnaryOp::Not,
                expr: Box::new(VclTerm::var(b)),
                origin: None,
            }),
            body: VclTerm::int_lit(0),
        };

        let base_defs = vec![
            pred_p,
            pred_q,
            callee_both,
            callee_p,
            callee_either,
            needs_false,
        ];

        let early_ret_if =
            |cond: VclTerm, ret_v: VarId, cont_v: VarId, cont: VclTerm| VclTerm::Match {
                scrutinee: Box::new(VclTerm::If {
                    cond: Box::new(cond),
                    then_branch: Box::new(VclTerm::StepReturn {
                        ret_ty: VclType::Int,
                        state_ty: VclType::Unit,
                        value: Box::new(VclTerm::int_lit(-1)),
                        origin: None,
                    }),
                    else_branch: Box::new(VclTerm::StepContinue {
                        ret_ty: VclType::Int,
                        state_ty: VclType::Unit,
                        state: Box::new(VclTerm::unit_lit()),
                        origin: None,
                    }),
                    origin: None,
                }),
                arms: vec![
                    VclMatchArm {
                        pattern: VclPattern::StepReturn(Box::new(VclPattern::Bind(ret_v))),
                        guard: None,
                        body: VclTerm::var(ret_v),
                    },
                    VclMatchArm {
                        pattern: VclPattern::StepContinue(Box::new(VclPattern::Bind(cont_v))),
                        guard: None,
                        body: cont,
                    },
                ],
                origin: None,
            };

        let p_xs = || VclTerm::Call {
            callee: DefId(0),
            args: vec![VclTerm::var(xs)],
            origin: None,
        };
        let q_ys = || VclTerm::Call {
            callee: DefId(1),
            args: vec![VclTerm::var(ys)],
            origin: None,
        };
        let not_term = |e: VclTerm| VclTerm::Unary {
            op: VclUnaryOp::Not,
            expr: Box::new(e),
            origin: None,
        };

        let make_caller_env = |name: &str, params: Vec<(VarId, String, VclType)>, body: VclTerm| {
            let mut defs = base_defs.clone();
            defs.push(VclDef {
                id: DefId(6),
                name: name.into(),
                version: None,
                origin: None,
                params,
                ret_ty: VclType::Int,
                requires: None,
                body,
            });
            VclEnv {
                defs,
                ..Default::default()
            }
        };

        let xy_params = vec![
            (xs, "xs".into(), list_int.clone()),
            (ys, "ys".into(), list_int.clone()),
        ];
        let xv_params = vec![
            (xs, "xs".into(), list_int.clone()),
            (v, "v".into(), VclType::Int),
        ];

        // --- T61 Positive cases ---
        // 1. Separate `if !P(xs) { return -1; }` + `if !Q(ys) { return -1; }` discharges `P(xs) && Q(ys)`.
        let sep_guards_body = early_ret_if(
            not_term(p_xs()),
            p_ret,
            p_cont,
            early_ret_if(
                not_term(q_ys()),
                p_ret2,
                p_cont2,
                VclTerm::Call {
                    callee: DefId(2),
                    args: vec![VclTerm::var(xs), VclTerm::var(ys)],
                    origin: None,
                },
            ),
        );
        let adm_sep = admit_env(&make_caller_env(
            "sep_guards",
            xy_params.clone(),
            sep_guards_body,
        ))
        .expect("separate early-return guards must discharge P(xs) && Q(ys)");
        let (val_ok, _) = eval_closed(
            &adm_sep,
            &VclTerm::Call {
                callee: DefId(6),
                args: vec![
                    VclTerm::ListLit {
                        elem_ty: VclType::Int,
                        items: vec![VclTerm::int_lit(1)],
                        origin: None,
                    },
                    VclTerm::ListLit {
                        elem_ty: VclType::Int,
                        items: vec![VclTerm::int_lit(2), VclTerm::int_lit(3)],
                        origin: None,
                    },
                ],
                origin: None,
            },
            1_000,
        )
        .unwrap();
        assert_eq!(val_ok, VclValue::Int(BigInt::from(3)));

        // 2. Short-circuit disjunction `if !P(xs) || !Q(ys) { return -1; }` discharges `P(xs) && Q(ys)`.
        let or_guard_body = early_ret_if(
            VclTerm::or_short_circuit(not_term(p_xs()), not_term(q_ys()), None),
            p_ret,
            p_cont,
            VclTerm::Call {
                callee: DefId(2),
                args: vec![VclTerm::var(xs), VclTerm::var(ys)],
                origin: None,
            },
        );
        admit_env(&make_caller_env(
            "or_guard",
            xy_params.clone(),
            or_guard_body,
        ))
        .expect("`if !P(xs) || !Q(ys) { return }` must discharge P(xs) && Q(ys)");

        // 3. `if !(P(xs) && Q(ys)) { return -1; }` and `if !(!P(xs)) { callee_p(xs) }`
        let not_and_body = early_ret_if(
            not_term(VclTerm::and_short_circuit(p_xs(), q_ys(), None)),
            p_ret,
            p_cont,
            VclTerm::Call {
                callee: DefId(2),
                args: vec![VclTerm::var(xs), VclTerm::var(ys)],
                origin: None,
            },
        );
        admit_env(&make_caller_env(
            "not_and_guard",
            xy_params.clone(),
            not_and_body,
        ))
        .expect("`if !(P(xs) && Q(ys)) { return }` must discharge P(xs) && Q(ys)");

        let double_not_body = VclTerm::If {
            cond: Box::new(not_term(not_term(p_xs()))),
            then_branch: Box::new(VclTerm::Call {
                callee: DefId(3),
                args: vec![VclTerm::var(xs)],
                origin: None,
            }),
            else_branch: Box::new(VclTerm::int_lit(-1)),
            origin: None,
        };
        admit_env(&make_caller_env(
            "double_not",
            vec![(xs, "xs".into(), list_int.clone())],
            double_not_body,
        ))
        .expect("`if !(!P(xs))` must discharge P(xs)");

        // 4. Single witness `Q(ys)` discharges disjunction `P(xs) || Q(ys)`.
        let disj_body = early_ret_if(
            not_term(q_ys()),
            p_ret,
            p_cont,
            VclTerm::Call {
                callee: DefId(4),
                args: vec![VclTerm::var(xs), VclTerm::var(ys)],
                origin: None,
            },
        );
        admit_env(&make_caller_env(
            "disj_witness",
            xy_params.clone(),
            disj_body,
        ))
        .expect("Q(ys) must discharge requires P(xs) || Q(ys)");

        // 5. `match P(xs) { true => callee_p(xs), false => -1 }`
        let match_tf_body = VclTerm::Match {
            scrutinee: Box::new(p_xs()),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::Lit(VclValue::Bool(true)),
                    guard: None,
                    body: VclTerm::Call {
                        callee: DefId(3),
                        args: vec![VclTerm::var(xs)],
                        origin: None,
                    },
                },
                VclMatchArm {
                    pattern: VclPattern::Lit(VclValue::Bool(false)),
                    guard: None,
                    body: VclTerm::int_lit(-1),
                },
            ],
            origin: None,
        };
        admit_env(&make_caller_env(
            "match_true_false",
            vec![(xs, "xs".into(), list_int.clone())],
            match_tf_body,
        ))
        .expect("match P(xs) { true => callee_p(xs), false => -1 } must admit");

        // 6. `match P(xs) { false => -1, _ => callee_p(xs) }`
        let match_fw_body = VclTerm::Match {
            scrutinee: Box::new(p_xs()),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::Lit(VclValue::Bool(false)),
                    guard: None,
                    body: VclTerm::int_lit(-1),
                },
                VclMatchArm {
                    pattern: VclPattern::Wildcard,
                    guard: None,
                    body: VclTerm::Call {
                        callee: DefId(3),
                        args: vec![VclTerm::var(xs)],
                        origin: None,
                    },
                },
            ],
            origin: None,
        };
        admit_env(&make_caller_env(
            "match_false_wild",
            vec![(xs, "xs".into(), list_int.clone())],
            match_fw_body,
        ))
        .expect("match P(xs) { false => -1, _ => callee_p(xs) } must admit");

        // 7. `match P(xs) { false => -1, ok => callee_p(xs) }` (non-shadowing Bind)
        let match_fb_body = VclTerm::Match {
            scrutinee: Box::new(p_xs()),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::Lit(VclValue::Bool(false)),
                    guard: None,
                    body: VclTerm::int_lit(-1),
                },
                VclMatchArm {
                    pattern: VclPattern::Bind(ok_var),
                    guard: None,
                    body: VclTerm::Call {
                        callee: DefId(3),
                        args: vec![VclTerm::var(xs)],
                        origin: None,
                    },
                },
            ],
            origin: None,
        };
        admit_env(&make_caller_env(
            "match_false_bind",
            vec![(xs, "xs".into(), list_int.clone())],
            match_fb_body,
        ))
        .expect("match P(xs) { false => -1, ok => callee_p(xs) } must admit");

        // --- T62 Negative / Invalidation cases ---
        // 1. Shadowing `let xs = list_push(xs, v)` invalidates P(xs).
        let shadow_let_body = early_ret_if(
            not_term(p_xs()),
            p_ret,
            p_cont,
            VclTerm::Let {
                var: xs,
                ty: list_int.clone(),
                val: Box::new(VclTerm::Container {
                    op: VclContainerOp::ListPush {
                        list: Box::new(VclTerm::var(xs)),
                        elem: Box::new(VclTerm::var(v)),
                    },
                    origin: None,
                }),
                body: Box::new(VclTerm::Call {
                    callee: DefId(3),
                    args: vec![VclTerm::var(xs)],
                    origin: None,
                }),
                origin: None,
            },
        );
        assert!(matches!(
            admit_env(&make_caller_env(
                "shadow_let_invalidates",
                xv_params.clone(),
                shadow_let_body,
            )),
            Err(KernelError::UnresolvedCalleePrecondition { .. })
        ));

        // 2. SSA mutation `let xs2 = list_push(xs, v)` invalidates P(xs) for `callee_p(xs2)`.
        let ssa_mut_body = early_ret_if(
            not_term(p_xs()),
            p_ret,
            p_cont,
            VclTerm::Let {
                var: xs2,
                ty: list_int.clone(),
                val: Box::new(VclTerm::Container {
                    op: VclContainerOp::ListPush {
                        list: Box::new(VclTerm::var(xs)),
                        elem: Box::new(VclTerm::var(v)),
                    },
                    origin: None,
                }),
                body: Box::new(VclTerm::Call {
                    callee: DefId(3),
                    args: vec![VclTerm::var(xs2)],
                    origin: None,
                }),
                origin: None,
            },
        );
        assert!(matches!(
            admit_env(&make_caller_env(
                "ssa_mut_invalidates",
                xv_params,
                ssa_mut_body,
            )),
            Err(KernelError::UnresolvedCalleePrecondition { .. })
        ));

        // 3. Guarded `false` arm CANNOT grant `P(xs) == true` to subsequent `_` arm!
        let guarded_match_body = VclTerm::Match {
            scrutinee: Box::new(p_xs()),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::Lit(VclValue::Bool(false)),
                    guard: Some(VclTerm::bool_lit(false)),
                    body: VclTerm::int_lit(-1),
                },
                VclMatchArm {
                    pattern: VclPattern::Wildcard,
                    guard: None,
                    body: VclTerm::Call {
                        callee: DefId(3),
                        args: vec![VclTerm::var(xs)],
                        origin: None,
                    },
                },
            ],
            origin: None,
        };
        assert!(matches!(
            admit_env(&make_caller_env(
                "guarded_match_no_complement",
                vec![(xs, "xs".into(), list_int.clone())],
                guarded_match_body,
            )),
            Err(KernelError::UnresolvedCalleePrecondition { .. })
        ));

        // 4. Shadowing binder in `match !b { false => -1, b => needs_false(b) }` MUST NOT inherit outer `!b`!
        let match_shadow_bool = VclTerm::Match {
            scrutinee: Box::new(not_term(VclTerm::var(b))),
            arms: vec![
                VclMatchArm {
                    pattern: VclPattern::Lit(VclValue::Bool(false)),
                    guard: None,
                    body: VclTerm::int_lit(-1),
                },
                VclMatchArm {
                    pattern: VclPattern::Bind(b),
                    guard: None,
                    body: VclTerm::Call {
                        callee: DefId(5),
                        args: vec![VclTerm::var(b)],
                        origin: None,
                    },
                },
            ],
            origin: None,
        };
        assert!(matches!(
            admit_env(&make_caller_env(
                "match_shadow_bool",
                vec![(b, "b".into(), VclType::Bool)],
                match_shadow_bool,
            )),
            Err(KernelError::UnresolvedCalleePrecondition { .. })
        ));

        // 5. Partial witness (only P(xs), missing Q(ys)) cannot discharge `P(xs) && Q(ys)`.
        let missing_q_body = early_ret_if(
            not_term(p_xs()),
            p_ret,
            p_cont,
            VclTerm::Call {
                callee: DefId(2),
                args: vec![VclTerm::var(xs), VclTerm::var(ys)],
                origin: None,
            },
        );
        assert!(matches!(
            admit_env(&make_caller_env("missing_q", xy_params, missing_q_body)),
            Err(KernelError::UnresolvedCalleePrecondition { .. })
        ));
    }

    #[test]
    fn k2_1_classical_nd_and_int_antisym_rules() {
        let a = VarId(0);
        let b = VarId(1);
        let env = admit_env(&VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "id_int".into(),
                version: None,
                origin: None,
                params: vec![(a, "a".into(), VclType::Int)],
                ret_ty: VclType::Int,
                requires: None,
                body: VclTerm::var(a),
            }],
            ..Default::default()
        })
        .unwrap();

        let le_ab = VclProp::BoolTrue(bin(VclBinOp::Le, VclTerm::var(a), VclTerm::var(b)));
        let le_ba = VclProp::BoolTrue(bin(VclBinOp::Le, VclTerm::var(b), VclTerm::var(a)));
        let eq_ab = VclProp::Eq(VclTerm::var(a), VclTerm::var(b));
        let absurd = VclProp::BoolTrue(VclTerm::bool_lit(false));

        // 1. Positive: (a <= b) ==> (b <= a) ==> (a == b) via IntAntisym + ByContradiction + NotIntro.
        let stmt = VclProp::Implies(
            Box::new(le_ab.clone()),
            Box::new(VclProp::Implies(
                Box::new(le_ba.clone()),
                Box::new(eq_ab.clone()),
            )),
        );
        let proof = ProofStep::ImplIntro {
            hyp_name: "h1".into(),
            antecedent: le_ab.clone(),
            body: Box::new(ProofStep::ImplIntro {
                hyp_name: "h2".into(),
                antecedent: le_ba.clone(),
                body: Box::new(ProofStep::ByContradiction {
                    hyp_name: "h_ne".into(),
                    target: Box::new(eq_ab.clone()),
                    proof_of_false: Box::new(ProofStep::Contradiction {
                        hyp_a: Box::new(ProofStep::IntAntisym {
                            le_proof: Box::new(ProofStep::Assume("h1".into())),
                            ge_proof: Box::new(ProofStep::Assume("h2".into())),
                        }),
                        hyp_b: Box::new(ProofStep::Assume("h_ne".into())),
                        target: absurd.clone(),
                    }),
                }),
            }),
        };

        // Also test NotIntro: a <= b ==> Not(Not(a <= b))
        let dne_stmt = VclProp::Implies(
            Box::new(le_ab.clone()),
            Box::new(VclProp::Not(Box::new(VclProp::Not(Box::new(
                le_ab.clone(),
            ))))),
        );
        let dne_proof = ProofStep::ImplIntro {
            hyp_name: "h".into(),
            antecedent: le_ab.clone(),
            body: Box::new(ProofStep::NotIntro {
                hyp_name: "h_not".into(),
                prop: Box::new(VclProp::Not(Box::new(le_ab.clone()))),
                proof_of_false: Box::new(ProofStep::Contradiction {
                    hyp_a: Box::new(ProofStep::Assume("h".into())),
                    hyp_b: Box::new(ProofStep::Assume("h_not".into())),
                    target: absurd.clone(),
                }),
            }),
        };

        let pm = ProofModule {
            module_name: "k21_classical".into(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![
                TheoremDecl {
                    theorem_id: "id_int::antisym".into(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![(a, "a".into(), VclType::Int), (b, "b".into(), VclType::Int)],
                    statement: stmt,
                    proof,
                },
                TheoremDecl {
                    theorem_id: "id_int::double_neg".into(),
                    target_def: DefId(0),
                    expected_target_digest: None,
                    params: vec![(a, "a".into(), VclType::Int), (b, "b".into(), VclType::Int)],
                    statement: dne_stmt,
                    proof: dne_proof,
                },
            ],
        };
        let certs = check_proof_against_obligations_with_source(
            &env,
            &[],
            &pm,
            1_000,
            "alethe-reconstructed",
        )
        .expect("classical rules must verify");
        assert_eq!(certs.len(), 2);
        assert_eq!(
            certs[0].proof_source.as_deref(),
            Some("alethe-reconstructed")
        );
        assert!(certs[0].rules_used.iter().any(|r| r == "ByContradiction"));
        assert!(certs[0].rules_used.iter().any(|r| r == "IntAntisym"));
        assert!(certs[1].rules_used.iter().any(|r| r == "NotIntro"));

        // 2. Negative: ByContradiction with non-absurd body MUST be rejected!
        let bad_bc = ProofModule {
            module_name: "bad_bc".into(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "id_int::bogus".into(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![],
                statement: VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(1)),
                proof: ProofStep::ByContradiction {
                    hyp_name: "h".into(),
                    target: Box::new(VclProp::Eq(VclTerm::int_lit(0), VclTerm::int_lit(1))),
                    proof_of_false: Box::new(ProofStep::Refl(VclTerm::int_lit(0))),
                },
            }],
        };
        assert!(matches!(
            check_proof(&env, &bad_bc, 1_000),
            Err(KernelError::ProofRejected { .. })
        ));

        // 3. Negative: IntAntisym with mismatched variables (`a <= b` and `a <= b`) MUST be rejected!
        let bad_anti = ProofModule {
            module_name: "bad_anti".into(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "id_int::bogus_anti".into(),
                target_def: DefId(0),
                expected_target_digest: None,
                params: vec![(a, "a".into(), VclType::Int), (b, "b".into(), VclType::Int)],
                statement: VclProp::Implies(Box::new(le_ab.clone()), Box::new(eq_ab.clone())),
                proof: ProofStep::ImplIntro {
                    hyp_name: "h1".into(),
                    antecedent: le_ab,
                    body: Box::new(ProofStep::IntAntisym {
                        le_proof: Box::new(ProofStep::Assume("h1".into())),
                        ge_proof: Box::new(ProofStep::Assume("h1".into())),
                    }),
                },
            }],
        };
        assert!(matches!(
            check_proof(&env, &bad_anti, 1_000),
            Err(KernelError::ProofRejected { .. })
        ));
    }

    // =========================================================================
    // K2.2 Unit Tests: First-Class Witness `Checked<T, P>`, `CheckedConstruct`,
    // `CheckedPred`, `CheckedValueFromProved`, and Two-Stage Anti-Circularity
    // =========================================================================

    fn make_is_nonzero_def(id: DefId) -> VclDef {
        VclDef {
            id,
            name: "is_nonzero".to_string(),
            version: None,
            params: vec![(VarId(0), "x".to_string(), VclType::Int)],
            ret_ty: VclType::Bool,
            requires: None,
            body: bin(VclBinOp::Ne, VclTerm::var(VarId(0)), VclTerm::int_lit(0)),
            origin: None,
        }
    }

    fn make_is_nonneg_def(id: DefId) -> VclDef {
        VclDef {
            id,
            name: "is_nonneg".to_string(),
            version: None,
            params: vec![(VarId(0), "x".to_string(), VclType::Int)],
            ret_ty: VclType::Bool,
            requires: None,
            body: bin(VclBinOp::Ge, VclTerm::var(VarId(0)), VclTerm::int_lit(0)),
            origin: None,
        }
    }

    #[test]
    fn k2_2_checked_eval_display_serde_and_defense_in_depth() {
        use std::collections::BTreeMap;

        assert_eq!(VCL_VERSION, "vcl-k2-v2");

        let pred_id = DefId(0);
        let checked_ty = VclType::Checked {
            inner: Box::new(VclType::Int),
            pred: pred_id,
        };
        assert_eq!(checked_ty.to_string(), "Checked<Int, Def#0>");
        assert!(
            !checked_ty.is_valid_map_key(),
            "Checked<T, P> must never be an ordered Map key"
        );

        let raw_env = VclEnv {
            defs: vec![make_is_nonzero_def(pred_id)],
            ..Default::default()
        };
        let env = admit_env(&raw_env).expect("is_nonzero admits cleanly");

        // 1. CheckedCheck returns Some(Checked(7)) for 7, and None for 0.
        let check_seven = VclTerm::CheckedCheck {
            inner_ty: VclType::Int,
            pred: pred_id,
            expr: Box::new(VclTerm::int_lit(7)),
            origin: None,
        };
        let (v_some, _) = eval_closed(&env, &check_seven, 100).unwrap();
        let expected_checked_seven = VclValue::Checked {
            inner_ty: VclType::Int,
            pred: pred_id,
            value: Box::new(VclValue::Int(BigInt::from(7))),
        };
        assert_eq!(expected_checked_seven.ty(), checked_ty);
        assert_eq!(expected_checked_seven.to_string(), "Checked<Int, Def#0>(7)");
        assert_eq!(
            v_some,
            VclValue::Option {
                elem_ty: checked_ty.clone(),
                value: Some(Box::new(expected_checked_seven.clone())),
            }
        );

        let check_zero = VclTerm::CheckedCheck {
            inner_ty: VclType::Int,
            pred: pred_id,
            expr: Box::new(VclTerm::int_lit(0)),
            origin: None,
        };
        let (v_none, _) = eval_closed(&env, &check_zero, 100).unwrap();
        assert_eq!(
            v_none,
            VclValue::Option {
                elem_ty: checked_ty.clone(),
                value: None,
            }
        );

        // 2. CheckedFromProved + CheckedValue evaluate cleanly when pred holds...
        let from_proved_ok = VclTerm::CheckedFromProved {
            site_id: 0,
            inner_ty: VclType::Int,
            pred: pred_id,
            expr: Box::new(VclTerm::int_lit(-42)),
            origin: None,
        };
        let (v_proved, _) = eval_closed(&env, &from_proved_ok, 100).unwrap();
        assert_eq!(
            v_proved,
            VclValue::Checked {
                inner_ty: VclType::Int,
                pred: pred_id,
                value: Box::new(VclValue::Int(BigInt::from(-42))),
            }
        );
        let unwrap_ok = VclTerm::CheckedValue {
            expr: Box::new(from_proved_ok.clone()),
            origin: None,
        };
        let (v_unwrapped, _) = eval_closed(&env, &unwrap_ok, 100).unwrap();
        assert_eq!(v_unwrapped, VclValue::Int(BigInt::from(-42)));

        // 3. ...AND defense-in-depth in `eval_closed` catches bogus CheckedFromProved(0)!
        let bogus_from_proved = VclTerm::CheckedFromProved {
            site_id: 9,
            inner_ty: VclType::Int,
            pred: pred_id,
            expr: Box::new(VclTerm::int_lit(0)),
            origin: None,
        };
        assert!(matches!(
            eval_closed(&env, &bogus_from_proved, 100),
            Err(KernelError::StuckDomainError {
                op: "checked_from_proved",
                ..
            })
        ));

        // 4. Pretty-printing, structural PartialEq, Clone, Display, and Serde round-trips.
        let mut names = BTreeMap::new();
        names.insert(VarId(5), "nz".to_string());
        assert_eq!(
            format_term(&check_seven, &raw_env, &names),
            "checked_check<Int, is_nonzero>(7)"
        );
        assert_eq!(
            format_term(&from_proved_ok, &raw_env, &names),
            "checked_from_proved<Int, is_nonzero>(-42)"
        );
        assert_eq!(
            format_term(
                &VclTerm::CheckedValue {
                    expr: Box::new(VclTerm::var(VarId(5))),
                    origin: None,
                },
                &raw_env,
                &names
            ),
            "checked_value(nz)"
        );
        assert_ne!(from_proved_ok, bogus_from_proved);
        assert_eq!(from_proved_ok.clone(), from_proved_ok);

        let json_term = serde_json::to_string(&unwrap_ok).unwrap();
        let back_term: VclTerm = serde_json::from_str(&json_term).unwrap();
        assert_eq!(back_term, unwrap_ok);

        let json_val = serde_json::to_string(&expected_checked_seven).unwrap();
        let back_val: VclValue = serde_json::from_str(&json_val).unwrap();
        assert_eq!(back_val, expected_checked_seven);

        let err = KernelError::UnresolvedCheckedConstruct {
            def: "make_nz".to_string(),
            pred: "is_nonzero".to_string(),
            site_id: 3,
            origin: None,
        };
        assert_eq!(
            err.to_string(),
            "unresolved Checked::from_proved obligation (site #3, predicate 'is_nonzero') in 'make_nz'"
        );
    }

    #[test]
    fn k2_2_validate_type_cycles_and_check_value_forged_checked_rejection() {
        let pred_id = DefId(0);
        let env = admit_env(&VclEnv {
            defs: vec![make_is_nonzero_def(pred_id)],
            ..Default::default()
        })
        .unwrap();

        let reg = crate::admit::TypeRegistry::from_admitted(&env);
        let checked_nz_ty = VclType::Checked {
            inner: Box::new(VclType::Int),
            pred: pred_id,
        };

        // 1. Valid Checked value passes `TypeRegistry::check_value`.
        let valid_val = VclValue::Checked {
            inner_ty: VclType::Int,
            pred: pred_id,
            value: Box::new(VclValue::Int(BigInt::from(19))),
        };
        assert_eq!(
            reg.check_value(&valid_val, Some(&checked_nz_ty), "test", &None)
                .unwrap(),
            checked_nz_ty
        );

        // 2. Forged Checked value (0 violates is_nonzero) is REJECTED by `check_value`!
        let forged_val = VclValue::Checked {
            inner_ty: VclType::Int,
            pred: pred_id,
            value: Box::new(VclValue::Int(BigInt::from(0))),
        };
        assert!(matches!(
            reg.check_value(&forged_val, Some(&checked_nz_ty), "test", &None),
            Err(KernelError::TypeMismatch { .. })
        ));

        // 3. Forged Checked literal inside `eval_closed`, inside `VclDef`, and inside `ProofStep`
        //    (including literal pattern in `VclDef`) MUST all be rejected!
        assert!(matches!(
            eval_closed(
                &env,
                &VclTerm::Lit {
                    value: forged_val.clone(),
                    origin: None,
                },
                100
            ),
            Err(KernelError::TypeMismatch { .. })
        ));

        let bad_lit_def_env = VclEnv {
            defs: vec![
                make_is_nonzero_def(pred_id),
                VclDef {
                    id: DefId(1),
                    name: "smuggle_lit".to_string(),
                    version: None,
                    params: vec![],
                    ret_ty: checked_nz_ty.clone(),
                    requires: None,
                    body: VclTerm::Lit {
                        value: forged_val.clone(),
                        origin: None,
                    },
                    origin: None,
                },
            ],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&bad_lit_def_env),
            Err(KernelError::TypeMismatch { .. })
        ));

        let bad_proof = ProofModule {
            module_name: "forged_checked_lit".into(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "is_nonzero::forged".into(),
                target_def: pred_id,
                expected_target_digest: None,
                params: vec![],
                statement: VclProp::BoolTrue(VclTerm::Call {
                    callee: pred_id,
                    args: vec![VclTerm::CheckedValue {
                        expr: Box::new(VclTerm::Lit {
                            value: forged_val,
                            origin: None,
                        }),
                        origin: None,
                    }],
                    origin: None,
                }),
                proof: ProofStep::CheckedPred(VclTerm::Lit {
                    value: VclValue::Checked {
                        inner_ty: VclType::Int,
                        pred: pred_id,
                        value: Box::new(VclValue::Int(BigInt::from(0))),
                    },
                    origin: None,
                }),
            }],
        };
        assert!(matches!(
            check_proof(&env, &bad_proof, 1_000),
            Err(KernelError::ProofRejected { .. })
        ));

        // 4. Invalid Checked<T, P> predicate signatures & Map<Checked, _> rejected.
        assert!(matches!(
            admit_env(&VclEnv {
                defs: vec![
                    make_is_nonzero_def(pred_id),
                    VclDef {
                        id: DefId(1),
                        name: "bad_map_key".into(),
                        version: None,
                        params: vec![(
                            VarId(0),
                            "m".into(),
                            VclType::Map(Box::new(checked_nz_ty.clone()), Box::new(VclType::Int)),
                        )],
                        ret_ty: VclType::Int,
                        requires: None,
                        body: VclTerm::int_lit(0),
                        origin: None,
                    },
                ],
                ..Default::default()
            }),
            Err(KernelError::InvalidMapKeyType { .. })
        ));

        // Predicate with `requires` rejected.
        let pred_with_req = VclDef {
            id: DefId(0),
            name: "partial_pred".into(),
            version: None,
            params: vec![(VarId(0), "x".into(), VclType::Int)],
            ret_ty: VclType::Bool,
            requires: Some(bin(
                VclBinOp::Gt,
                VclTerm::var(VarId(0)),
                VclTerm::int_lit(0),
            )),
            body: VclTerm::bool_lit(true),
            origin: None,
        };
        assert!(matches!(
            admit_env(&VclEnv {
                defs: vec![
                    pred_with_req,
                    VclDef {
                        id: DefId(1),
                        name: "use_partial".into(),
                        version: None,
                        params: vec![(
                            VarId(1),
                            "c".into(),
                            VclType::Checked {
                                inner: Box::new(VclType::Int),
                                pred: DefId(0),
                            },
                        )],
                        ret_ty: VclType::Int,
                        requires: None,
                        body: VclTerm::int_lit(0),
                        origin: None,
                    },
                ],
                ..Default::default()
            }),
            Err(KernelError::TypeMismatch { .. })
        ));

        // 5. Cyclic predicate types (direct, via Struct, and via predicate body) rejected as CyclicDefinition!
        let self_pred = VclDef {
            id: DefId(0),
            name: "cyc_pred".into(),
            version: None,
            params: vec![(
                VarId(0),
                "c".into(),
                VclType::Checked {
                    inner: Box::new(VclType::Int),
                    pred: DefId(0),
                },
            )],
            ret_ty: VclType::Bool,
            requires: None,
            body: VclTerm::bool_lit(true),
            origin: None,
        };
        assert!(matches!(
            admit_env(&VclEnv {
                defs: vec![self_pred],
                ..Default::default()
            }),
            Err(KernelError::CyclicDefinition { .. })
        ));

        let struct_cycle_env = VclEnv {
            structs: vec![VclStructDecl {
                id: StructId(0),
                name: "Wrap".into(),
                fields: vec![(
                    "inner".into(),
                    VclType::Checked {
                        inner: Box::new(VclType::Struct(StructId(0))),
                        pred: DefId(0),
                    },
                )],
            }],
            enums: vec![],
            defs: vec![VclDef {
                id: DefId(0),
                name: "is_good_wrap".into(),
                version: None,
                params: vec![(VarId(0), "w".into(), VclType::Struct(StructId(0)))],
                ret_ty: VclType::Bool,
                requires: None,
                body: VclTerm::bool_lit(true),
                origin: None,
            }],
            source_policy_digest: None,
        };
        assert!(matches!(
            admit_env(&struct_cycle_env),
            Err(KernelError::CyclicDefinition { .. })
        ));

        let body_cycle_env = VclEnv {
            defs: vec![VclDef {
                id: DefId(0),
                name: "body_cyc".into(),
                version: None,
                params: vec![(VarId(0), "x".into(), VclType::Int)],
                ret_ty: VclType::Bool,
                requires: None,
                body: VclTerm::Match {
                    scrutinee: Box::new(VclTerm::CheckedCheck {
                        inner_ty: VclType::Int,
                        pred: DefId(0),
                        expr: Box::new(VclTerm::var(VarId(0))),
                        origin: None,
                    }),
                    arms: vec![
                        VclMatchArm {
                            pattern: VclPattern::OptionSome(Box::new(VclPattern::Wildcard)),
                            guard: None,
                            body: VclTerm::bool_lit(true),
                        },
                        VclMatchArm {
                            pattern: VclPattern::OptionNone,
                            guard: None,
                            body: VclTerm::bool_lit(false),
                        },
                    ],
                    origin: None,
                },
                origin: None,
            }],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&body_cycle_env),
            Err(KernelError::CyclicDefinition { .. })
        ));
    }

    #[test]
    fn k2_2_path_facts_auto_discharge_arithmetic_propagation_and_digest_transitivity() {
        //Note: declare `safe_div` with DefId(0) BEFORE `is_nonzero` with DefId(5)
        // to also test topological ordering when `Checked<Int, DefId(5)>` has higher DefId!
        let pred_nz = DefId(5);
        let pred_pct = DefId(6);
        let nz_ty = VclType::Checked {
            inner: Box::new(VclType::Int),
            pred: pred_nz,
        };
        let pct_ty = VclType::Checked {
            inner: Box::new(VclType::U64),
            pred: pred_pct,
        };

        let is_pct_def = VclDef {
            id: pred_pct,
            name: "is_pct".into(),
            version: None,
            params: vec![(VarId(0), "u".into(), VclType::U64)],
            ret_ty: VclType::Bool,
            requires: None,
            body: VclTerm::and_short_circuit(
                bin(VclBinOp::Ge, VclTerm::var(VarId(0)), VclTerm::u64_lit(1)),
                bin(VclBinOp::Le, VclTerm::var(VarId(0)), VclTerm::u64_lit(100)),
                None,
            ),
            origin: None,
        };

        // 1. `safe_div(a, nz) = a / nz.value()` discharges division-by-zero from Checked param!
        let safe_div = VclDef {
            id: DefId(0),
            name: "safe_div".into(),
            version: None,
            params: vec![
                (VarId(1), "a".into(), VclType::Int),
                (VarId(2), "nz".into(), nz_ty.clone()),
            ],
            ret_ty: VclType::Int,
            requires: None,
            body: bin(
                VclBinOp::Div,
                VclTerm::var(VarId(1)),
                VclTerm::CheckedValue {
                    expr: Box::new(VclTerm::var(VarId(2))),
                    origin: None,
                },
            ),
            origin: None,
        };

        // 2. `nonzero_reciprocal_bound(x)` auto-discharges `Checked::from_proved(x)` in `else` branch!
        let make_nz = VclDef {
            id: DefId(1),
            name: "nonzero_reciprocal_bound".into(),
            version: None,
            params: vec![(VarId(10), "x".into(), VclType::Int)],
            ret_ty: VclType::Option(Box::new(nz_ty.clone())),
            requires: None,
            body: VclTerm::If {
                cond: Box::new(bin(
                    VclBinOp::Eq,
                    VclTerm::var(VarId(10)),
                    VclTerm::int_lit(0),
                )),
                then_branch: Box::new(VclTerm::NoneLit {
                    elem_ty: nz_ty.clone(),
                    origin: None,
                }),
                else_branch: Box::new(VclTerm::SomeLit {
                    elem_ty: nz_ty.clone(),
                    value: Box::new(VclTerm::CheckedFromProved {
                        site_id: 0,
                        inner_ty: VclType::Int,
                        pred: pred_nz,
                        expr: Box::new(VclTerm::var(VarId(10))),
                        origin: None,
                    }),
                    origin: None,
                }),
                origin: None,
            },
            origin: None,
        };

        // 3. Pattern-bound `Some(s)` from `Checked::check` + u64 bounds from `is_pct(p.value())`.
        let check_and_div = VclDef {
            id: DefId(2),
            name: "check_and_div".into(),
            version: None,
            params: vec![(VarId(20), "x".into(), VclType::Int)],
            ret_ty: VclType::Int,
            requires: None,
            body: VclTerm::Match {
                scrutinee: Box::new(VclTerm::CheckedCheck {
                    inner_ty: VclType::Int,
                    pred: pred_nz,
                    expr: Box::new(VclTerm::var(VarId(20))),
                    origin: None,
                }),
                arms: vec![
                    VclMatchArm {
                        pattern: VclPattern::OptionSome(Box::new(VclPattern::Bind(VarId(21)))),
                        guard: None,
                        body: bin(
                            VclBinOp::Div,
                            VclTerm::int_lit(100),
                            VclTerm::CheckedValue {
                                expr: Box::new(VclTerm::var(VarId(21))),
                                origin: None,
                            },
                        ),
                    },
                    VclMatchArm {
                        pattern: VclPattern::OptionNone,
                        guard: None,
                        body: VclTerm::int_lit(0),
                    },
                ],
                origin: None,
            },
            origin: None,
        };

        let scale_pct = VclDef {
            id: DefId(3),
            name: "scale_pct".into(),
            version: None,
            params: vec![(VarId(30), "p".into(), pct_ty)],
            ret_ty: VclType::U64,
            requires: None,
            body: {
                let pv = VclTerm::CheckedValue {
                    expr: Box::new(VclTerm::var(VarId(30))),
                    origin: None,
                };
                bin(
                    VclBinOp::Add,
                    bin(VclBinOp::Div, VclTerm::u64_lit(1_000), pv.clone()),
                    bin(VclBinOp::Sub, VclTerm::u64_lit(100), pv),
                )
            },
            origin: None,
        };

        let env_v1 = VclEnv {
            defs: vec![
                safe_div.clone(),
                make_nz,
                check_and_div,
                scale_pct,
                make_is_nonzero_def(pred_nz),
                is_pct_def.clone(),
            ],
            ..Default::default()
        };
        let admitted =
            admit_env(&env_v1).expect("PathFacts must auto-discharge all Checked invariants");

        let (div_res, _) = eval_closed(
            &admitted,
            &VclTerm::Call {
                callee: DefId(2),
                args: vec![VclTerm::int_lit(25)],
                origin: None,
            },
            200,
        )
        .unwrap();
        assert_eq!(div_res, VclValue::Int(BigInt::from(4)));

        // 4. Removing guard on `from_proved(x)` MUST fail with `UnresolvedCheckedConstruct`.
        let unguarded_env = VclEnv {
            defs: vec![
                make_is_nonzero_def(pred_nz),
                VclDef {
                    id: DefId(10),
                    name: "unguarded_nz".into(),
                    version: None,
                    params: vec![(VarId(1), "x".into(), VclType::Int)],
                    ret_ty: nz_ty,
                    requires: None,
                    body: VclTerm::CheckedFromProved {
                        site_id: 7,
                        inner_ty: VclType::Int,
                        pred: pred_nz,
                        expr: Box::new(VclTerm::var(VarId(1))),
                        origin: None,
                    },
                    origin: None,
                },
            ],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&unguarded_env),
            Err(KernelError::UnresolvedCheckedConstruct {
                ref def,
                ref pred,
                site_id: 7,
                ..
            }) if def == "unguarded_nz" && pred == "is_nonzero"
        ));

        // `compute_vcl_env_digests` succeeds on `unguarded_env`, but still rejects `100 / 0`!
        let (pre_digests, pre_env_digest) = compute_vcl_env_digests(&unguarded_env).unwrap();
        assert!(pre_digests.contains_key(&DefId(10)));
        assert!(!pre_env_digest.is_empty());

        let broken_div_env = VclEnv {
            defs: vec![
                make_is_nonzero_def(pred_nz),
                VclDef {
                    id: DefId(11),
                    name: "unguarded_plus_div0".into(),
                    version: None,
                    params: vec![(VarId(1), "x".into(), VclType::Int)],
                    ret_ty: VclType::Int,
                    requires: None,
                    body: bin(
                        VclBinOp::Add,
                        VclTerm::CheckedValue {
                            expr: Box::new(VclTerm::CheckedFromProved {
                                site_id: 0,
                                inner_ty: VclType::Int,
                                pred: pred_nz,
                                expr: Box::new(VclTerm::var(VarId(1))),
                                origin: None,
                            }),
                            origin: None,
                        },
                        bin(VclBinOp::Div, VclTerm::int_lit(100), VclTerm::int_lit(0)),
                    ),
                    origin: None,
                },
            ],
            ..Default::default()
        };
        assert!(matches!(
            compute_vcl_env_digests(&broken_div_env),
            Err(KernelError::UnresolvedDomainCheck { op: "div", .. })
        ));

        // 5. Tampering with `is_nonzero` body MUST change `safe_div`'s digest even though
        //    `safe_div`'s body only mentions `nz.value()` and not `Call(is_nonzero, ...)`!
        let modified_pred = VclDef {
            id: pred_nz,
            name: "is_nonzero".into(),
            version: None,
            params: vec![(VarId(0), "x".into(), VclType::Int)],
            ret_ty: VclType::Bool,
            requires: None,
            body: bin(VclBinOp::Gt, VclTerm::var(VarId(0)), VclTerm::int_lit(0)),
            origin: None,
        };
        let env_v2 = VclEnv {
            defs: vec![safe_div, modified_pred, is_pct_def],
            ..Default::default()
        };
        let admitted_v2 = admit_env(&env_v2).unwrap();
        assert_ne!(
            admitted.get(DefId(0)).unwrap().digest,
            admitted_v2.get(DefId(0)).unwrap().digest,
            "modifying predicate P must change target_digest of functions taking Checked<T, P>"
        );
    }

    #[test]
    fn k2_2_two_stage_admit_env_with_proof_module_checked_pred_reduce_and_anti_circularity() {
        let pred_nn = DefId(0);
        let add_nn = DefId(1);
        let clamp_nn = DefId(2);
        let nonneg_ty = VclType::Checked {
            inner: Box::new(VclType::Int),
            pred: pred_nn,
        };

        // `add_nonneg(a: NonNegInt, b: NonNegInt) -> NonNegInt { NonNegInt::from_proved#0(a.value() + b.value()) }`
        let a_var = VarId(10);
        let b_var = VarId(11);
        let a_val = VclTerm::CheckedValue {
            expr: Box::new(VclTerm::var(a_var)),
            origin: None,
        };
        let b_val = VclTerm::CheckedValue {
            expr: Box::new(VclTerm::var(b_var)),
            origin: None,
        };
        let sum_ab = bin(VclBinOp::Add, a_val.clone(), b_val.clone());

        let add_nonneg_def = VclDef {
            id: add_nn,
            name: "add_nonneg".into(),
            version: None,
            params: vec![
                (a_var, "a".into(), nonneg_ty.clone()),
                (b_var, "b".into(), nonneg_ty.clone()),
            ],
            ret_ty: nonneg_ty.clone(),
            requires: None,
            body: VclTerm::CheckedFromProved {
                site_id: 0,
                inner_ty: VclType::Int,
                pred: pred_nn,
                expr: Box::new(sum_ab.clone()),
                origin: None,
            },
            origin: None,
        };

        // `clamp_abs(x: Int) -> NonNegInt { if x >= 0 { NonNegInt::from_proved#0(x) } else { NonNegInt::from_proved#1(-x) } }`
        // Note: site #0 (`x >= 0 => x >= 0`) IS auto-discharged by PathFacts, while site #1
        // (`!(x >= 0) => -x >= 0`) requires LIA / CheckedConstruct proof!
        let x_var = VarId(20);
        let neg_x = VclTerm::Unary {
            op: VclUnaryOp::Neg,
            expr: Box::new(VclTerm::var(x_var)),
            origin: None,
        };
        let clamp_def = VclDef {
            id: clamp_nn,
            name: "clamp_abs".into(),
            version: None,
            params: vec![(x_var, "x".into(), VclType::Int)],
            ret_ty: nonneg_ty.clone(),
            requires: None,
            body: VclTerm::If {
                cond: Box::new(bin(VclBinOp::Ge, VclTerm::var(x_var), VclTerm::int_lit(0))),
                then_branch: Box::new(VclTerm::CheckedFromProved {
                    site_id: 0,
                    inner_ty: VclType::Int,
                    pred: pred_nn,
                    expr: Box::new(VclTerm::var(x_var)),
                    origin: None,
                }),
                else_branch: Box::new(VclTerm::CheckedFromProved {
                    site_id: 1,
                    inner_ty: VclType::Int,
                    pred: pred_nn,
                    expr: Box::new(neg_x.clone()),
                    origin: None,
                }),
                origin: None,
            },
            origin: None,
        };

        let raw_env = VclEnv {
            defs: vec![make_is_nonneg_def(pred_nn), add_nonneg_def, clamp_def],
            ..Default::default()
        };

        // 1. Plain `admit_env` rejects unproved CheckedFromProved.
        assert!(matches!(
            admit_env(&raw_env),
            Err(KernelError::UnresolvedCheckedConstruct { .. })
        ));

        // 2. `unproved_checked_sites_in_env` reports ONLY add_nonneg#0 and clamp_abs#1
        //    (clamp_abs#0 was auto-discharged by PathFacts!), and `admit_prefix_for_obligations`
        //    admits `is_nonneg` while omitting `add_nonneg` and `clamp_abs`.
        let unproved = unproved_checked_sites_in_env(&raw_env).unwrap();
        assert_eq!(unproved.len(), 2);
        assert_eq!(unproved[0].0, add_nn);
        assert_eq!(unproved[0].1, "add_nonneg");
        assert_eq!(unproved[0].2, 0);
        assert_eq!(unproved[0].3, pred_nn);
        assert_eq!(unproved[1].0, clamp_nn);
        assert_eq!(unproved[1].1, "clamp_abs");
        assert_eq!(unproved[1].2, 1);
        assert_eq!(unproved[1].3, pred_nn);

        let prefix = admit_prefix_for_obligations(&raw_env).unwrap();
        assert!(prefix.get(pred_nn).is_some());
        assert!(prefix.get(add_nn).is_none());
        assert!(prefix.get(clamp_nn).is_none());

        // 3. Build ProofModule proving:
        //    (a) `add_nonneg::checked::checked_0` using `ProofStep::CheckedPred(a)` + `CheckedPred(b)` + `LinearArith`,
        //    (b) `clamp_abs::checked::checked_1` using `CaseSplit(x >= 0)` + `IfTrue`/`IfFalse` + `LinearArith`,
        //    (c) `add_nonneg::ensures::ensures_0`: `add_nonneg(a, b).value() == a.value() + b.value()`
        //        using `DefUnfold(add_nonneg)` + `Cong(.value())` + `ReduceRule::CheckedValueFromProved`!
        let call_is_nn = |arg: VclTerm| VclTerm::Call {
            callee: pred_nn,
            args: vec![arg],
            origin: None,
        };
        let ge_zero = |arg: VclTerm| bin(VclBinOp::Ge, arg, VclTerm::int_lit(0));

        // Proof of `add_nonneg::checked::checked_0`: `BoolTrue(is_nonneg(a.value() + b.value()))`
        let add_checked_stmt = VclProp::BoolTrue(call_is_nn(sum_ab.clone()));
        let add_checked_proof = ProofStep::Cut {
            name: "ha_pred".into(),
            prop: VclProp::BoolTrue(call_is_nn(a_val.clone())),
            proof: Box::new(ProofStep::CheckedPred(VclTerm::var(a_var))),
            cont: Box::new(ProofStep::Cut {
                name: "ha_ge".into(),
                prop: VclProp::BoolTrue(ge_zero(a_val.clone())),
                proof: Box::new(ProofStep::Rewrite {
                    eq_proof: Box::new(ProofStep::DefUnfold {
                        callee: pred_nn,
                        args: vec![a_val.clone()],
                        precond_proofs: vec![],
                    }),
                    dir: RewriteDir::LeftToRight,
                    base_proof: Box::new(ProofStep::Assume("ha_pred".into())),
                    result_prop: VclProp::BoolTrue(ge_zero(a_val.clone())),
                }),
                cont: Box::new(ProofStep::Cut {
                    name: "hb_pred".into(),
                    prop: VclProp::BoolTrue(call_is_nn(b_val.clone())),
                    proof: Box::new(ProofStep::CheckedPred(VclTerm::var(b_var))),
                    cont: Box::new(ProofStep::Cut {
                        name: "hb_ge".into(),
                        prop: VclProp::BoolTrue(ge_zero(b_val.clone())),
                        proof: Box::new(ProofStep::Rewrite {
                            eq_proof: Box::new(ProofStep::DefUnfold {
                                callee: pred_nn,
                                args: vec![b_val.clone()],
                                precond_proofs: vec![],
                            }),
                            dir: RewriteDir::LeftToRight,
                            base_proof: Box::new(ProofStep::Assume("hb_pred".into())),
                            result_prop: VclProp::BoolTrue(ge_zero(b_val.clone())),
                        }),
                        cont: Box::new(ProofStep::Cut {
                            name: "hsum_ge".into(),
                            prop: VclProp::BoolTrue(ge_zero(sum_ab.clone())),
                            proof: Box::new(ProofStep::LinearArith {
                                goal: VclProp::BoolTrue(ge_zero(sum_ab.clone())),
                                hyps: vec![
                                    ("ha_ge".into(), BigInt::from(1)),
                                    ("hb_ge".into(), BigInt::from(1)),
                                ],
                            }),
                            cont: Box::new(ProofStep::Rewrite {
                                eq_proof: Box::new(ProofStep::DefUnfold {
                                    callee: pred_nn,
                                    args: vec![sum_ab.clone()],
                                    precond_proofs: vec![],
                                }),
                                dir: RewriteDir::RightToLeft,
                                base_proof: Box::new(ProofStep::Assume("hsum_ge".into())),
                                result_prop: add_checked_stmt.clone(),
                            }),
                        }),
                    }),
                }),
            }),
        };

        // Proof of `clamp_abs::checked::checked_1`:
        // `BoolTrue(if x >= 0 then true else is_nonneg(-x))`
        let cond_x_ge_0 = ge_zero(VclTerm::var(x_var));
        let clamp_vc_term = VclTerm::If {
            cond: Box::new(cond_x_ge_0.clone()),
            then_branch: Box::new(VclTerm::bool_lit(true)),
            else_branch: Box::new(call_is_nn(neg_x.clone())),
            origin: None,
        };
        let clamp_checked_stmt = VclProp::BoolTrue(clamp_vc_term.clone());
        let if_true_term = VclTerm::If {
            cond: Box::new(VclTerm::bool_lit(true)),
            then_branch: Box::new(VclTerm::bool_lit(true)),
            else_branch: Box::new(call_is_nn(neg_x.clone())),
            origin: None,
        };
        let if_false_term = VclTerm::If {
            cond: Box::new(VclTerm::bool_lit(false)),
            then_branch: Box::new(VclTerm::bool_lit(true)),
            else_branch: Box::new(call_is_nn(neg_x.clone())),
            origin: None,
        };
        let clamp_checked_proof = ProofStep::CaseSplit {
            cond: cond_x_ge_0.clone(),
            true_hyp: "hx_pos".into(),
            then_proof: Box::new(ProofStep::BoolTrueIntro(Box::new(ProofStep::Trans(
                Box::new(ProofStep::Cong {
                    template: VclTerm::If {
                        cond: Box::new(VclTerm::var(VarId(99))),
                        then_branch: Box::new(VclTerm::bool_lit(true)),
                        else_branch: Box::new(call_is_nn(neg_x.clone())),
                        origin: None,
                    },
                    holes: vec![(VarId(99), ProofStep::Assume("hx_pos".into()))],
                }),
                Box::new(ProofStep::StepReduce {
                    from: if_true_term,
                    to: VclTerm::bool_lit(true),
                    rule: ReduceRule::IfTrue,
                }),
            )))),
            false_hyp: "hx_neg".into(),
            else_proof: Box::new(ProofStep::Cut {
                name: "h_negx_ge".into(),
                prop: VclProp::BoolTrue(ge_zero(neg_x.clone())),
                proof: Box::new(ProofStep::LinearArith {
                    goal: VclProp::BoolTrue(ge_zero(neg_x.clone())),
                    hyps: vec![("hx_neg".into(), BigInt::from(1))],
                }),
                cont: Box::new(ProofStep::Cut {
                    name: "h_nn_negx".into(),
                    prop: VclProp::BoolTrue(call_is_nn(neg_x.clone())),
                    proof: Box::new(ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::DefUnfold {
                            callee: pred_nn,
                            args: vec![neg_x.clone()],
                            precond_proofs: vec![],
                        }),
                        dir: RewriteDir::RightToLeft,
                        base_proof: Box::new(ProofStep::Assume("h_negx_ge".into())),
                        result_prop: VclProp::BoolTrue(call_is_nn(neg_x.clone())),
                    }),
                    cont: Box::new(ProofStep::Rewrite {
                        eq_proof: Box::new(ProofStep::Trans(
                            Box::new(ProofStep::Cong {
                                template: VclTerm::If {
                                    cond: Box::new(VclTerm::var(VarId(99))),
                                    then_branch: Box::new(VclTerm::bool_lit(true)),
                                    else_branch: Box::new(call_is_nn(neg_x.clone())),
                                    origin: None,
                                },
                                holes: vec![(VarId(99), ProofStep::Assume("hx_neg".into()))],
                            }),
                            Box::new(ProofStep::StepReduce {
                                from: if_false_term,
                                to: call_is_nn(neg_x.clone()),
                                rule: ReduceRule::IfFalse,
                            }),
                        )),
                        dir: RewriteDir::RightToLeft,
                        base_proof: Box::new(ProofStep::Assume("h_nn_negx".into())),
                        result_prop: clamp_checked_stmt.clone(),
                    }),
                }),
            }),
        };

        // Proof of `add_nonneg::ensures::ensures_0`:
        // `(add_nonneg(a, b)).value() == a.value() + b.value()`
        let call_add = VclTerm::Call {
            callee: add_nn,
            args: vec![VclTerm::var(a_var), VclTerm::var(b_var)],
            origin: None,
        };
        let lhs_ens = VclTerm::CheckedValue {
            expr: Box::new(call_add),
            origin: None,
        };
        let unfolded_checked = VclTerm::CheckedValue {
            expr: Box::new(VclTerm::CheckedFromProved {
                site_id: 0,
                inner_ty: VclType::Int,
                pred: pred_nn,
                expr: Box::new(sum_ab.clone()),
                origin: None,
            }),
            origin: None,
        };
        let add_ensures_stmt = VclProp::Eq(lhs_ens, sum_ab.clone());
        let add_ensures_proof = ProofStep::Trans(
            Box::new(ProofStep::Cong {
                template: VclTerm::CheckedValue {
                    expr: Box::new(VclTerm::var(VarId(98))),
                    origin: None,
                },
                holes: vec![(
                    VarId(98),
                    ProofStep::DefUnfold {
                        callee: add_nn,
                        args: vec![VclTerm::var(a_var), VclTerm::var(b_var)],
                        precond_proofs: vec![],
                    },
                )],
            }),
            Box::new(ProofStep::StepReduce {
                from: unfolded_checked,
                to: sum_ab.clone(),
                rule: ReduceRule::CheckedValueFromProved,
            }),
        );

        let ensures_ob = ProofObligation {
            id: ObligationId {
                property_kind: PropertyKind::ContractEnsures,
                target_name: "add_nonneg".into(),
                target_version: None,
                contract_name: "AddNonNegSpec".into(),
                contract_version: None,
                law_name: "ensures_0".into(),
            },
            target_def: add_nn,
            goal: close_theorem_prop(
                &[
                    (a_var, "a".into(), nonneg_ty.clone()),
                    (b_var, "b".into(), nonneg_ty.clone()),
                ],
                &add_ensures_stmt,
            ),
        };
        let checked_ob_0 = ProofObligation {
            id: ObligationId {
                property_kind: PropertyKind::CheckedConstruct,
                target_name: "add_nonneg".into(),
                target_version: None,
                contract_name: "add_nonneg".into(),
                contract_version: None,
                law_name: "checked_0".into(),
            },
            target_def: add_nn,
            goal: checked_site_vc_prop(&raw_env.defs[1], 0).unwrap(),
        };
        assert_eq!(
            checked_ob_0.id.theorem_key(),
            "add_nonneg::checked::checked_0"
        );
        assert_eq!(
            checked_ob_0.id.display_id(),
            "checked:add_nonneg/checked_0@add_nonneg"
        );

        let pm = ProofModule {
            module_name: "checked_k22".into(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![
                TheoremDecl {
                    theorem_id: "add_nonneg::checked::checked_0".into(),
                    target_def: add_nn,
                    expected_target_digest: None,
                    params: vec![
                        (a_var, "a".into(), nonneg_ty.clone()),
                        (b_var, "b".into(), nonneg_ty.clone()),
                    ],
                    statement: add_checked_stmt,
                    proof: add_checked_proof,
                },
                TheoremDecl {
                    theorem_id: "checked:clamp_abs/checked_1@clamp_abs".into(),
                    target_def: clamp_nn,
                    expected_target_digest: None,
                    params: vec![(x_var, "x".into(), VclType::Int)],
                    statement: clamp_checked_stmt,
                    proof: clamp_checked_proof,
                },
                TheoremDecl {
                    theorem_id: "add_nonneg::ensures::ensures_0".into(),
                    target_def: add_nn,
                    expected_target_digest: None,
                    params: vec![
                        (a_var, "a".into(), nonneg_ty.clone()),
                        (b_var, "b".into(), nonneg_ty.clone()),
                    ],
                    statement: add_ensures_stmt,
                    proof: add_ensures_proof,
                },
            ],
        };

        let (pre_def_digests, pre_env_digest) = compute_vcl_env_digests(&raw_env).unwrap();
        let (full_admitted, certs) =
            admit_env_with_proof_module(&raw_env, &[checked_ob_0, ensures_ob], &pm, 5_000, "vpf")
                .expect("two-stage CheckedConstruct + ContractEnsures proof must verify");

        assert_eq!(full_admitted.env_digest(), pre_env_digest);
        for (&did, d_hash) in &pre_def_digests {
            assert_eq!(&full_admitted.get(did).unwrap().digest, d_hash);
        }
        assert_eq!(certs.len(), 3);
        assert_eq!(certs[0].vcl_version, "vcl-k2-v2");
        assert_eq!(certs[0].property_kind, PropertyKind::CheckedConstruct);
        assert!(certs[0].rules_used.iter().any(|r| r == "CheckedPred"));
        assert_eq!(certs[1].property_kind, PropertyKind::CheckedConstruct);
        assert_eq!(certs[2].property_kind, PropertyKind::ContractEnsures);
        assert!(
            certs[2]
                .rules_used
                .iter()
                .any(|r| r == "StepReduce::CheckedValueFromProved")
        );

        // 4. ANTI-CIRCULARITY: A bogus function `bad_self(x: Int) -> NonNegInt { NonNegInt::from_proved(x) }`
        //    attempting to prove `is_nonneg(x)` by unfolding `bad_self(x)` itself (either directly or via a lemma!)
        //    MUST be rejected!
        let bad_id = DefId(1);
        let bad_env = VclEnv {
            defs: vec![
                make_is_nonneg_def(pred_nn),
                VclDef {
                    id: bad_id,
                    name: "bad_self".into(),
                    version: None,
                    params: vec![(x_var, "x".into(), VclType::Int)],
                    ret_ty: nonneg_ty.clone(),
                    requires: None,
                    body: VclTerm::CheckedFromProved {
                        site_id: 0,
                        inner_ty: VclType::Int,
                        pred: pred_nn,
                        expr: Box::new(VclTerm::var(x_var)),
                        origin: None,
                    },
                    origin: None,
                },
            ],
            ..Default::default()
        };
        let call_bad = VclTerm::Call {
            callee: bad_id,
            args: vec![VclTerm::var(x_var)],
            origin: None,
        };
        let circular_step = ProofStep::Rewrite {
            eq_proof: Box::new(ProofStep::Trans(
                Box::new(ProofStep::Cong {
                    template: VclTerm::CheckedValue {
                        expr: Box::new(VclTerm::var(VarId(77))),
                        origin: None,
                    },
                    holes: vec![(
                        VarId(77),
                        ProofStep::DefUnfold {
                            callee: bad_id,
                            args: vec![VclTerm::var(x_var)],
                            precond_proofs: vec![],
                        },
                    )],
                }),
                Box::new(ProofStep::StepReduce {
                    from: VclTerm::CheckedValue {
                        expr: Box::new(VclTerm::CheckedFromProved {
                            site_id: 0,
                            inner_ty: VclType::Int,
                            pred: pred_nn,
                            expr: Box::new(VclTerm::var(x_var)),
                            origin: None,
                        }),
                        origin: None,
                    },
                    to: VclTerm::var(x_var),
                    rule: ReduceRule::CheckedValueFromProved,
                }),
            )),
            dir: RewriteDir::LeftToRight,
            base_proof: Box::new(ProofStep::CheckedPred(call_bad)),
            result_prop: VclProp::BoolTrue(call_is_nn(VclTerm::var(x_var))),
        };

        let direct_circular_pm = ProofModule {
            module_name: "circular_direct".into(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "bad_self::checked::checked_0".into(),
                target_def: bad_id,
                expected_target_digest: None,
                params: vec![(x_var, "x".into(), VclType::Int)],
                statement: VclProp::BoolTrue(call_is_nn(VclTerm::var(x_var))),
                proof: circular_step.clone(),
            }],
        };
        assert!(matches!(
            admit_env_with_proof_module(&bad_env, &[], &direct_circular_pm, 1_000, "vpf"),
            Err(KernelError::ProofRejected { .. })
        ));

        let lemma_circular_pm = ProofModule {
            module_name: "circular_via_lemma".into(),
            helper_defs: vec![],
            lemmas: vec![LemmaDecl {
                name: "sneaky".into(),
                params: vec![(x_var, "x".into(), VclType::Int)],
                statement: VclProp::BoolTrue(call_is_nn(VclTerm::var(x_var))),
                proof: circular_step,
            }],
            theorems: vec![TheoremDecl {
                theorem_id: "bad_self::checked::checked_0".into(),
                target_def: bad_id,
                expected_target_digest: None,
                params: vec![(x_var, "x".into(), VclType::Int)],
                statement: VclProp::BoolTrue(call_is_nn(VclTerm::var(x_var))),
                proof: ProofStep::UseLemma {
                    name: "sneaky".into(),
                    args: vec![VclTerm::var(x_var)],
                },
            }],
        };
        assert!(matches!(
            admit_env_with_proof_module(&bad_env, &[], &lemma_circular_pm, 1_000, "vpf"),
            Err(KernelError::ProofRejected { .. })
        ));

        // 5. Forging `CheckedPred(CheckedFromProved(-5))` directly in a proof step MUST be rejected!
        let forged_from_proved_pm = ProofModule {
            module_name: "forged_from_proved_step".into(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![TheoremDecl {
                theorem_id: "is_nonneg::forged_fp".into(),
                target_def: pred_nn,
                expected_target_digest: None,
                params: vec![],
                statement: VclProp::BoolTrue(call_is_nn(VclTerm::CheckedValue {
                    expr: Box::new(VclTerm::CheckedFromProved {
                        site_id: 0,
                        inner_ty: VclType::Int,
                        pred: pred_nn,
                        expr: Box::new(VclTerm::int_lit(-5)),
                        origin: None,
                    }),
                    origin: None,
                })),
                proof: ProofStep::CheckedPred(VclTerm::CheckedFromProved {
                    site_id: 0,
                    inner_ty: VclType::Int,
                    pred: pred_nn,
                    expr: Box::new(VclTerm::int_lit(-5)),
                    origin: None,
                }),
            }],
        };
        assert!(matches!(
            check_proof(&full_admitted, &forged_from_proved_pm, 1_000),
            Err(KernelError::ProofRejected { .. })
        ));
    }

    #[test]
    fn k2_2_closed_constant_auto_discharge_and_multi_site_pair_sorted() {
        // Predicate `is_pair_sorted(xs: List<Int>) -> Bool`:
        // `match list_get(xs, 0) { Some(x0) => match list_get(xs, 1) { Some(x1) => x0 <= x1, None => true }, None => true }`
        let pred_sorted = DefId(0);
        let list_int = VclType::List(Box::new(VclType::Int));
        let sorted_ty = VclType::Checked {
            inner: Box::new(list_int.clone()),
            pred: pred_sorted,
        };
        let xs_var = VarId(0);
        let x0_var = VarId(1);
        let x1_var = VarId(2);

        let is_pair_sorted = VclDef {
            id: pred_sorted,
            name: "is_pair_sorted".into(),
            version: None,
            params: vec![(xs_var, "xs".into(), list_int.clone())],
            ret_ty: VclType::Bool,
            requires: None,
            body: VclTerm::Match {
                scrutinee: Box::new(VclTerm::Container {
                    op: VclContainerOp::ListGet {
                        list: Box::new(VclTerm::var(xs_var)),
                        index: Box::new(VclTerm::int_lit(0)),
                    },
                    origin: None,
                }),
                arms: vec![
                    VclMatchArm {
                        pattern: VclPattern::OptionSome(Box::new(VclPattern::Bind(x0_var))),
                        guard: None,
                        body: VclTerm::Match {
                            scrutinee: Box::new(VclTerm::Container {
                                op: VclContainerOp::ListGet {
                                    list: Box::new(VclTerm::var(xs_var)),
                                    index: Box::new(VclTerm::int_lit(1)),
                                },
                                origin: None,
                            }),
                            arms: vec![
                                VclMatchArm {
                                    pattern: VclPattern::OptionSome(Box::new(VclPattern::Bind(
                                        x1_var,
                                    ))),
                                    guard: None,
                                    body: bin(
                                        VclBinOp::Le,
                                        VclTerm::var(x0_var),
                                        VclTerm::var(x1_var),
                                    ),
                                },
                                VclMatchArm {
                                    pattern: VclPattern::OptionNone,
                                    guard: None,
                                    body: VclTerm::bool_lit(true),
                                },
                            ],
                            origin: None,
                        },
                    },
                    VclMatchArm {
                        pattern: VclPattern::OptionNone,
                        guard: None,
                        body: VclTerm::bool_lit(true),
                    },
                ],
                origin: None,
            },
            origin: None,
        };

        // 1. Closed constant `[1, 2]` auto-discharges via bounded closed evaluation (`eval_closed`),
        //    whereas `[3, 1]` is rejected with `UnresolvedCheckedConstruct`!
        let closed_ok_env = VclEnv {
            defs: vec![
                is_pair_sorted.clone(),
                VclDef {
                    id: DefId(1),
                    name: "const_sorted_ok".into(),
                    version: None,
                    params: vec![],
                    ret_ty: sorted_ty.clone(),
                    requires: None,
                    body: VclTerm::CheckedFromProved {
                        site_id: 0,
                        inner_ty: list_int.clone(),
                        pred: pred_sorted,
                        expr: Box::new(VclTerm::ListLit {
                            elem_ty: VclType::Int,
                            items: vec![VclTerm::int_lit(1), VclTerm::int_lit(2)],
                            origin: None,
                        }),
                        origin: None,
                    },
                    origin: None,
                },
            ],
            ..Default::default()
        };
        assert!(admit_env(&closed_ok_env).is_ok());

        let closed_bad_env = VclEnv {
            defs: vec![
                is_pair_sorted.clone(),
                VclDef {
                    id: DefId(1),
                    name: "const_sorted_bad".into(),
                    version: None,
                    params: vec![],
                    ret_ty: sorted_ty.clone(),
                    requires: None,
                    body: VclTerm::CheckedFromProved {
                        site_id: 4,
                        inner_ty: list_int.clone(),
                        pred: pred_sorted,
                        expr: Box::new(VclTerm::ListLit {
                            elem_ty: VclType::Int,
                            items: vec![VclTerm::int_lit(3), VclTerm::int_lit(1)],
                            origin: None,
                        }),
                        origin: None,
                    },
                    origin: None,
                },
            ],
            ..Default::default()
        };
        assert!(matches!(
            admit_env(&closed_bad_env),
            Err(KernelError::UnresolvedCheckedConstruct { site_id: 4, .. })
        ));

        // 2. Multi-site `pair_sorted(a, b)`: BOTH site #0 (`[a, b]`) and site #1 (`[b, a]`)
        //    are un-auto-discharged; omitting site #1 MUST fail with `UnresolvedCheckedConstruct { site_id: 1 }`!
        let a_var = VarId(10);
        let b_var = VarId(11);
        let pair_ab = VclTerm::ListLit {
            elem_ty: VclType::Int,
            items: vec![VclTerm::var(a_var), VclTerm::var(b_var)],
            origin: None,
        };
        let pair_ba = VclTerm::ListLit {
            elem_ty: VclType::Int,
            items: vec![VclTerm::var(b_var), VclTerm::var(a_var)],
            origin: None,
        };
        let pair_def_id = DefId(1);
        let pair_sorted_def = VclDef {
            id: pair_def_id,
            name: "pair_sorted".into(),
            version: None,
            params: vec![
                (a_var, "a".into(), VclType::Int),
                (b_var, "b".into(), VclType::Int),
            ],
            ret_ty: sorted_ty,
            requires: None,
            body: VclTerm::If {
                cond: Box::new(bin(VclBinOp::Le, VclTerm::var(a_var), VclTerm::var(b_var))),
                then_branch: Box::new(VclTerm::CheckedFromProved {
                    site_id: 0,
                    inner_ty: list_int.clone(),
                    pred: pred_sorted,
                    expr: Box::new(pair_ab.clone()),
                    origin: None,
                }),
                else_branch: Box::new(VclTerm::CheckedFromProved {
                    site_id: 1,
                    inner_ty: list_int,
                    pred: pred_sorted,
                    expr: Box::new(pair_ba.clone()),
                    origin: None,
                }),
                origin: None,
            },
            origin: None,
        };

        let pair_env = VclEnv {
            defs: vec![is_pair_sorted, pair_sorted_def],
            ..Default::default()
        };
        let sites = unproved_checked_sites_in_env(&pair_env).unwrap();
        assert_eq!(sites.len(), 2);
        assert_eq!(sites[0].2, 0);
        assert_eq!(sites[1].2, 1);

        let empty_pm = ProofModule {
            module_name: "missing_sites".into(),
            helper_defs: vec![],
            lemmas: vec![],
            theorems: vec![],
        };
        assert!(matches!(
            admit_env_with_proof_module(&pair_env, &[], &empty_pm, 1_000, "vpf"),
            Err(KernelError::UnresolvedCheckedConstruct { site_id: 0, .. })
        ));
    }
}
