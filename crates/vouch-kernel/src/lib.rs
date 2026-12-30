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

    #[test]
    fn map_remove_semantics_pretty_serde_and_admit() {
        use std::collections::BTreeMap;

        assert_eq!(VCL_VERSION, "vcl-k1-v0");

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
        assert_eq!(cert.vcl_version, "vcl-k1-v0");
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
}
