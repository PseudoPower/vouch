#![forbid(unsafe_code)]

use std::collections::BTreeMap;
use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use num_bigint::BigInt;

use vouch_codegen_c::{
    C11_ABI_VERSION, C11CaseKind, C11ExportError, C11ExportOptions, C11OracleCase,
    emit_c11_oracle_header, export_c11_header, validate_prefix,
};
use vouch_explore::SirValue;
use vouch_front::ast::{
    BinOp, EnumId, FnFlavor, ParamMode, StructId, UnaryOp, ValType, Visibility,
};
use vouch_front::sema::{FnId, FnRole, LocalId, TypedExpr, TypedExprKind, TypedParam};
use vouch_front::span::{FileId, Span};
use vouch_sir::{SirEnumDecl, SirFunction, SirModule, SirStructDecl, compile_single};

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vouch_codegen_c_test_{tag}_{}_{}",
            std::process::id(),
            id
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).unwrap();
        Self(dir)
    }

    fn path(&self, name: &str) -> PathBuf {
        self.0.join(name)
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn compile_and_run_c11_pedantic(dir: &Scratch, c_source: &str) -> String {
    let c_path = dir.path("driver.c");
    let bin_path = dir.path("driver_bin");
    fs::write(&c_path, c_source).unwrap();

    let cc_out = Command::new("cc")
        .arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-Wpedantic")
        .arg("-I")
        .arg(&dir.0)
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("failed to execute `cc`");
    assert!(
        cc_out.status.success(),
        "C11 pedantic compilation failed:\nstdout={}\nstderr={}\nsource=\n{}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr),
        c_source
    );

    let run_out = Command::new(&bin_path)
        .output()
        .expect("failed to execute compiled C11 binary");
    assert!(
        run_out.status.success(),
        "C11 test binary exited with {:?}:\nstdout={}\nstderr={}",
        run_out.status.code(),
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    String::from_utf8(run_out.stdout).unwrap()
}

#[test]
fn all_valtypes_and_recursive_enum_compile_and_execute_c11_pedantic() {
    let src = r#"
pub total fn is_pos(x: Int) -> bool {
    x > 0
}

pub type PosInt = Checked<Int, is_pos>

pub struct EmptyRec {}

pub struct PairRec {
    flag: bool,
    tag_u64: u64,
    signed_val: Int,
}

pub enum Color {
    Red,
    Green,
    Blue,
}

pub enum MixedPayload {
    Nothing,
    Pair((Int, bool)),
    Many(List<PairRec>),
}

pub enum Tree {
    Leaf(Int),
    Branch(List<Tree>),
}

pub struct AllKitchenSink {
    b: bool,
    u: u64,
    i: Int,
    unit_val: (),
    tup: (bool, Int, u64),
    opt: Option<Int>,
    list_vals: List<Int>,
    map_vals: Map<Int, Color>,
    pos: PosInt,
    empty_rec: EmptyRec,
    rec: PairRec,
    color: Color,
    mixed: MixedPayload,
    tree: Tree,
}

pub total fn echo_kitchen(x: AllKitchenSink) -> AllKitchenSink {
    x
}
"#;

    let (_sm, res) = compile_single("kitchen.vch", src);
    let module = res.expect("kitchen.vch must compile");
    let prefix = validate_prefix("vouch").unwrap();

    let fn_decl = module.find_function("echo_kitchen").unwrap();
    let kitchen_ty = &fn_decl.params[0].ty;

    let tree_enum = module.find_enum("Tree").unwrap();
    let color_enum = module.find_enum("Color").unwrap();
    let mixed_enum = module.find_enum("MixedPayload").unwrap();
    let empty_struct = module.find_struct("EmptyRec").unwrap();
    let pair_struct = module.find_struct("PairRec").unwrap();
    let kitchen_struct = module.find_struct("AllKitchenSink").unwrap();
    let pos_fn = module.find_function("is_pos").unwrap();

    let make_color = |idx: usize, name: &str| SirValue::Enum {
        id: color_enum.id,
        enum_name: "Color".to_string(),
        variant_idx: idx,
        variant_name: name.to_string(),
        payload: None,
    };

    let make_leaf = |n: i64| SirValue::Enum {
        id: tree_enum.id,
        enum_name: "Tree".to_string(),
        variant_idx: 0,
        variant_name: "Leaf".to_string(),
        payload: Some(Box::new(SirValue::Int(BigInt::from(n)))),
    };

    let make_branch = |items: Vec<SirValue>| SirValue::Enum {
        id: tree_enum.id,
        enum_name: "Tree".to_string(),
        variant_idx: 1,
        variant_name: "Branch".to_string(),
        payload: Some(Box::new(SirValue::List(items))),
    };

    let make_kitchen = |int_val: i64, opt_val: Option<i64>, empty_containers: bool| {
        let mut map = BTreeMap::new();
        if !empty_containers {
            map.insert(SirValue::Int(BigInt::from(-10)), make_color(2, "Blue"));
            map.insert(SirValue::Int(BigInt::from(0)), make_color(0, "Red"));
            map.insert(SirValue::Int(BigInt::from(99)), make_color(1, "Green"));
        }

        let list_vals = if empty_containers {
            vec![]
        } else {
            vec![
                SirValue::Int(BigInt::from(i64::MIN)),
                SirValue::Int(BigInt::from(-7)),
                SirValue::Int(BigInt::from(0)),
                SirValue::Int(BigInt::from(i64::MAX)),
            ]
        };

        let mixed = if empty_containers {
            SirValue::Enum {
                id: mixed_enum.id,
                enum_name: "MixedPayload".to_string(),
                variant_idx: 0,
                variant_name: "Nothing".to_string(),
                payload: None,
            }
        } else {
            SirValue::Enum {
                id: mixed_enum.id,
                enum_name: "MixedPayload".to_string(),
                variant_idx: 2,
                variant_name: "Many".to_string(),
                payload: Some(Box::new(SirValue::List(vec![SirValue::Struct {
                    id: pair_struct.id,
                    name: "PairRec".to_string(),
                    fields: vec![
                        ("flag".to_string(), SirValue::Bool(true)),
                        ("tag_u64".to_string(), SirValue::U64(u64::MAX)),
                        (
                            "signed_val".to_string(),
                            SirValue::Int(BigInt::from(i64::MIN)),
                        ),
                    ],
                }]))),
            }
        };

        let tree = if empty_containers {
            make_branch(vec![])
        } else {
            make_branch(vec![
                make_leaf(10),
                make_branch(vec![make_leaf(-20), make_leaf(30)]),
            ])
        };

        SirValue::Struct {
            id: kitchen_struct.id,
            name: "AllKitchenSink".to_string(),
            fields: vec![
                ("b".to_string(), SirValue::Bool(!empty_containers)),
                (
                    "u".to_string(),
                    SirValue::U64(if empty_containers { 0 } else { u64::MAX }),
                ),
                ("i".to_string(), SirValue::Int(BigInt::from(int_val))),
                ("unit_val".to_string(), SirValue::Tuple(vec![])),
                (
                    "tup".to_string(),
                    SirValue::Tuple(vec![
                        SirValue::Bool(true),
                        SirValue::Int(BigInt::from(-42)),
                        SirValue::U64(777),
                    ]),
                ),
                (
                    "opt".to_string(),
                    SirValue::Option(opt_val.map(|v| Box::new(SirValue::Int(BigInt::from(v))))),
                ),
                ("list_vals".to_string(), SirValue::List(list_vals)),
                ("map_vals".to_string(), SirValue::Map(map)),
                (
                    "pos".to_string(),
                    SirValue::Checked {
                        pred_id: pos_fn.id,
                        pred_name: "is_pos".to_string(),
                        value: Box::new(SirValue::Int(BigInt::from(42))),
                    },
                ),
                (
                    "empty_rec".to_string(),
                    SirValue::Struct {
                        id: empty_struct.id,
                        name: "EmptyRec".to_string(),
                        fields: vec![],
                    },
                ),
                (
                    "rec".to_string(),
                    SirValue::Struct {
                        id: pair_struct.id,
                        name: "PairRec".to_string(),
                        fields: vec![
                            ("flag".to_string(), SirValue::Bool(false)),
                            ("tag_u64".to_string(), SirValue::U64(123)),
                            (
                                "signed_val".to_string(),
                                SirValue::Int(BigInt::from(int_val)),
                            ),
                        ],
                    },
                ),
                ("color".to_string(), make_color(1, "Green")),
                ("mixed".to_string(), mixed),
                ("tree".to_string(), tree),
            ],
        }
    };

    let c0 = make_kitchen(i64::MIN, None, true);
    let c1 = make_kitchen(i64::MAX, Some(-123456), false);

    let cases = vec![
        C11OracleCase {
            name: "empty_min_i64".to_string(),
            kind: C11CaseKind::DecisionExact,
            inputs: vec![c0.clone()],
            expected: Some(c0),
        },
        C11OracleCase {
            name: "full_max_i64".to_string(),
            kind: C11CaseKind::SampledOracle,
            inputs: vec![c1.clone()],
            expected: Some(c1),
        },
        C11OracleCase {
            name: "no_expected_where".to_string(),
            kind: C11CaseKind::DecisionWhere,
            inputs: vec![make_kitchen(0, Some(0), true)],
            expected: None,
        },
    ];

    let header = emit_c11_oracle_header(
        &module,
        &prefix,
        "echo_kitchen",
        &fn_decl.semantic_digest,
        &fn_decl.params,
        kitchen_ty,
        &cases,
    )
    .expect("header emission must succeed");

    assert!(header.contains("(-9223372036854775807LL - 1LL)"));
    assert!(header.contains("9223372036854775807LL"));
    assert!(header.contains("18446744073709551615ULL"));
    assert!(header.contains(C11_ABI_VERSION));

    let dir = Scratch::new("kitchen");
    fs::write(dir.path("kitchen.h"), &header).unwrap();

    let driver = r#"
#include "kitchen.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

int main(void) {
    assert(strcmp(VOUCH_ABI_VERSION, "vouch-c11-abi-v1") == 0);
    assert(VOUCH_ECHO_KITCHEN_CASE_COUNT == 3u);

    // 1. Both concrete cases pass check_output on identical inputs.
    assert(vouch_echo_kitchen_check_output(&vouch_echo_kitchen_cases[0], &vouch_echo_kitchen_cases[0].input.x));
    assert(vouch_echo_kitchen_check_output(&vouch_echo_kitchen_cases[1], &vouch_echo_kitchen_cases[1].input.x));

    // 2. Unequal cases fail check_output.
    assert(!vouch_echo_kitchen_check_output(&vouch_echo_kitchen_cases[0], &vouch_echo_kitchen_cases[1].input.x));

    // 3. Case with !has_expected returns false.
    assert(!vouch_echo_kitchen_cases[2].has_expected);
    assert(!vouch_echo_kitchen_check_output(&vouch_echo_kitchen_cases[2], &vouch_echo_kitchen_cases[2].input.x));

    // 4. Option::None ignores .value bytes and Struct/Enum padding/inactive union bytes do NOT use memcmp!
    vouch_opt_int_t opt_a;
    vouch_opt_int_t opt_b;
    memset(&opt_a, 0xAA, sizeof(opt_a));
    memset(&opt_b, 0x55, sizeof(opt_b));
    opt_a.is_some = false;
    opt_b.is_some = false;
    assert(vouch_eq_opt_int(&opt_a, &opt_b));
    opt_a.is_some = true;
    opt_a.value = 7LL;
    assert(!vouch_eq_opt_int(&opt_a, &opt_b));
    opt_b.is_some = true;
    opt_b.value = 7LL;
    assert(vouch_eq_opt_int(&opt_a, &opt_b));

    vouch_MixedPayload_t mix_a;
    vouch_MixedPayload_t mix_b;
    memset(&mix_a, 0xAA, sizeof(mix_a));
    memset(&mix_b, 0x55, sizeof(mix_b));
    mix_a.tag = VOUCH_MIXEDPAYLOAD_NOTHING;
    mix_b.tag = VOUCH_MIXEDPAYLOAD_NOTHING;
    assert(vouch_eq_MixedPayload(&mix_a, &mix_b));

    vouch_PairRec_t rec_a;
    vouch_PairRec_t rec_b;
    memset(&rec_a, 0xAA, sizeof(rec_a));
    memset(&rec_b, 0x55, sizeof(rec_b));
    rec_a.flag = true;
    rec_a.tag_u64 = 99ULL;
    rec_a.signed_val = (-9223372036854775807LL - 1LL);
    rec_b = rec_a;
    // Re-dirty padding bytes of rec_b while preserving field values.
    unsigned char raw[sizeof(vouch_PairRec_t)];
    memset(raw, 0x33, sizeof(raw));
    memcpy(raw, &rec_a, sizeof(rec_a));
    // Mutate padding right after bool `flag` if any:
    if (offsetof(vouch_PairRec_t, tag_u64) > 1u) {
        raw[1] = (unsigned char)(raw[1] ^ 0xFFu);
    }
    memcpy(&rec_b, raw, sizeof(rec_b));
    assert(vouch_eq_PairRec(&rec_a, &rec_b));

    // 5. Recursive Tree equality checks deep structure and rejects subtle leaf differences.
    vouch_Tree_t leaf_pos = { .tag = VOUCH_TREE_LEAF, .data = { .Leaf = -20LL } };
    vouch_Tree_t leaf_diff = { .tag = VOUCH_TREE_LEAF, .data = { .Leaf = -21LL } };
    vouch_Tree_t leaf_30 = { .tag = VOUCH_TREE_LEAF, .data = { .Leaf = 30LL } };
    vouch_Tree_t sub_ok[2] = { leaf_pos, leaf_30 };
    vouch_Tree_t sub_bad[2] = { leaf_diff, leaf_30 };
    vouch_Tree_t root_ok[2] = {
        { .tag = VOUCH_TREE_LEAF, .data = { .Leaf = 10LL } },
        { .tag = VOUCH_TREE_BRANCH, .data = { .Branch = { .data = sub_ok, .len = 2u } } }
    };
    vouch_Tree_t root_bad[2] = {
        { .tag = VOUCH_TREE_LEAF, .data = { .Leaf = 10LL } },
        { .tag = VOUCH_TREE_BRANCH, .data = { .Branch = { .data = sub_bad, .len = 2u } } }
    };
    vouch_Tree_t t_ok = { .tag = VOUCH_TREE_BRANCH, .data = { .Branch = { .data = root_ok, .len = 2u } } };
    vouch_Tree_t t_bad = { .tag = VOUCH_TREE_BRANCH, .data = { .Branch = { .data = root_bad, .len = 2u } } };
    assert(vouch_eq_Tree(&t_ok, &vouch_echo_kitchen_cases[1].expected.tree));
    assert(!vouch_eq_Tree(&t_bad, &vouch_echo_kitchen_cases[1].expected.tree));

    // 6. Map ascending key order check.
    assert(vouch_echo_kitchen_cases[1].expected.map_vals.len == 3u);
    assert(vouch_echo_kitchen_cases[1].expected.map_vals.entries[0].key == -10LL);
    assert(vouch_echo_kitchen_cases[1].expected.map_vals.entries[1].key == 0LL);
    assert(vouch_echo_kitchen_cases[1].expected.map_vals.entries[2].key == 99LL);

    printf("KITCHEN_C11_OK\n");
    return 0;
}
"#;
    let stdout = compile_and_run_c11_pedantic(&dir, driver);
    assert!(stdout.contains("KITCHEN_C11_OK"));
}

#[test]
fn c_keywords_zero_cases_and_indirected_option_cycle_compile_pedantic() {
    let span = Span::new(FileId(0), 0, 0);
    let sid_kw = StructId(0);
    let eid_kw = EnumId(0);
    let sid_opt_node = StructId(1);
    let sid_map_node = StructId(2);

    let module = SirModule {
        structs: vec![
            SirStructDecl {
                id: sid_kw,
                vis: Visibility::Public,
                name: "KeywordBox".to_string(),
                fields: vec![
                    ("int".to_string(), ValType::Int),
                    ("default".to_string(), ValType::Bool),
                    ("struct".to_string(), ValType::U64),
                ],
                span,
            },
            SirStructDecl {
                id: sid_opt_node,
                vis: Visibility::Public,
                name: "OptNode".to_string(),
                fields: vec![(
                    "children".to_string(),
                    ValType::List(Box::new(ValType::Option(Box::new(ValType::Struct(
                        sid_opt_node,
                        "OptNode".to_string(),
                    ))))),
                )],
                span,
            },
            SirStructDecl {
                id: sid_map_node,
                vis: Visibility::Public,
                name: "MapNode".to_string(),
                fields: vec![
                    ("val".to_string(), ValType::Int),
                    (
                        "edges".to_string(),
                        ValType::Map(
                            Box::new(ValType::U64),
                            Box::new(ValType::Struct(sid_map_node, "MapNode".to_string())),
                        ),
                    ),
                ],
                span,
            },
        ],
        enums: vec![SirEnumDecl {
            id: eid_kw,
            vis: Visibility::Public,
            name: "KwEnum".to_string(),
            variants: vec![
                ("default".to_string(), None),
                (
                    "int".to_string(),
                    Some(ValType::Struct(sid_kw, "KeywordBox".to_string())),
                ),
                (
                    "struct".to_string(),
                    Some(ValType::Struct(sid_opt_node, "OptNode".to_string())),
                ),
                (
                    "case".to_string(),
                    Some(ValType::Struct(sid_map_node, "MapNode".to_string())),
                ),
            ],
            span,
        }],
        contracts: vec![],
        functions: vec![SirFunction {
            id: FnId(0),
            name: "switch".to_string(),
            version: None,
            vis: Visibility::Public,
            flavor: FnFlavor::Total,
            role: FnRole::Standalone,
            params: vec![
                TypedParam {
                    id: LocalId(0),
                    mode: ParamMode::In,
                    name: "default".to_string(),
                    ty: ValType::Enum(eid_kw, "KwEnum".to_string()),
                    span,
                },
                TypedParam {
                    id: LocalId(1),
                    mode: ParamMode::In,
                    name: "return".to_string(),
                    ty: ValType::Bool,
                    span,
                },
            ],
            ret_ty: ValType::Enum(eid_kw, "KwEnum".to_string()),
            requires: vec![],
            body: TypedExpr {
                kind: TypedExprKind::Local {
                    id: LocalId(0),
                    name: "default".to_string(),
                },
                ty: Some(ValType::Enum(eid_kw, "KwEnum".to_string())),
                diverges: false,
                span,
            },
            via: None,
            verify_policy: None,
            semantic_digest: "deadbeef".to_string(),
            span,
        }],
        laws: vec![],
        decisions: vec![],
        use_edges: vec![],
    };

    let prefix = validate_prefix("kw_mod").unwrap();
    let params = &module.functions[0].params;
    let ret_ty = &module.functions[0].ret_ty;

    // 1. Test zero-case emission (`CASE_COUNT 0u`, `*const ..._cases = NULL`).
    let empty_header =
        emit_c11_oracle_header(&module, &prefix, "switch", "deadbeef", params, ret_ty, &[])
            .expect("zero-case header must succeed");
    assert!(empty_header.contains("#define KW_MOD_SWITCH_CASE_COUNT 0u"));
    assert!(
        empty_header
            .contains("static const kw_mod_switch_case_t *const kw_mod_switch_cases = NULL;")
    );

    // 2. Test populated keyword-field and indirected `List<Option<OptNode>>` case.
    let node_leaf = SirValue::Struct {
        id: sid_opt_node,
        name: "OptNode".to_string(),
        fields: vec![("children".to_string(), SirValue::List(vec![]))],
    };
    let node_parent = SirValue::Struct {
        id: sid_opt_node,
        name: "OptNode".to_string(),
        fields: vec![(
            "children".to_string(),
            SirValue::List(vec![
                SirValue::Option(None),
                SirValue::Option(Some(Box::new(node_leaf))),
            ]),
        )],
    };
    let val = SirValue::Enum {
        id: eid_kw,
        enum_name: "KwEnum".to_string(),
        variant_idx: 2,
        variant_name: "struct".to_string(),
        payload: Some(Box::new(node_parent)),
    };
    let mut map_edges = BTreeMap::new();
    map_edges.insert(
        SirValue::U64(42),
        SirValue::Struct {
            id: sid_map_node,
            name: "MapNode".to_string(),
            fields: vec![
                ("val".to_string(), SirValue::Int(BigInt::from(-7))),
                ("edges".to_string(), SirValue::Map(BTreeMap::new())),
            ],
        },
    );
    let map_node_val = SirValue::Enum {
        id: eid_kw,
        enum_name: "KwEnum".to_string(),
        variant_idx: 3,
        variant_name: "case".to_string(),
        payload: Some(Box::new(SirValue::Struct {
            id: sid_map_node,
            name: "MapNode".to_string(),
            fields: vec![
                ("val".to_string(), SirValue::Int(BigInt::from(99))),
                ("edges".to_string(), SirValue::Map(map_edges)),
            ],
        })),
    };
    let kw_case = C11OracleCase {
        name: "kw_case".to_string(),
        kind: C11CaseKind::DecisionExact,
        inputs: vec![val.clone(), SirValue::Bool(true)],
        expected: Some(val),
    };
    let map_case = C11OracleCase {
        name: "map_node_case".to_string(),
        kind: C11CaseKind::SampledOracle,
        inputs: vec![map_node_val.clone(), SirValue::Bool(false)],
        expected: Some(map_node_val),
    };

    let full_header = emit_c11_oracle_header(
        &module,
        &validate_prefix("kw_full").unwrap(),
        "switch",
        "deadbeef",
        params,
        ret_ty,
        &[kw_case, map_case],
    )
    .expect("keyword + indirected List<Option<OptNode>> + Map<u64, MapNode> header must succeed");

    let dir = Scratch::new("keywords");
    fs::write(dir.path("empty_kw.h"), &empty_header).unwrap();
    fs::write(dir.path("full_kw.h"), &full_header).unwrap();

    let driver = r#"
#include "empty_kw.h"
#include "full_kw.h"
#include <assert.h>
#include <stdio.h>

int main(void) {
    assert(KW_MOD_SWITCH_CASE_COUNT == 0u);
    assert(kw_mod_switch_cases == NULL);
    assert(KW_FULL_SWITCH_CASE_COUNT == 2u);

    const kw_full_switch_case_t *tc = &kw_full_switch_cases[0];
    assert(tc->input.return_ == true);
    assert(tc->input.default_.tag == KW_FULL_KWENUM_STRUCT);
    assert(tc->input.default_.data.struct_.children.len == 2u);
    assert(!tc->input.default_.data.struct_.children.data[0].is_some);
    assert(tc->input.default_.data.struct_.children.data[1].is_some);
    assert(kw_full_switch_check_output(tc, &tc->input.default_));

    const kw_full_switch_case_t *tc2 = &kw_full_switch_cases[1];
    assert(tc2->input.default_.tag == KW_FULL_KWENUM_CASE);
    assert(tc2->input.default_.data.case_.val == 99LL);
    assert(tc2->input.default_.data.case_.edges.len == 1u);
    assert(tc2->input.default_.data.case_.edges.entries[0].key == 42ULL);
    assert(tc2->input.default_.data.case_.edges.entries[0].value.val == -7LL);
    assert(kw_full_switch_check_output(tc2, &tc2->input.default_));

    kw_full_KeywordBox_t box = { .int_ = -1LL, .default_ = false, .struct_ = 9ULL };
    assert(kw_full_eq_KeywordBox(&box, &box));

    printf("KW_C11_OK\n");
    return 0;
}
"#;
    let stdout = compile_and_run_c11_pedantic(&dir, driver);
    assert!(stdout.contains("KW_C11_OK"));
}

#[test]
fn fail_closed_int_out_of_range_cyclic_layout_and_invalid_prefix() {
    // 1. Invalid prefixes rejected cleanly.
    for bad in ["", "1abc", "bad-dash", "struct", "__res", "_Bad"] {
        assert!(
            matches!(
                validate_prefix(bad),
                Err(C11ExportError::InvalidPrefix { .. })
            ),
            "expected InvalidPrefix for {bad:?}"
        );
    }

    // 2. IntOutOfI64Range on i64::MAX + 1 and i64::MIN - 1.
    let (_sm, res) = compile_single("int_id.vch", "pub total fn id_int(x: Int) -> Int { x }\n");
    let mod_int = res.unwrap();
    let f = mod_int.find_function("id_int").unwrap();
    let prefix = validate_prefix("vouch").unwrap();

    let too_big = BigInt::from(i64::MAX) + 1;
    let err_big = emit_c11_oracle_header(
        &mod_int,
        &prefix,
        "id_int",
        &f.semantic_digest,
        &f.params,
        &f.ret_ty,
        &[C11OracleCase {
            name: "overflow".to_string(),
            kind: C11CaseKind::DecisionExact,
            inputs: vec![SirValue::Int(too_big)],
            expected: Some(SirValue::Int(BigInt::from(0))),
        }],
    )
    .unwrap_err();
    assert!(matches!(err_big, C11ExportError::IntOutOfI64Range { .. }));

    let too_small = BigInt::from(i64::MIN) - 1;
    let err_small = emit_c11_oracle_header(
        &mod_int,
        &prefix,
        "id_int",
        &f.semantic_digest,
        &f.params,
        &f.ret_ty,
        &[C11OracleCase {
            name: "underflow".to_string(),
            kind: C11CaseKind::DecisionExact,
            inputs: vec![SirValue::Int(BigInt::from(0))],
            expected: Some(SirValue::Int(too_small)),
        }],
    )
    .unwrap_err();
    assert!(matches!(err_small, C11ExportError::IntOutOfI64Range { .. }));

    // 3. Unboxed by-value cycle fails closed with CyclicValueLayout.
    let span = Span::new(FileId(0), 0, 0);
    let cyclic_mod = SirModule {
        structs: vec![
            SirStructDecl {
                id: StructId(0),
                vis: Visibility::Public,
                name: "CycleA".to_string(),
                fields: vec![(
                    "b".to_string(),
                    ValType::Struct(StructId(1), "CycleB".to_string()),
                )],
                span,
            },
            SirStructDecl {
                id: StructId(1),
                vis: Visibility::Public,
                name: "CycleB".to_string(),
                fields: vec![(
                    "a".to_string(),
                    ValType::Struct(StructId(0), "CycleA".to_string()),
                )],
                span,
            },
        ],
        enums: vec![],
        contracts: vec![],
        functions: vec![SirFunction {
            id: FnId(0),
            name: "bad_fn".to_string(),
            version: None,
            vis: Visibility::Public,
            flavor: FnFlavor::Total,
            role: FnRole::Standalone,
            params: vec![TypedParam {
                id: LocalId(0),
                mode: ParamMode::In,
                name: "x".to_string(),
                ty: ValType::Struct(StructId(0), "CycleA".to_string()),
                span,
            }],
            ret_ty: ValType::Bool,
            requires: vec![],
            body: TypedExpr {
                kind: TypedExprKind::Unary {
                    op: UnaryOp::Not,
                    expr: Box::new(TypedExpr {
                        kind: TypedExprKind::Binary {
                            op: BinOp::Eq,
                            lhs: Box::new(TypedExpr {
                                kind: TypedExprKind::IntLit(BigInt::from(1)),
                                ty: Some(ValType::Int),
                                diverges: false,
                                span,
                            }),
                            rhs: Box::new(TypedExpr {
                                kind: TypedExprKind::IntLit(BigInt::from(2)),
                                ty: Some(ValType::Int),
                                diverges: false,
                                span,
                            }),
                        },
                        ty: Some(ValType::Bool),
                        diverges: false,
                        span,
                    }),
                },
                ty: Some(ValType::Bool),
                diverges: false,
                span,
            },
            via: None,
            verify_policy: None,
            semantic_digest: "cyclic".to_string(),
            span,
        }],
        laws: vec![],
        decisions: vec![],
        use_edges: vec![],
    };

    let cyclic_err = export_c11_header(
        &cyclic_mod,
        &C11ExportOptions {
            target: "bad_fn",
            oracle: None,
            prefix: "vouch",
            input_domain: None,
            sampling_profile: None,
            corpus: &[],
            no_sample: true,
            max_inputs: 4,
            fuel: 1000,
        },
    )
    .unwrap_err();
    assert!(matches!(
        cyclic_err,
        C11ExportError::CyclicValueLayout { .. }
    ));
}

fn compile_and_run_c11_cartos_strict(dir: &Scratch, c_source: &str) -> String {
    let c_path = dir.path("strict_driver.c");
    let bin_path = dir.path("strict_driver_bin");
    fs::write(&c_path, c_source).unwrap();

    let cc_out = Command::new("cc")
        .arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror")
        .arg("-Wpedantic")
        .arg("-Wshadow")
        .arg("-Wconversion")
        .arg("-Wframe-larger-than=512")
        .arg("-I")
        .arg(&dir.0)
        .arg(&c_path)
        .arg("-o")
        .arg(&bin_path)
        .output()
        .expect("failed to execute `cc`");
    assert!(
        cc_out.status.success(),
        "C11 CartOS strict compilation failed:\nstdout={}\nstderr={}\nsource=\n{}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr),
        c_source
    );

    let run_out = Command::new(&bin_path)
        .output()
        .expect("failed to execute compiled C11 binary");
    assert!(
        run_out.status.success(),
        "C11 strict test binary exited with {:?}:\nstdout={}\nstderr={}",
        run_out.status.code(),
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    String::from_utf8(run_out.stdout).unwrap()
}

#[test]
fn cartos_strict_c11_flags_shadow_conversion_and_frame_size() {
    let src = r#"
pub total fn is_pos_u64(x: u64) -> bool {
    x > 0u64
}

pub type PosU64 = Checked<u64, is_pos_u64>

pub struct Item {
    id: PosU64,
    ok: bool,
    tag: Int,
}

pub enum Msg {
    Empty,
    Batch((Option<Int>, List<List<Item>>, Map<u64, Item>)),
}

pub total fn process_msg(
    a: Item,
    b: Msg,
    i: u64,
    tc: Option<Int>,
    actual: (),
) -> Msg {
    let _ = a;
    let _ = i;
    let _ = tc;
    let _ = actual;
    b
}
"#;

    let (_sm, res) = compile_single("strict_cartos.vch", src);
    let module = res.expect("strict_cartos.vch must compile");
    let prefix = validate_prefix("cart").unwrap();
    let fn_decl = module.find_function("process_msg").unwrap();

    let item_struct = module.find_struct("Item").unwrap();
    let msg_enum = module.find_enum("Msg").unwrap();
    let pos_fn = module.find_function("is_pos_u64").unwrap();

    let mk_item = |id_u64: u64, ok: bool, tag: i64| SirValue::Struct {
        id: item_struct.id,
        name: "Item".to_string(),
        fields: vec![
            (
                "id".to_string(),
                SirValue::Checked {
                    pred_id: pos_fn.id,
                    pred_name: "is_pos_u64".to_string(),
                    value: Box::new(SirValue::U64(id_u64)),
                },
            ),
            ("ok".to_string(), SirValue::Bool(ok)),
            ("tag".to_string(), SirValue::Int(BigInt::from(tag))),
        ],
    };

    let item0 = mk_item(1, true, -5);
    let item1 = mk_item(7, false, 99);
    let mut item_map = BTreeMap::new();
    item_map.insert(SirValue::U64(10), item0.clone());
    item_map.insert(SirValue::U64(20), item1.clone());

    let msg_batch = SirValue::Enum {
        id: msg_enum.id,
        enum_name: "Msg".to_string(),
        variant_idx: 1,
        variant_name: "Batch".to_string(),
        payload: Some(Box::new(SirValue::Tuple(vec![
            SirValue::Option(Some(Box::new(SirValue::Int(BigInt::from(-123))))),
            SirValue::List(vec![
                SirValue::List(vec![item0.clone()]),
                SirValue::List(vec![]),
            ]),
            SirValue::Map(item_map),
        ]))),
    };
    let msg_empty = SirValue::Enum {
        id: msg_enum.id,
        enum_name: "Msg".to_string(),
        variant_idx: 0,
        variant_name: "Empty".to_string(),
        payload: None,
    };

    let cases = vec![
        C11OracleCase {
            name: "batch_case".to_string(),
            kind: C11CaseKind::DecisionExact,
            inputs: vec![
                item0,
                msg_batch.clone(),
                SirValue::U64(42),
                SirValue::Option(Some(Box::new(SirValue::Int(BigInt::from(1))))),
                SirValue::Tuple(vec![]),
            ],
            expected: Some(msg_batch),
        },
        C11OracleCase {
            name: "empty_case".to_string(),
            kind: C11CaseKind::SampledOracle,
            inputs: vec![
                item1,
                msg_empty.clone(),
                SirValue::U64(0),
                SirValue::Option(None),
                SirValue::Tuple(vec![]),
            ],
            expected: Some(msg_empty),
        },
    ];

    let header = emit_c11_oracle_header(
        &module,
        &prefix,
        "process_msg",
        &fn_decl.semantic_digest,
        &fn_decl.params,
        &fn_decl.ret_ty,
        &cases,
    )
    .expect("strict header emission must succeed");

    let dir = Scratch::new("cartos_strict");
    fs::write(dir.path("strict.h"), &header).unwrap();

    // Declare file-scope globals named `a`, `b`, `i`, `tc`, `actual` before including the header
    // to prove `-Wshadow` never fires on any generated inline helper or loop index.
    let driver = r#"
static int a = 1;
static int b = 2;
static int i = 3;
static int tc = 4;
static int actual = 5;

#include "strict.h"
#include <assert.h>
#include <stdio.h>

int main(void) {
    assert(a + b + i + tc + actual == 15);
    assert(CART_PROCESS_MSG_CASE_COUNT == 2u);
    assert(cart_process_msg_check_output(&cart_process_msg_cases[0], &cart_process_msg_cases[0].input.b));
    assert(cart_process_msg_check_output(&cart_process_msg_cases[1], &cart_process_msg_cases[1].input.b));
    assert(!cart_process_msg_check_output(&cart_process_msg_cases[0], &cart_process_msg_cases[1].input.b));
    assert(cart_eq_unit(&cart_process_msg_cases[0].input.actual, &cart_process_msg_cases[1].input.actual));
    printf("CARTOS_STRICT_C11_OK\n");
    return 0;
}
"#;

    let stdout = compile_and_run_c11_cartos_strict(&dir, driver);
    assert!(stdout.contains("CARTOS_STRICT_C11_OK"));
}
