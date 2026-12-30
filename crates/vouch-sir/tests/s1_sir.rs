use std::path::PathBuf;

use vouch_sir::{SirParamMode, SirViaStateDisposition, compile, compile_single};

fn repo_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn read_repo_file(rel: &str) -> String {
    std::fs::read_to_string(repo_root().join(rel)).unwrap_or_else(|e| panic!("read {rel}: {e}"))
}

#[test]
fn sir_contract_digest_independent_of_via_candidates_and_fn_digest_alpha_normalized() {
    let v1 = read_repo_file("examples/settlement/v1.vch");
    let (_, base_res) = compile_single("v1.vch", v1.clone());
    let base_mod = base_res.expect("v1.vch compiles");

    let fast_a = r#"
pub enum Status { Committed, Rejected }

pub total fn settle_batch(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(ledger),
        Status::Rejected if ledger == old(ledger) => Reject,
    }
{
    let mut saved = Ledger {};
    for t in txs {
        if t.amount <= 0 || t.from == t.to {
            for (id, orig) in saved {
                ledger.set(id, orig);
            }
            return Status::Rejected;
        }
        match (ledger.get(t.from), ledger.get(t.to)) {
            (Some(from_bal), Some(to_bal)) => {
                if !saved.contains(t.from) {
                    saved.set(t.from, from_bal);
                }
                if !saved.contains(t.to) {
                    saved.set(t.to, to_bal);
                }
                ledger.set(t.from, from_bal - t.amount);
                ledger.set(t.to, to_bal + t.amount);
            }
            _ => {
                for (id, orig) in saved {
                    ledger.set(id, orig);
                }
                return Status::Rejected;
            }
        }
    }
    for (id, _) in saved {
        match ledger.get(id) {
            Some(final_bal) if final_bal < 0 => {
                for (rid, orig) in saved {
                    ledger.set(rid, orig);
                }
                return Status::Rejected;
            }
            _ => {}
        }
    }
    Status::Committed
}
"#;

    // Alpha-renamed version of fast_a (different param, local, and via binder names)
    let fast_a_renamed = r#"
pub enum Status { Committed, Rejected }

pub total fn settle_batch(inout acct_map: Ledger, batch: List<Transfer>) -> Status
    implements settle(old(acct_map), batch) via |st| {
        Status::Committed => Commit(acct_map),
        Status::Rejected if acct_map == old(acct_map) => Reject,
    }
{
    let mut backup = Ledger {};
    for tx in batch {
        if tx.amount <= 0 || tx.from == tx.to {
            for (k, v) in backup {
                acct_map.set(k, v);
            }
            return Status::Rejected;
        }
        match (acct_map.get(tx.from), acct_map.get(tx.to)) {
            (Some(fb), Some(tb)) => {
                if !backup.contains(tx.from) {
                    backup.set(tx.from, fb);
                }
                if !backup.contains(tx.to) {
                    backup.set(tx.to, tb);
                }
                acct_map.set(tx.from, fb - tx.amount);
                acct_map.set(tx.to, tb + tx.amount);
            }
            _ => {
                for (k, v) in backup {
                    acct_map.set(k, v);
                }
                return Status::Rejected;
            }
        }
    }
    for (k, _) in backup {
        match acct_map.get(k) {
            Some(bal) if bal < 0 => {
                for (rk, rv) in backup {
                    acct_map.set(rk, rv);
                }
                return Status::Rejected;
            }
            _ => {}
        }
    }
    Status::Committed
}
"#;

    // Different via guard (unguarded Rejected)
    let fast_unguarded = fast_a.replace(" if ledger == old(ledger)", "");

    let (sm_a, res_a) = compile(&[
        ("v1.vch".to_string(), v1.clone()),
        ("fast_a.vch".to_string(), fast_a.to_string()),
    ]);
    let mod_a = res_a.unwrap_or_else(|ds| {
        panic!(
            "fast_a compile failed:\n{}",
            ds.iter()
                .map(|d| sm_a.format_diagnostic(d))
                .collect::<Vec<_>>()
                .join("\n")
        )
    });

    let (_, res_ren) = compile(&[
        ("v1.vch".to_string(), v1.clone()),
        ("fast_ren.vch".to_string(), fast_a_renamed.to_string()),
    ]);
    let mod_ren = res_ren.expect("fast_a_renamed compiles");

    let (_, res_ung) = compile(&[
        ("v1.vch".to_string(), v1),
        ("fast_ung.vch".to_string(), fast_unguarded),
    ]);
    let mod_ung = res_ung.expect("fast_unguarded compiles");

    // 1. Contract digest must remain completely unchanged by adding via candidates
    assert_eq!(
        base_mod.contracts[0].semantic_digest, mod_a.contracts[0].semantic_digest,
        "SirContract.semantic_digest must be independent of candidates"
    );
    assert_eq!(
        base_mod.contracts[0].semantic_digest,
        mod_ung.contracts[0].semantic_digest
    );

    // 2. Alpha-renaming candidate + via binder preserves SirFunction.semantic_digest
    let fn_a = mod_a.find_function("settle_batch").unwrap();
    let fn_ren = mod_ren.find_function("settle_batch").unwrap();
    let fn_ung = mod_ung.find_function("settle_batch").unwrap();

    assert_eq!(fn_a.params[0].mode, SirParamMode::InOut);
    assert_eq!(fn_a.params[1].mode, SirParamMode::In);
    let via_a = fn_a.via.as_ref().expect("SirFunction.via populated");
    assert_eq!(
        via_a.arms[0].inout_dispositions[0].1,
        SirViaStateDisposition::Carried
    );
    assert_eq!(
        via_a.arms[1].inout_dispositions[0].1,
        SirViaStateDisposition::Omitted
    );
    assert_eq!(via_a.arms[1].auto_preserve_inouts, vec![fn_a.params[0].id]);

    assert_eq!(
        fn_a.semantic_digest, fn_ren.semantic_digest,
        "alpha-renaming params/locals/via binder must preserve SirFunction.semantic_digest"
    );

    // 3. Changing via guard changes SirFunction.semantic_digest
    assert_ne!(
        fn_a.semantic_digest, fn_ung.semantic_digest,
        "changing via guard must change SirFunction.semantic_digest"
    );
}

#[test]
fn sir_param_mode_and_container_ops_affect_fn_digest() {
    let f_in = "fn f(x: Int) -> Int { x }";
    let f_inout = "fn f(inout x: Int) -> Int { x }";
    let (_, m1) = compile_single("in.vch", f_in);
    let (_, m2) = compile_single("inout.vch", f_inout);
    assert_ne!(
        m1.unwrap().functions[0].semantic_digest,
        m2.unwrap().functions[0].semantic_digest,
        "ParamMode must affect SirFunction.semantic_digest"
    );

    // Verify MapRemove and ListPush work inside laws and normalize cleanly in SIR
    let law_src = r#"
pub type Ledger = Map<u64, Int>
contract clean(m: Ledger, k: u64, xs: List<Int>) -> (Ledger, List<Int>)
law clean_props(m: Ledger, k: u64, xs: List<Int>) for clean {
    let res = clean(m, k, xs);
    res.0 == m.remove(k) && res.1 == xs.push(0)
}
"#;
    let (sm, res) = compile_single("law.vch", law_src);
    let m = res.unwrap_or_else(|ds| {
        panic!(
            "law failed:\n{}",
            ds.iter()
                .map(|d| sm.format_diagnostic(d))
                .collect::<Vec<_>>()
                .join("\n")
        )
    });
    assert_eq!(m.contracts[0].pointwise_laws.len(), 1);
}

#[test]
fn existing_s0_examples_compile_and_spec_digest_matches_explicit() {
    for rel in [
        "examples/settlement/v1.vch",
        "examples/abs/loose.vch",
        "examples/abs/strict.vch",
        "examples/abs/contradiction_bool.vch",
        "examples/sum/spec_sum.vch",
        "examples/sum/explicit_sum.vch",
    ] {
        let src = read_repo_file(rel);
        let (sm, res) = compile_single(rel, src);
        res.unwrap_or_else(|ds| {
            panic!(
                "{rel} failed:\n{}",
                ds.iter()
                    .map(|d| sm.format_diagnostic(d))
                    .collect::<Vec<_>>()
                    .join("\n")
            )
        });
    }

    let (_, spec_m) = compile_single("spec_sum.vch", read_repo_file("examples/sum/spec_sum.vch"));
    let (_, exp_m) = compile_single(
        "explicit_sum.vch",
        read_repo_file("examples/sum/explicit_sum.vch"),
    );
    assert_eq!(
        spec_m.unwrap().contracts[0].semantic_digest,
        exp_m.unwrap().contracts[0].semantic_digest,
        "spec sugar and explicit contract must retain identical semantic_digest"
    );
}
