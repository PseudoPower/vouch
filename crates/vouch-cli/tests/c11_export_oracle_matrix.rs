#![forbid(unsafe_code)]
//! Integration tests for `vouch export-c` (Route A C11 oracle header export):
//! - Test 1: Pure Vouch (`settlement/v1.vch` + DECs + shrunk `.vcases.json` corpus) -> standalone C11
//!   `cc -std=c11 -Wall -Wextra -Werror -Wpedantic` harness verifying good vs buggy C11 candidates,
//!   plus `spec` auto-oracle and JSON schema checks.
//! - Test 2: Fail-closed safety (defective `--oracle` candidates `settle_batch_no_rollback` and
//!   `reserve_buggy_partial_write`, incompatible oracle, invalid prefix, out-of-i64 `BigInt`) writes
//!   no output file.
//! - Test 3: Live CartOS `cart_mem.c` pure-C11 oracle harness checking all exported `DEC`, corpus,
//!   and sampled oracle vectors across `plan_grant_bytes`, `activate_app`, `reserve_ticket`,
//!   `commit_ticket`, and `release_ticket`.

use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::Value;
use vouch_cli::run_from_iter;
use vouch_codegen_c::C11_ABI_VERSION;

static TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct Scratch(PathBuf);

impl Scratch {
    fn new(tag: &str) -> Self {
        let id = TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let dir = std::env::temp_dir().join(format!(
            "vouch_c11_oracle_matrix_{tag}_{}_{}",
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

    fn path_str(&self, name: &str) -> String {
        self.path(name).to_string_lossy().into_owned()
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn workspace_root() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .unwrap()
        .parent()
        .unwrap()
        .to_path_buf()
}

fn example_path(rel: &str) -> String {
    workspace_root()
        .join("examples")
        .join(rel)
        .to_string_lossy()
        .into_owned()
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
    let val: Value = serde_json::from_str(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "expected valid JSON output (exit={}): {e}\nstdout={}\nstderr={}",
            out.exit_code, out.stdout, out.stderr
        )
    });
    (out.exit_code, val)
}

fn compile_and_run_c11(
    dir: &Scratch,
    extra_c_sources: &[&Path],
    extra_include_dirs: &[&Path],
    pedantic: bool,
    c_source: &str,
) -> String {
    let c_path = dir.path("harness.c");
    let bin_path = dir.path("harness_bin");
    fs::write(&c_path, c_source).unwrap();

    let mut cmd = Command::new("cc");
    cmd.arg("-std=c11")
        .arg("-Wall")
        .arg("-Wextra")
        .arg("-Werror");
    if pedantic {
        cmd.arg("-Wpedantic");
    }
    cmd.arg("-I").arg(&dir.0);
    for inc in extra_include_dirs {
        cmd.arg("-I").arg(inc);
    }
    for src in extra_c_sources {
        cmd.arg(src);
    }
    cmd.arg(&c_path).arg("-o").arg(&bin_path);

    let cc_out = cmd.output().expect("failed to invoke C compiler `cc`");
    assert!(
        cc_out.status.success(),
        "C11 compilation failed:\nstdout={}\nstderr={}",
        String::from_utf8_lossy(&cc_out.stdout),
        String::from_utf8_lossy(&cc_out.stderr)
    );

    let run_out = Command::new(&bin_path)
        .output()
        .expect("failed to run compiled C11 binary");
    assert!(
        run_out.status.success(),
        "C11 binary exited with {:?}:\nstdout={}\nstderr={}",
        run_out.status.code(),
        String::from_utf8_lossy(&run_out.stdout),
        String::from_utf8_lossy(&run_out.stderr)
    );
    String::from_utf8(run_out.stdout).unwrap()
}

#[test]
fn t1_pure_vouch_settlement_export_c_and_standalone_c11_oracle_harness() {
    let tmp = Scratch::new("t1_settlement");
    let v1 = example_path("settlement/v1.vch");
    let decisions = example_path("settlement/decisions");
    let corpus = tmp.path_str("settlement.vcases.json");
    let header_path = tmp.path_str("settle_oracle.h");

    // 1. Run `vouch falsify` on `in_order` to produce a real `.vcases.json` regression corpus.
    let (fal_code, j_fal) = run_json(&[
        "falsify",
        &v1,
        "--target",
        "in_order",
        "--decisions",
        &decisions,
        "--corpus",
        &corpus,
    ]);
    assert_eq!(fal_code, 1, "expected in_order falsification: {j_fal}");
    assert!(tmp.path("settlement.vcases.json").exists());

    // 2. Export C11 oracle header for `settle` with verified oracle `settle_model`.
    let (exp_code, j_exp) = run_json(&[
        "export-c",
        &v1,
        "--target",
        "settle",
        "--oracle",
        "settle_model",
        "--decisions",
        &decisions,
        "--corpus",
        &corpus,
        "--max-inputs",
        "16",
        "-o",
        &header_path,
    ]);
    assert_eq!(exp_code, 0, "export-c settlement failed: {j_exp}");
    assert_eq!(j_exp["command"], "export-c");
    assert_eq!(j_exp["abi_version"], C11_ABI_VERSION);
    assert_eq!(j_exp["target"], "settle");
    assert_eq!(j_exp["oracle"], "settle_model");
    assert_eq!(j_exp["prefix"], "vouch");
    assert_eq!(j_exp["output_path"], header_path);
    assert!(j_exp["sir_digest"].as_str().unwrap().len() >= 32);

    let counts = &j_exp["case_counts"];
    assert_eq!(counts["decision_exact"], 3);
    assert_eq!(counts["decision_where"], 0);
    assert!(counts["corpus_regression"].as_u64().unwrap() >= 1);
    assert!(counts["sampled_oracle"].as_u64().unwrap() >= 1);
    assert_eq!(
        counts["total"].as_u64().unwrap(),
        counts["decision_exact"].as_u64().unwrap()
            + counts["decision_where"].as_u64().unwrap()
            + counts["sampled_oracle"].as_u64().unwrap()
            + counts["corpus_regression"].as_u64().unwrap()
    );
    assert!(tmp.path("settle_oracle.h").exists());

    // 3. Compile & execute a standalone C11 `-std=c11 -Wall -Wextra -Werror -Wpedantic` harness
    //    comparing BOTH a passing C11 `settle_ref` and a buggy C11 `settle_buggy`.
    let c_harness = r#"
#include "settle_oracle.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

enum { MAX_ACCTS = 32 };

static int find_acct(const vouch_entry_u64_int_t *accts, size_t len, uint64_t id) {
    for (size_t i = 0u; i < len; ++i) {
        if (accts[i].key == id) {
            return (int)i;
        }
    }
    return -1;
}

static vouch_Outcome_t settle_ref(
    const vouch_map_u64_int_t *before,
    const vouch_slice_Transfer_t *txs,
    vouch_entry_u64_int_t out_entries[MAX_ACCTS])
{
    assert(before->len <= MAX_ACCTS);
    for (size_t i = 0u; i < before->len; ++i) {
        out_entries[i] = before->entries[i];
        if (out_entries[i].value < 0LL) {
            return (vouch_Outcome_t){ .tag = VOUCH_OUTCOME_REJECT, .data = { .Commit = { .entries = NULL, .len = 0u } } };
        }
    }
    for (size_t t = 0u; t < txs->len; ++t) {
        const vouch_Transfer_t *tx = &txs->data[t];
        if (tx->amount <= 0LL || tx->from == tx->to) {
            return (vouch_Outcome_t){ .tag = VOUCH_OUTCOME_REJECT, .data = { .Commit = { .entries = NULL, .len = 0u } } };
        }
        int fi = find_acct(out_entries, before->len, tx->from);
        int ti = find_acct(out_entries, before->len, tx->to);
        if (fi < 0 || ti < 0) {
            return (vouch_Outcome_t){ .tag = VOUCH_OUTCOME_REJECT, .data = { .Commit = { .entries = NULL, .len = 0u } } };
        }
        out_entries[fi].value -= tx->amount;
        out_entries[ti].value += tx->amount;
    }
    for (size_t i = 0u; i < before->len; ++i) {
        if (out_entries[i].value < 0LL) {
            return (vouch_Outcome_t){ .tag = VOUCH_OUTCOME_REJECT, .data = { .Commit = { .entries = NULL, .len = 0u } } };
        }
    }
    return (vouch_Outcome_t){
        .tag = VOUCH_OUTCOME_COMMIT,
        .data = { .Commit = { .entries = out_entries, .len = before->len } }
    };
}

// Buggy sequential in-order candidate (fails intra-batch inflow DEC_001).
static vouch_Outcome_t settle_buggy(
    const vouch_map_u64_int_t *before,
    const vouch_slice_Transfer_t *txs,
    vouch_entry_u64_int_t out_entries[MAX_ACCTS])
{
    assert(before->len <= MAX_ACCTS);
    for (size_t i = 0u; i < before->len; ++i) {
        out_entries[i] = before->entries[i];
    }
    for (size_t t = 0u; t < txs->len; ++t) {
        const vouch_Transfer_t *tx = &txs->data[t];
        if (tx->amount <= 0LL || tx->from == tx->to) {
            return (vouch_Outcome_t){ .tag = VOUCH_OUTCOME_REJECT, .data = { .Commit = { .entries = NULL, .len = 0u } } };
        }
        int fi = find_acct(out_entries, before->len, tx->from);
        int ti = find_acct(out_entries, before->len, tx->to);
        if (fi < 0 || ti < 0 || out_entries[fi].value < tx->amount) {
            return (vouch_Outcome_t){ .tag = VOUCH_OUTCOME_REJECT, .data = { .Commit = { .entries = NULL, .len = 0u } } };
        }
        out_entries[fi].value -= tx->amount;
        out_entries[ti].value += tx->amount;
    }
    return (vouch_Outcome_t){
        .tag = VOUCH_OUTCOME_COMMIT,
        .data = { .Commit = { .entries = out_entries, .len = before->len } }
    };
}

int main(void) {
    assert(strcmp(VOUCH_ABI_VERSION, "vouch-c11-abi-v1") == 0);
    assert(VOUCH_SETTLE_CASE_COUNT >= 5u);

    size_t saw_exact = 0u;
    size_t saw_sampled = 0u;
    size_t saw_corpus = 0u;
    size_t buggy_rejected = 0u;

    for (size_t i = 0u; i < VOUCH_SETTLE_CASE_COUNT; ++i) {
        const vouch_settle_case_t *tc = &vouch_settle_cases[i];
        assert(tc->has_expected);
        if (tc->kind == VOUCH_CASE_DECISION_EXACT) { ++saw_exact; }
        if (tc->kind == VOUCH_CASE_SAMPLED_ORACLE) { ++saw_sampled; }
        if (tc->kind == VOUCH_CASE_CORPUS_REGRESSION) { ++saw_corpus; }

        vouch_entry_u64_int_t buf_good[MAX_ACCTS];
        vouch_Outcome_t actual_good = settle_ref(&tc->input.before, &tc->input.txs, buf_good);
        assert(vouch_settle_check_output(tc, &actual_good));
        assert(vouch_eq_Outcome(&tc->expected, &actual_good));

        vouch_entry_u64_int_t buf_bad[MAX_ACCTS];
        vouch_Outcome_t actual_bad = settle_buggy(&tc->input.before, &tc->input.txs, buf_bad);
        if (!vouch_settle_check_output(tc, &actual_bad)) {
            ++buggy_rejected;
        }
    }

    assert(saw_exact == 3u);
    assert(saw_sampled >= 1u);
    assert(saw_corpus >= 1u);
    assert(buggy_rejected >= 1u);

    printf("SETTLE_C11_OK cases=%u buggy_rejected=%zu\n",
           VOUCH_SETTLE_CASE_COUNT, buggy_rejected);
    return 0;
}
"#;

    let stdout = compile_and_run_c11(&tmp, &[], &[], true, c_harness);
    assert!(stdout.contains("SETTLE_C11_OK"), "stdout={stdout}");
    println!("t1 counts={} | {stdout}", counts);

    // 4. Verify `spec` auto-oracle (`examples/sum/spec_sum.vch`) and `--no-sample` behavior.
    let spec_sum = example_path("sum/spec_sum.vch");
    let (sum_code, j_sum) = run_json(&["export-c", &spec_sum, "--target", "sum"]);
    assert_eq!(sum_code, 0, "spec sum export-c failed: {j_sum}");
    assert_eq!(j_sum["target"], "sum");
    assert!(j_sum["oracle"].as_str().is_some());
    assert!(j_sum["case_counts"]["sampled_oracle"].as_u64().unwrap() >= 1);

    let (nosamp_code, j_nosamp) = run_json(&[
        "export-c",
        &v1,
        "--target",
        "settle",
        "--decisions",
        &decisions,
        "--no-sample",
    ]);
    assert_eq!(
        nosamp_code, 0,
        "no-oracle DEC-only export failed: {j_nosamp}"
    );
    assert_eq!(j_nosamp["oracle"], Value::Null);
    assert_eq!(j_nosamp["case_counts"]["decision_exact"], 3);
    assert_eq!(j_nosamp["case_counts"]["sampled_oracle"], 0);
}

#[test]
fn t2_fail_closed_refuses_defective_oracles_incompatible_oracles_and_out_of_i64() {
    let tmp = Scratch::new("t2_fail_closed");
    let v1_settle = example_path("settlement/v1.vch");
    let fast_settle = example_path("settlement/fast.vch");
    let decisions_settle = example_path("settlement/decisions");

    let v1_cm = example_path("cart_mem/v1.vch");
    let inplace_cm = example_path("cart_mem/inplace.vch");
    let falsify_dom = example_path("cart_mem/reserve_falsify.toml");

    // 1. Defective `settle_batch_no_rollback` fails closed on `AdapterOk` and writes no file.
    let bad_settle_h = tmp.path_str("should_not_exist_settle.h");
    let (c1, j1) = run_json(&[
        "export-c",
        &v1_settle,
        &fast_settle,
        "--target",
        "settle",
        "--oracle",
        "settle_batch_no_rollback",
        "--decisions",
        &decisions_settle,
        "-o",
        &bad_settle_h,
    ]);
    assert_ne!(c1, 0, "defective settle_batch_no_rollback must fail: {j1}");
    assert!(!Path::new(&bad_settle_h).exists());

    // 2. Defective `reserve_buggy_partial_write` fails closed on `reserve_falsify.toml` and writes no file.
    let bad_res_h = tmp.path_str("should_not_exist_reserve.h");
    let (c2, j2) = run_json(&[
        "export-c",
        &v1_cm,
        &inplace_cm,
        "--target",
        "reserve_ticket",
        "--oracle",
        "reserve_buggy_partial_write",
        "--domain",
        &falsify_dom,
        "-o",
        &bad_res_h,
    ]);
    assert_ne!(
        c2, 0,
        "defective reserve_buggy_partial_write must fail: {j2}"
    );
    assert!(!Path::new(&bad_res_h).exists());

    // 2b. Defective `reserve_buggy_partial_write` also fails closed when replaying shrunk corpus.
    let corpus_cm = tmp.path_str("reserve_bad.vcases.json");
    let (cf, _) = run_json(&[
        "falsify",
        &v1_cm,
        &inplace_cm,
        "--target",
        "reserve_buggy_partial_write",
        "--domain",
        &falsify_dom,
        "--corpus",
        &corpus_cm,
    ]);
    assert_eq!(cf, 1);
    let bad_res_corpus_h = tmp.path_str("should_not_exist_reserve_corpus.h");
    let (c2b, j2b) = run_json(&[
        "export-c",
        &v1_cm,
        &inplace_cm,
        "--target",
        "reserve_ticket",
        "--oracle",
        "reserve_buggy_partial_write",
        "--corpus",
        &corpus_cm,
        "--no-sample",
        "-o",
        &bad_res_corpus_h,
    ]);
    assert_ne!(
        c2b, 0,
        "defective reserve_buggy_partial_write must fail on corpus: {j2b}"
    );
    assert!(!Path::new(&bad_res_corpus_h).exists());

    // 3. Incompatible oracle (`commit_ticket_impl` for `activate_app`) fails closed.
    let bad_incompat_h = tmp.path_str("should_not_exist_incompat.h");
    let (c3, j3) = run_json(&[
        "export-c",
        &v1_cm,
        "--target",
        "activate_app",
        "--oracle",
        "commit_ticket_impl",
        "-o",
        &bad_incompat_h,
    ]);
    assert_ne!(c3, 0, "incompatible oracle must fail: {j3}");
    assert!(!Path::new(&bad_incompat_h).exists());

    // 4. Invalid prefix fails closed.
    let bad_prefix_h = tmp.path_str("should_not_exist_prefix.h");
    let (c4, j4) = run_json(&[
        "export-c",
        &v1_cm,
        "--target",
        "plan_grant_bytes",
        "--oracle",
        "plan_grant_bytes_model",
        "--prefix",
        "123bad",
        "-o",
        &bad_prefix_h,
    ]);
    assert_ne!(c4, 0, "invalid prefix must fail: {j4}");
    assert!(!Path::new(&bad_prefix_h).exists());

    // 5. Out-of-i64 BigInt (`9223372036854775808`) fails closed with no output written.
    let big_vch = tmp.path_str("big.vch");
    fs::write(
        &big_vch,
        r#"
contract id_c(x: Int) -> Int
pub total fn id_fn(x: Int) -> Int implements id_c { x }
decision DEC_TOO_BIG for id_c {
    input: (9223372036854775808),
    expect: 9223372036854775808,
}
"#,
    )
    .unwrap();
    let bad_big_h = tmp.path_str("should_not_exist_big.h");
    let (c5, j5) = run_json(&[
        "export-c",
        &big_vch,
        "--target",
        "id_c",
        "--oracle",
        "id_fn",
        "--no-sample",
        "-o",
        &bad_big_h,
    ]);
    assert_ne!(c5, 0, "out-of-i64 BigInt must fail: {j5}");
    assert!(!Path::new(&bad_big_h).exists());
}

#[test]
fn t3_live_cartos_cart_mem_c_pure_c11_oracle_harness() {
    let tmp = Scratch::new("t3_cart_mem");
    let v1 = example_path("cart_mem/v1.vch");
    let inplace = example_path("cart_mem/inplace.vch");
    let falsify_dom = example_path("cart_mem/reserve_falsify.toml");
    let corpus = tmp.path_str("reserve_shrunk.vcases.json");

    // 1. Run `vouch falsify` on `reserve_buggy_partial_write` to obtain shrunk `.vcases.json`.
    let (c_fal, j_fal) = run_json(&[
        "falsify",
        &v1,
        &inplace,
        "--target",
        "reserve_buggy_partial_write",
        "--domain",
        &falsify_dom,
        "--corpus",
        &corpus,
    ]);
    assert_eq!(c_fal, 1, "falsify must catch partial write: {j_fal}");

    // 2. Export all 5 C11 oracle headers with shared `--prefix cart_mem`.
    let plan_h = tmp.path_str("plan_grant_bytes.h");
    let act_h = tmp.path_str("activate_app.h");
    let res_h = tmp.path_str("reserve_ticket.h");
    let com_h = tmp.path_str("commit_ticket.h");
    let rel_h = tmp.path_str("release_ticket.h");

    let (cp, jp) = run_json(&[
        "export-c",
        &v1,
        "--target",
        "plan_grant_bytes",
        "--oracle",
        "plan_grant_bytes_model",
        "--prefix",
        "cart_mem",
        "-o",
        &plan_h,
    ]);
    assert_eq!(cp, 0, "export-c plan_grant_bytes failed: {jp}");
    assert_eq!(jp["case_counts"]["decision_exact"], 3);
    assert!(jp["case_counts"]["sampled_oracle"].as_u64().unwrap() >= 1);

    let (ca, ja) = run_json(&[
        "export-c",
        &v1,
        "--target",
        "activate_app",
        "--oracle",
        "activate_app_impl",
        "--prefix",
        "cart_mem",
        "-o",
        &act_h,
    ]);
    assert_eq!(ca, 0, "export-c activate_app failed: {ja}");
    assert_eq!(ja["case_counts"]["decision_exact"], 3);
    assert_eq!(ja["case_counts"]["decision_where"], 1);
    assert!(ja["case_counts"]["sampled_oracle"].as_u64().unwrap() >= 1);

    let (cr, jr) = run_json(&[
        "export-c",
        &v1,
        &inplace,
        "--target",
        "reserve_ticket",
        "--oracle",
        "reserve_inplace",
        "--corpus",
        &corpus,
        "--prefix",
        "cart_mem",
        "-o",
        &res_h,
    ]);
    assert_eq!(cr, 0, "export-c reserve_ticket failed: {jr}");
    assert_eq!(jr["case_counts"]["decision_exact"], 2);
    assert_eq!(jr["case_counts"]["corpus_regression"], 1);
    assert!(jr["case_counts"]["sampled_oracle"].as_u64().unwrap() >= 1);

    let (cc, jc) = run_json(&[
        "export-c",
        &v1,
        "--target",
        "commit_ticket",
        "--oracle",
        "commit_ticket_impl",
        "--prefix",
        "cart_mem",
        "-o",
        &com_h,
    ]);
    assert_eq!(cc, 0, "export-c commit_ticket failed: {jc}");
    assert_eq!(jc["case_counts"]["decision_exact"], 1);
    assert_eq!(jc["case_counts"]["decision_where"], 1);
    assert!(jc["case_counts"]["sampled_oracle"].as_u64().unwrap() >= 1);

    let (cl, jl) = run_json(&[
        "export-c",
        &v1,
        "--target",
        "release_ticket",
        "--oracle",
        "release_ticket_impl",
        "--prefix",
        "cart_mem",
        "-o",
        &rel_h,
    ]);
    assert_eq!(cl, 0, "export-c release_ticket failed: {jl}");
    assert_eq!(jl["case_counts"]["decision_where"], 1);
    assert!(jl["case_counts"]["sampled_oracle"].as_u64().unwrap() >= 1);

    // 3. Unconditional pedantic C11 check of all 5 exported headers included together.
    let pedantic_smoke = r#"
#include "plan_grant_bytes.h"
#include "activate_app.h"
#include "reserve_ticket.h"
#include "commit_ticket.h"
#include "release_ticket.h"
#include <assert.h>
#include <stdio.h>

int main(void) {
    assert(CART_MEM_PLAN_GRANT_BYTES_CASE_COUNT >= 4u);
    assert(CART_MEM_ACTIVATE_APP_CASE_COUNT >= 5u);
    assert(CART_MEM_RESERVE_TICKET_CASE_COUNT >= 4u);
    assert(CART_MEM_COMMIT_TICKET_CASE_COUNT >= 3u);
    assert(CART_MEM_RELEASE_TICKET_CASE_COUNT >= 2u);
    printf("CART_MEM_HEADERS_PEDANTIC_OK\n");
    return 0;
}
"#;
    let smoke_out = compile_and_run_c11(&tmp, &[], &[], true, pedantic_smoke);
    assert!(smoke_out.contains("CART_MEM_HEADERS_PEDANTIC_OK"));

    // 4. Live CartOS `cart_mem.c` cross-repo verification.
    let cartos_root = std::env::var_os("CARTOS_DIR")
        .map(PathBuf::from)
        .unwrap_or_else(|| workspace_root().parent().unwrap().join("cartos"));
    let cart_mem_c = cartos_root.join("core/src/cart_mem.c");

    if !cart_mem_c.exists() {
        if std::env::var("VOUCH_REQUIRE_CARTOS").as_deref() == Ok("1") {
            panic!(
                "VOUCH_REQUIRE_CARTOS=1 is set, but CartOS reference C source was not found at {}",
                cart_mem_c.display()
            );
        }
        eprintln!(
            "skipping live C11 cart_mem.c oracle test: {} not found (set VOUCH_REQUIRE_CARTOS=1 to require)",
            cart_mem_c.display()
        );
        return;
    }

    let core_src_inc = cartos_root.join("core/src");
    let core_inc = cartos_root.join("core/include");
    let abi_inc = cartos_root.join("abi/include");

    let live_c_driver = r#"
#include "cart_mem_internal.h"
#include "plan_grant_bytes.h"
#include "activate_app.h"
#include "reserve_ticket.h"
#include "commit_ticket.h"
#include "release_ticket.h"
#include <assert.h>
#include <stdio.h>
#include <string.h>

static void noop_lock(void *ctx) { (void)ctx; }
static void noop_unlock(void *ctx) { (void)ctx; }

static cart_mem_pool_t to_c_pool(const cart_mem_MemPool_t *p) {
    switch (p->tag) {
    case CART_MEM_MEMPOOL_APP: return CART_MEM_APP;
    case CART_MEM_MEMPOOL_SYSTEM: return CART_MEM_SYSTEM;
    case CART_MEM_MEMPOOL_BACKGROUND: return CART_MEM_BACKGROUND;
    default: return (cart_mem_pool_t)99;
    }
}

static cart_mem_MemPool_t from_c_pool(uint8_t p) {
    switch (p) {
    case CART_MEM_APP: return (cart_mem_MemPool_t){ .tag = CART_MEM_MEMPOOL_APP };
    case CART_MEM_SYSTEM: return (cart_mem_MemPool_t){ .tag = CART_MEM_MEMPOOL_SYSTEM };
    default: return (cart_mem_MemPool_t){ .tag = CART_MEM_MEMPOOL_BACKGROUND };
    }
}

static cart_mem_MemErr_t map_cart_err(cart_err_t err) {
    switch (err) {
    case CART_ERR_INVALID: return (cart_mem_MemErr_t){ .tag = CART_MEM_MEMERR_INVALID };
    case CART_ERR_BUSY: return (cart_mem_MemErr_t){ .tag = CART_MEM_MEMERR_BUSY };
    case CART_ERR_DENIED: return (cart_mem_MemErr_t){ .tag = CART_MEM_MEMERR_DENIED };
    case CART_ERR_OVERFLOW: return (cart_mem_MemErr_t){ .tag = CART_MEM_MEMERR_OVERFLOW };
    case CART_ERR_STALE: return (cart_mem_MemErr_t){ .tag = CART_MEM_MEMERR_STALE };
    case CART_ERR_QUOTA: return (cart_mem_MemErr_t){ .tag = CART_MEM_MEMERR_QUOTA };
    default:
        assert(!"unexpected cart_err_t");
        return (cart_mem_MemErr_t){ .tag = CART_MEM_MEMERR_INVALID };
    }
}

static void ledger_to_c(
    const cart_mem_MemLedger_t *vl,
    cart_mem_ledger_t *cl,
    cart_host_cfg_t *cfg,
    cart_service_t svc_storage[CART_SERVICE_CAP],
    const cart_service_t *svc_ptrs[CART_SERVICE_CAP])
{
    memset(cl, 0, sizeof(*cl));
    memset(cfg, 0, sizeof(*cfg));
    memset(svc_storage, 0, sizeof(cart_service_t) * CART_SERVICE_CAP);
    memset(svc_ptrs, 0, sizeof(const cart_service_t *) * CART_SERVICE_CAP);

    cfg->sys.lock_fn = noop_lock;
    cfg->sys.unlock_fn = noop_unlock;
    cfg->supported_abi_ver = 1;
    cfg->memory.max_app_host_bytes = (uint32_t)vl->max_app_host_bytes;
    cfg->memory.app_pool_bytes = (uint32_t)vl->app_pool_bytes;
    cfg->memory.system_pool_bytes = (uint32_t)vl->system_pool_bytes;
    cfg->memory.background_pool_bytes = (uint32_t)vl->background_pool_bytes;

    for (size_t i = 0u; i < vl->services.len; ++i) {
        const cart_mem_SvcPolicy_t *sp = &vl->services.data[i];
        assert(sp->svc_id >= 1u && sp->svc_id <= CART_SERVICE_CAP);
        size_t slot = (size_t)(sp->svc_id - 1u);
        svc_storage[slot].name = "svc";
        svc_storage[slot].version = 1;
        svc_storage[slot].memory.max_app_bytes = (uint32_t)sp->max_app_bytes;
        svc_storage[slot].memory.allow_system = sp->allow_system;
        svc_storage[slot].memory.allow_background = sp->allow_background;
        svc_ptrs[slot] = &svc_storage[slot];
    }

    cl->cfg = cfg;
    cl->services = svc_ptrs;
    cl->last_ticket = vl->last_ticket;
    cl->last_gen = (uint32_t)vl->last_gen;
    cl->stopping = vl->stopping;

    cl->stats.app_gen = (uint32_t)vl->app_gen;
    cl->stats.grant_bytes = (uint32_t)vl->grant_bytes;
    cl->stats.active.reserved_bytes = (uint32_t)vl->active_reserved;
    cl->stats.active.committed_bytes = (uint32_t)vl->active_committed;
    cl->stats.active.peak_bytes = (uint32_t)vl->active_peak;
    cl->stats.app_pool.reserved_bytes = (uint32_t)vl->app_reserved;
    cl->stats.app_pool.committed_bytes = (uint32_t)vl->app_committed;
    cl->stats.app_pool.peak_bytes = (uint32_t)vl->app_peak;
    cl->stats.system.reserved_bytes = (uint32_t)vl->sys_reserved;
    cl->stats.system.committed_bytes = (uint32_t)vl->sys_committed;
    cl->stats.system.peak_bytes = (uint32_t)vl->sys_peak;
    cl->stats.background.reserved_bytes = (uint32_t)vl->bg_reserved;
    cl->stats.background.committed_bytes = (uint32_t)vl->bg_committed;
    cl->stats.background.peak_bytes = (uint32_t)vl->bg_peak;

    assert(vl->entries.len <= CART_MEM_TICKETS);
    for (size_t i = 0u; i < vl->entries.len; ++i) {
        const cart_mem_TicketEntry_t *ve = &vl->entries.data[i];
        cl->entries[i].ticket = ve->ticket;
        cl->entries[i].app_gen = (uint32_t)ve->app_gen;
        cl->entries[i].bytes = (uint32_t)ve->bytes;
        cl->entries[i].svc_id = (uint16_t)ve->svc_id;
        cl->entries[i].pool = (uint8_t)to_c_pool(&ve->pool);
        cl->entries[i].committed = ve->committed;
    }
}

static void ledger_from_c(
    const cart_mem_ledger_t *cl,
    const cart_mem_MemLedger_t *orig_vl,
    cart_mem_MemLedger_t *vl,
    cart_mem_TicketEntry_t entry_buf[CART_MEM_TICKETS])
{
    *vl = *orig_vl;
    vl->app_gen = (cart_mem_int_t)cl->stats.app_gen;
    vl->grant_bytes = (cart_mem_int_t)cl->stats.grant_bytes;
    vl->active_reserved = (cart_mem_int_t)cl->stats.active.reserved_bytes;
    vl->active_committed = (cart_mem_int_t)cl->stats.active.committed_bytes;
    vl->active_peak = (cart_mem_int_t)cl->stats.active.peak_bytes;
    vl->app_reserved = (cart_mem_int_t)cl->stats.app_pool.reserved_bytes;
    vl->app_committed = (cart_mem_int_t)cl->stats.app_pool.committed_bytes;
    vl->app_peak = (cart_mem_int_t)cl->stats.app_pool.peak_bytes;
    vl->sys_reserved = (cart_mem_int_t)cl->stats.system.reserved_bytes;
    vl->sys_committed = (cart_mem_int_t)cl->stats.system.committed_bytes;
    vl->sys_peak = (cart_mem_int_t)cl->stats.system.peak_bytes;
    vl->bg_reserved = (cart_mem_int_t)cl->stats.background.reserved_bytes;
    vl->bg_committed = (cart_mem_int_t)cl->stats.background.committed_bytes;
    vl->bg_peak = (cart_mem_int_t)cl->stats.background.peak_bytes;
    vl->last_ticket = cl->last_ticket;
    vl->last_gen = (cart_mem_int_t)cl->last_gen;
    vl->stopping = cl->stopping;

    size_t count = 0u;
    for (size_t i = 0u; i < CART_MEM_TICKETS; ++i) {
        if (cl->entries[i].ticket != 0u) {
            entry_buf[count].ticket = cl->entries[i].ticket;
            entry_buf[count].app_gen = (cart_mem_int_t)cl->entries[i].app_gen;
            entry_buf[count].bytes = (cart_mem_int_t)cl->entries[i].bytes;
            entry_buf[count].svc_id = (uint64_t)cl->entries[i].svc_id;
            entry_buf[count].pool = from_c_pool(cl->entries[i].pool);
            entry_buf[count].committed = cl->entries[i].committed;
            ++count;
        }
    }
    vl->entries.data = count > 0u ? entry_buf : NULL;
    vl->entries.len = count;
}

int main(void) {
    size_t total_checked = 0u;

    // 1. `plan_grant_bytes` -> `cart_mem_plan`
    for (size_t i = 0u; i < CART_MEM_PLAN_GRANT_BYTES_CASE_COUNT; ++i) {
        const cart_mem_plan_grant_bytes_case_t *tc = &cart_mem_plan_grant_bytes_cases[i];
        cart_mem_profile_t profile = {
            .max_app_host_bytes = (uint32_t)tc->input.cap,
            .app_pool_bytes = (uint32_t)tc->input.cap,
            .system_pool_bytes = 0u,
            .background_pool_bytes = 0u
        };
        cart_manifest_t manifest;
        memset(&manifest, 0, sizeof(manifest));
        memcpy(manifest.id, "app.vouch", 10);
        manifest.resources.host_memory_min_bytes = (uint32_t)tc->input.min_req;
        manifest.resources.host_memory_preferred_bytes = (uint32_t)tc->input.pref_req;
        cart_preflight_diag_t diag;
        uint32_t grant = 0u;
        cart_err_t err = cart_mem_plan(&profile, &manifest, &diag, &grant);
        assert(err == CART_OK);
        cart_mem_int_t actual = (cart_mem_int_t)grant;
        assert(cart_mem_plan_grant_bytes_check_output(tc, &actual));
        ++total_checked;
    }

    // 2. `activate_app` -> `cart_mem_activate_locked`
    for (size_t i = 0u; i < CART_MEM_ACTIVATE_APP_CASE_COUNT; ++i) {
        const cart_mem_activate_app_case_t *tc = &cart_mem_activate_app_cases[i];
        cart_mem_ledger_t cl;
        cart_host_cfg_t cfg;
        cart_service_t svc_storage[CART_SERVICE_CAP];
        const cart_service_t *svc_ptrs[CART_SERVICE_CAP];
        ledger_to_c(&tc->input.ledger, &cl, &cfg, svc_storage, svc_ptrs);

        cart_resource_req_t req = {
            .host_memory_min_bytes = (uint32_t)tc->input.min_req,
            .host_memory_preferred_bytes = (uint32_t)tc->input.pref_req
        };
        cart_err_t err = cart_mem_activate_locked(&cl, (uint32_t)tc->input.gen, &req);

        cart_mem_MemLedger_t after_vl;
        cart_mem_TicketEntry_t entry_buf[CART_MEM_TICKETS];
        ledger_from_c(&cl, &tc->input.ledger, &after_vl, entry_buf);

        cart_mem_MemOutcome_t actual;
        if (err == CART_OK) {
            actual = (cart_mem_MemOutcome_t){
                .tag = CART_MEM_MEMOUTCOME_OK,
                .data = { .Ok = after_vl }
            };
        } else {
            assert(cart_mem_eq_MemLedger(&tc->input.ledger, &after_vl));
            actual = (cart_mem_MemOutcome_t){
                .tag = CART_MEM_MEMOUTCOME_ERR,
                .data = { .Err = map_cart_err(err) }
            };
        }
        assert(cart_mem_activate_app_check_output(tc, &actual));
        ++total_checked;
    }

    // 3. `reserve_ticket` -> `cart_mem_reserve` (includes DEC + shrunk corpus + sampled)
    for (size_t i = 0u; i < CART_MEM_RESERVE_TICKET_CASE_COUNT; ++i) {
        const cart_mem_reserve_ticket_case_t *tc = &cart_mem_reserve_ticket_cases[i];
        cart_mem_ledger_t cl;
        cart_host_cfg_t cfg;
        cart_service_t svc_storage[CART_SERVICE_CAP];
        const cart_service_t *svc_ptrs[CART_SERVICE_CAP];
        ledger_to_c(&tc->input.ledger, &cl, &cfg, svc_storage, svc_ptrs);

        cart_mem_account_t acct = {
            .app_gen = (uint32_t)tc->input.app_gen,
            .svc_id = (uint16_t)tc->input.svc_id,
            .pool = to_c_pool(&tc->input.pool)
        };
        size_t req_bytes = tc->input.bytes <= 0 ? 0u : (size_t)tc->input.bytes;
        cart_mem_ticket_t out_ticket = 0u;
        cart_err_t err = cart_mem_reserve(&cl, acct, req_bytes, &out_ticket);

        cart_mem_MemLedger_t after_vl;
        cart_mem_TicketEntry_t entry_buf[CART_MEM_TICKETS];
        ledger_from_c(&cl, &tc->input.ledger, &after_vl, entry_buf);

        cart_mem_MemOutcome_t actual;
        if (err == CART_OK) {
            actual = (cart_mem_MemOutcome_t){
                .tag = CART_MEM_MEMOUTCOME_RESERVED,
                .data = { .Reserved = { .f0 = after_vl, .f1 = out_ticket } }
            };
        } else {
            assert(cart_mem_eq_MemLedger(&tc->input.ledger, &after_vl));
            actual = (cart_mem_MemOutcome_t){
                .tag = CART_MEM_MEMOUTCOME_ERR,
                .data = { .Err = map_cart_err(err) }
            };
        }
        assert(cart_mem_reserve_ticket_check_output(tc, &actual));
        ++total_checked;
    }

    // 4. `commit_ticket` -> `cart_mem_commit`
    for (size_t i = 0u; i < CART_MEM_COMMIT_TICKET_CASE_COUNT; ++i) {
        const cart_mem_commit_ticket_case_t *tc = &cart_mem_commit_ticket_cases[i];
        cart_mem_ledger_t cl;
        cart_host_cfg_t cfg;
        cart_service_t svc_storage[CART_SERVICE_CAP];
        const cart_service_t *svc_ptrs[CART_SERVICE_CAP];
        ledger_to_c(&tc->input.ledger, &cl, &cfg, svc_storage, svc_ptrs);

        size_t act_bytes = tc->input.actual <= 0 ? 0u : (size_t)tc->input.actual;
        cart_err_t err = cart_mem_commit(&cl, tc->input.ticket, act_bytes);

        cart_mem_MemLedger_t after_vl;
        cart_mem_TicketEntry_t entry_buf[CART_MEM_TICKETS];
        ledger_from_c(&cl, &tc->input.ledger, &after_vl, entry_buf);

        cart_mem_MemOutcome_t actual;
        if (err == CART_OK) {
            actual = (cart_mem_MemOutcome_t){
                .tag = CART_MEM_MEMOUTCOME_OK,
                .data = { .Ok = after_vl }
            };
        } else {
            assert(cart_mem_eq_MemLedger(&tc->input.ledger, &after_vl));
            actual = (cart_mem_MemOutcome_t){
                .tag = CART_MEM_MEMOUTCOME_ERR,
                .data = { .Err = map_cart_err(err) }
            };
        }
        assert(cart_mem_commit_ticket_check_output(tc, &actual));
        ++total_checked;
    }

    // 5. `release_ticket` -> `cart_mem_release`
    for (size_t i = 0u; i < CART_MEM_RELEASE_TICKET_CASE_COUNT; ++i) {
        const cart_mem_release_ticket_case_t *tc = &cart_mem_release_ticket_cases[i];
        cart_mem_ledger_t cl;
        cart_host_cfg_t cfg;
        cart_service_t svc_storage[CART_SERVICE_CAP];
        const cart_service_t *svc_ptrs[CART_SERVICE_CAP];
        ledger_to_c(&tc->input.ledger, &cl, &cfg, svc_storage, svc_ptrs);

        cart_err_t err = cart_mem_release(&cl, tc->input.ticket);

        cart_mem_MemLedger_t after_vl;
        cart_mem_TicketEntry_t entry_buf[CART_MEM_TICKETS];
        ledger_from_c(&cl, &tc->input.ledger, &after_vl, entry_buf);

        cart_mem_MemOutcome_t actual;
        if (err == CART_OK) {
            actual = (cart_mem_MemOutcome_t){
                .tag = CART_MEM_MEMOUTCOME_OK,
                .data = { .Ok = after_vl }
            };
        } else {
            assert(cart_mem_eq_MemLedger(&tc->input.ledger, &after_vl));
            actual = (cart_mem_MemOutcome_t){
                .tag = CART_MEM_MEMOUTCOME_ERR,
                .data = { .Err = map_cart_err(err) }
            };
        }
        assert(cart_mem_release_ticket_check_output(tc, &actual));
        ++total_checked;
    }

    printf("LIVE_CARTOS_CART_MEM_ORACLE_OK total_checked=%zu\n", total_checked);
    return 0;
}
"#;

    let live_out = compile_and_run_c11(
        &tmp,
        &[&cart_mem_c],
        &[&core_src_inc, &core_inc, &abi_inc],
        false,
        live_c_driver,
    );
    assert!(
        live_out.contains("LIVE_CARTOS_CART_MEM_ORACLE_OK"),
        "live_out={live_out}"
    );
    println!(
        "t3 plan={} act={} res={} com={} rel={} | {live_out}",
        jp["case_counts"],
        ja["case_counts"],
        jr["case_counts"],
        jc["case_counts"],
        jl["case_counts"],
    );
}
