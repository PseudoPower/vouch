# S2.1 / K2.0 实施计划 · 增量隔离、Witness 包装壳、多解 `plan` 与 K2 义务扩展

依据 [架构 v5](mvp-architecture.md) §§1.4、4.3、6.2–6.3、7.1–7.3、8，衔接已落地的 [S1.1/K1.0](s1-k1-implementation-plan.md)、[S1.2/K1.1](s1-k1-part2-implementation-plan.md) 与 [K1.2.2 可靠性修复](k1.2.2-followup-review.md)（基线 `21600f8`）。

本计划是 **S2 / K2 三阶段路线**的 **Stage 1**：

- **Stage 1（本计划 · `S2.1 + K2.0`）**：`DeltaMap` / `CowStage` 增量隔离运行时、`@verify(witness, fallback)` 运行时包装壳与失败回退、多解 `@nondet` `plan` 与 `expect_where` 裁决、K2 源码独立义务扩展（`ContractEnsures` / `AdapterOk` / `CheckerSoundness` / 确定性跨输入与 `via` `ContractLaw`）、函数内路径值级 Witness（L1）以及 `audit` `RuntimeChecked` 证据账本。
- **Stage 2（已落地 · `S2.2 + K2.1`）**：新增不受信 crate `crates/vouch-alethe`，支持 Alethe 2.0（Core + QF_UF + QF_LIA）外部证明重建为 VCL `ProofStep` 并交由 `vouch-kernel` 复核。详见 [S2.2/K2.1 实施计划](s2-k2-part2-implementation-plan.md) 与 [评审记录](s2-2-k2-1-review.md)。
- **Stage 3（已落地 · `S2.3 + K2.2`）**：跨函数一等值级 Witness（`Checked<T, P>`），统一接通运行期 `check` 与两阶段拓扑防环静态 `from_proved`（由 `PathFacts`、`.vpf` 或 `.alethe` 消解，未证静态位点在 `vouch codegen` 中 fail-closed 拒绝），升级 `vcl-k2-v2` / `sir-s2-v1` / `vir-s2-v1`，并由 `examples/settlement/proofs/all_laws.vpf` 补齐清结算 `settle_model` 全部 4 条 Law 的全称证明。详见 [S2.3/K2.2 实施计划](s2-k2-part3-implementation-plan.md) 与 `T84`–`T95`。

---

## 1. 阶段目标与核心演示场景

### 1.1 受保护的 `settle_batch` 包装壳与增量隔离（`S2.1a`）

为生产实现标注 `@verify(witness = ..., fallback = ...)` 后，代码生成器为 `inout Map` 自动织入 `DeltaMap` 写集隔离、`AdapterOk`（基于 $O(M \log N)$ `equals_base()`）、Witness 校验、原子发布与失败回退：

```sh
# 1. 生成包含 DeltaMap 增量隔离与 Witness 包装壳的安全 Rust 代码
vouch codegen examples/settlement/v1.vch examples/settlement/fast.vch \
  examples/settlement/verified.vch --target rust -o target/gen/settlement_verified.rs

# 2. 审计受保护候选：展示 RuntimeChecked（区分 ProvedChecker / UnprovedChecker）、
#    AdapterOk / CheckerSoundness 义务状态与完整执行依赖
vouch audit --no-cache \
  --show settle_batch_guarded \
  examples/settlement/v1.vch examples/settlement/fast.vch examples/settlement/verified.vch
```

**关键行为红线**：
- 未标注 `@verify` 的 `settle_batch_no_rollback` 仍生成**裸 Rust 代码**，继续忠实复现 DEC-003 脏账本缺陷，不破坏既有 S1.1 三路对拍。
- 标注 `@verify(witness = ..., fallback = settle_batch)` 的 `settle_batch_guarded`（即便内部故意复用未回滚逻辑）在 DEC-003 上：
  1. 原账本在候选执行期间仅以不可变 `&BTreeMap` 借用，**绝不被提前修改**；
  2. `AdapterOk` 调用 `delta.equals_base()` 捕获脏写，向 `WitnessObserver` 上报 `CandidateFailed { reason: AdapterOkFailed }`；
  3. 丢弃写集，从原始未变账本执行 `settle_batch` 回退并重新检验 `AdapterOk && witness`；
  4. 上报 `FallbackSucceeded` 并返回合法结果，调用方全程观测不到脏账本，且**原始候选失败事件绝不被抹除**。

### 1.2 多解 `plan` 与 `executes_to`（`S2.1b`）

完整落地 [架构 v5 §6.3](mvp-architecture.md) 的多解划转清单场景：

```sh
# 1. 两个合法候选在相同输入上返回不同划转方案，均通过 @nondet contract plan 与 expect_where 裁决
vouch check examples/plan/v1.vch examples/plan/candidates.vch --target plan_canonical --kernel
vouch check examples/plan/v1.vch examples/plan/candidates.vch --target plan_alt --kernel

# 2. 透支候选在原始 check / falsify 中被立即抓出（中间余额不足）
vouch check examples/plan/v1.vch examples/plan/candidates.vch --target plan_buggy_overdraft

# 3. 证明 plan_buggy_overdraft 的 CheckerSoundness（executes_to 满足 plan::ensures）并签发 vcl-k2-v1 证书
vouch prove examples/plan/v1.vch examples/plan/candidates.vch \
  --proof examples/plan/proofs/checker_soundness.vpf \
  --cert-out target/certs/plan_checker_soundness.vcert

# 4. 审计 plan_buggy_overdraft：CheckerSoundness 变为 UniversalProved，
#    plan::ensures 记为 RuntimeChecked (ProvedChecker)
vouch audit --no-cache --show plan_buggy_overdraft \
  --proof examples/plan/proofs/checker_soundness.vpf \
  --cert target/certs/plan_checker_soundness.vcert \
  examples/plan/v1.vch examples/plan/candidates.vch

# 5. 生成带 executes_to + plan_canonical 回退的受保护 Rust 代码并运行对拍
vouch codegen examples/plan/v1.vch examples/plan/candidates.vch \
  --target rust -o target/gen/plan_verified.rs
```

### 1.3 函数内路径值级 Witness（L1）与 K2.0 义务（`K2.0`）

```rust
pub total fn is_sorted(xs: List<Int>) -> bool { ... }
pub total fn binary_search(xs: List<Int>, target: Int) -> Option<Int>
    requires is_sorted(xs)
{ ... }

pub total fn checked_search(xs: List<Int>, target: Int) -> Option<Int> {
    if !is_sorted(xs) {
        return None;
    }
    binary_search(xs, target) // PathFacts 自动消解 requires is_sorted(xs)
}
```

| 场景 | 必须观察到的结果 |
| --- | --- |
| `settle_batch_guarded`（DEC-003） | 观测到 `CandidateFailed(AdapterOkFailed)` + `FallbackSucceeded`，原账本零脏写暴露 |
| `DeltaMap` 成本实测（$N = 10\,000, M = 10$） | 写集仅含 $\le 20$ 个触碰键，快照/比较/提交耗时与分配显著低于全量克隆（不退化为 $O(N)$） |
| `plan_canonical` vs `plan_alt` | 在 `(100,50,0,0) -> (0,0,80,70)` 上产出不同合法清单，均通过 `expect_where` 裁决与小核双算 |
| `plan_buggy_overdraft`（生成 Rust） | 包装壳经 `executes_to` 拦截透支清单，上报 `CandidateFailed(WitnessRejected)`，回退至 `plan_canonical` 并二次验过 |
| `plan::checker_soundness` 证书与审计 | 无证书时 `audit` 报告 `RuntimeChecked (UnprovedChecker)` 且 `CheckerSoundness` 待证；验过 `vcl-k2-v1` 证书后升级为 `RuntimeChecked (ProvedChecker)` |
| 旧版 `vcl-k1-v2` 证书复用 | `audit --no-cache --cert` 明确拒绝（退出码 `4`），提示按 `vcl-k2-v1` 重签，绝不静默升级 |
| 函数内路径值级 Witness | `if !P(x) { return ...; } if !Q(y) { return ...; } f(x, y)` 自动消解 `requires P(x) && Q(y)`；一旦对 `x` 发生原地写修改（新 SSA 绑定），旧 `P(x)` 事实失效并拒绝未重检调用 |

---

## 2. 工程边界、版本升级与 Crate 拓扑

本阶段（S2.1/K2.0）保持当时的 **11-crate** 工作区结构不变；`crates/vouch-alethe` 已在后续 Stage 2（S2.2/K2.1）引入，当前工作区为 12 crate。全工作区维持 `edition = "2024"` 与 `#![forbid(unsafe_code)]`：

```text
crates/
  vouch-rt/            新增 DeltaMap / DeltaPatch / CowStage / WitnessObserver / WitnessEvent / WitnessRuntimeError
  vouch-front/         新增 @verify(witness = ..., fallback = ...) 与 decision expect_where 解析与语义检查（E0216）
  vouch-sir/           升级 sir-s2-v0：SirVerifyPolicy、DecisionExpect::{Exact, Where}，语义摘要覆盖策略与裁决谓词
  vouch-explore/       支持 expect_where 裁决重放、反例缩减与 @nondet 多解候选检查
  vouch-lower/         独立生成 ContractEnsures / AdapterOk / CheckerSoundness / 跨输入与 via ContractLaw 义务；支持 expect_where 闭合目标降级
  vouch-kernel/        升级 vcl-k2-v1：扩展 PropertyKind 与 ObligationId；强化 PathFacts（L1 路径值级 Witness）；新增 expect_where 目标核验
  vouch-proof/         .vpf 支持绑定 ContractEnsures / AdapterOk / CheckerSoundness / 跨输入义务，支持多目标定理证书签发
  vouch-vir/           升级 vir-s2-v0：新增 VirWitnessWrapper / VirIsolationMode / DeltaMap 容器语句降级
  vouch-codegen-rust/  为标注 @verify 的函数生成安全 Rust 增量隔离包装壳与 _with_observer 入口
  vouch-cli/           升级 check --kernel、prove、audit --no-cache（RuntimeChecked 账本与执行依赖披露）、codegen
```

### 三条不可突破的工程红线

1. **`vouch-kernel` 零向上依赖与零静默版本升级**：`vouch-kernel` 仍不依赖前端、`SIR`、`VIR`、`vouch-rt`、`vouch-proof` 或任何外部求解器；`VCL_VERSION` 升级至 `"vcl-k2-v1"`，所有旧版 `vcl-k1-v1` / `vcl-k1-v2` 证书在 `audit --no-cache --cert` 中一律以退出码 `4` 明确拒绝。
2. **裸生成与包装壳严格分流**：无 `@verify` 的函数不改变既有 `VIR → Rust` 语义；有 `@verify` 的函数必须通过 Rust 借用检查器静态保证“候选执行期间仅持原账本不可变引用”，且包装壳内**绝不**将校验失败伪装成业务 `Rejected`。
3. **证据诚实分层**：未通过小核证明 `CheckerSoundness` 的 `@verify` 候选，在 `audit` 中只能标记 `RuntimeChecked (UnprovedChecker)`，绝不能声称已获完整运行时契约保证；闭合 `expect_where` 裁决仍属于 `ClosedInputEvalEq`（单点闭合证据），不得冒充 `UniversalProved`。

### 固定跨 Crate 契约

| 接口 / 类型 | 语义契约 |
| --- | --- |
| `vouch_rt::DeltaMap<'a, K, V>` | $O(1)$ 打开不可变基表快照；$O(\log M + \log N)$ `get`/`set`/`remove`/`contains_key`；$O(M \log N)$ `equals_base()` 与 `into_patch().apply_to(base)`；确定性按键升序遍历 `keys()`/`values()`/`iter()` |
| `vouch_rt::CowStage<'a, T>` | 非 `Map` `inout` 惰性写时复制；未写时 `equals_base()` $O(1)$，写后支持值比较与 `into_patch().apply_to(base)` |
| `vouch_rt::WitnessObserver` | 回调接收 `WitnessEvent`，默认实现 `NoopObserver`（零开销）与 `RecordingObserver`（测试断言） |
| `vouch_sir::SirVerifyPolicy` | 绑定 `witness_fn: FnId`、`fallback_fn: FnId`、`contract_id: ContractId`、`span: Span`，计入 `SirFunction.semantic_digest` |
| `vouch_sir::DecisionExpect` | `Exact(SirExpr)` \| `Where { binder_id: LocalId, binder_name: String, predicate: SirExpr, span: Span }` |
| `vouch_kernel::PropertyKind` | `ContractLaw` \| `ContractEnsures` \| `AdapterOk` \| `CheckerSoundness` \| `UserTheorem` |
| `vouch_kernel::check_eval_eq` | 同时支持精确相等目标与 `expect_where` 布尔目标（`pred(target(args...)) == true`），对 `pred` 同样执行 T47 传递防自引用检查 |
| `vouch_vir::VirWitnessWrapper` | 描述受保护函数的 `raw_fn`、`adapter_ok_fn`（可选）、`obs_fn`（可选）、`witness_fn`、`fallback_fn`、每个 `inout` 参数的 `VirIsolationMode` 及提交分支判定 |

---

## 3. 核心机制的机械规则

### 3.1 `vouch-rt`：增量隔离容器与观测原语（`S2.1a`）

1. **`DeltaMap<'a, K: Ord + Clone, V: Clone + PartialEq>`**（位于 `crates/vouch-rt/src/delta.rs`，零 `unsafe`）：
   - 内部表示：
     ```rust
     pub struct DeltaMap<'a, K, V> {
         base: &'a BTreeMap<K, V>,
         overlay: BTreeMap<K, Option<V>>,
     }
     pub struct DeltaPatch<K, V> {
         overlay: BTreeMap<K, Option<V>>,
     }
     ```
   - 读操作：
     - `get(&self, k: &K) -> Option<V>`：先查 `overlay`，命中 `Some(Some(v))` 返回 `Some(v.clone())`，命中 `Some(None)` 返回 `None`，未命中回退 `base.get(k).cloned()`。
     - `contains_key(&self, k: &K) -> bool`：同上逻辑。
     - `len(&self) -> Int`：以 `base.len()` 为基准，仅遍历 `overlay` 增减净键数（存在键被删 `-1`，新键插入 `+1`），时间 **$O(M \log N)$**。
     - `keys()` / `values()` / `to_btree_map()` / `iter_merged()`：采用规范键序双指针归并 `base` 与 `overlay`，保证与 `BTreeMap` 顺序完全一致。
   - 写操作：
     - `set(&mut self, k: K, v: V)`：`self.overlay.insert(k, Some(v))`。
     - `remove(&mut self, k: &K)`：`self.overlay.insert(k.clone(), None)`（或当 `base` 不含 `k` 时直接 `overlay.remove(k)`，保持写集紧凑）。
   - 校验与提交：
     - `touched_keys(&self) -> usize`：返回 `self.overlay.len()`（用于观测与基准断言）。
     - `equals_base(&self) -> bool`：**仅遍历 `self.overlay`**，对每条 `(k, opt_v)` 检查 `opt_v.as_ref() == self.base.get(k)`。若候选写入后再恢复原值，返回 `true`；若存在任意残留脏写，返回 `false`；总复杂度 **$O(M \log N)$**。
     - `into_patch(self) -> DeltaPatch<K, V>`：消耗 `DeltaMap` 释放 `&'a BTreeMap<K, V>` 共享借用。
     - `DeltaPatch::apply_to(self, target: &mut BTreeMap<K, V>)`：仅对 `overlay` 中的 $M$ 条记录执行 `insert` / `remove`，复杂度 **$O(M \log N)$**。
2. **`CowStage<'a, T: Clone + PartialEq>`**（用于非 `Map` `inout` 参数）：
   - 内部持有 `base: &'a T` 与 `staged: Option<T>`；只读访问 `as_ref()` 零拷贝；首次可变访问 `as_mut()` 才触发 `base.clone()`；`equals_base()` 在 `staged.is_none()` 时 $O(1)$ 返回 `true`，否则执行 `*staged == *base`；`into_patch()` 释放借用后可 `apply_to(target: &mut T)`。
3. **`WitnessObserver` 与故障语义**：
   ```rust
   #[derive(Debug, Clone, PartialEq, Eq)]
   pub enum WitnessFailureReason {
       AdapterOkFailed,
       WitnessRejected,
   }

   #[derive(Debug, Clone, PartialEq, Eq)]
   pub enum WitnessEvent {
       CandidateAccepted { candidate: &'static str, touched_keys: usize },
       CandidateFailed { candidate: &'static str, reason: WitnessFailureReason, touched_keys: usize },
       FallbackSucceeded { candidate: &'static str, fallback: &'static str, touched_keys: usize },
       FallbackFailed { candidate: &'static str, fallback: &'static str, reason: WitnessFailureReason },
   }
   ```
   - `WitnessRuntimeError`：当候选失败且 `fallback` 自身也未通过 `AdapterOk && witness` 时，原状态保持**完全未修改**，包装壳上报 `FallbackFailed` 并 `panic!("vouch_rt: witness and fallback both failed for ...")`（或经 `_checked` 变体返回 `Result<R, WitnessRuntimeError>`，便于测试断言双失败不破坏状态）。

---

### 3.2 `vouch-front` + `vouch-sir`：`@verify` 与 `expect_where`（`S2.1b`）

#### 3.2.1 `@verify` 注解语法与语义检查（新增 `DiagCode::E0216InvalidVerifyAttr`）

语法（位于函数声明前，允许与 `pub` / `total` / `pure` 组合）：

```rust
@verify(witness = executes_to, fallback = plan_canonical)
pub total fn plan_buggy_overdraft(before: Ledger, target: Ledger) -> List<Transfer>
    implements plan
{ ... }
```

前端与语义检查规则（全部 fail-closed，报错定位精确 `Span`）：
1. 只能标注在带 `implements C`（含 `implements C via`）的候选函数上；标注在 `contract` / `spec` / 普通辅助函数上报 `E0216`。
2. 必须同时提供 `witness = <ident>` 与 `fallback = <ident>`（不支持重复键或未知键；缺失任一字段报 `E0216`，防止残缺包装壳冒充完整运行期保护）。
3. `witness` 必须解析为已存在的 `total fn`、无 `inout` 参数、返回 `bool`：
   - 参数签名必须精确匹配 `(c_param_0, ..., c_param_{k-1}, obs_y: C.ret_ty) -> bool`（顺序与契约入参及公开返回类型一致）。
4. `fallback` 必须解析为已存在的 `total fn`：
   - 不得等于被标注函数自身（禁止直接自回退环），且不得沿 `fallback` 链形成环（检测 `@verify` 回退图无环）；
   - 必须实现**同一个契约 `C`**（含版本一致），且与被标注函数具有相同的参数列表（含 `inout` 模式）与原始返回类型；若被标注函数带 `via`，`fallback` 也必须带 `via` 绑定同一契约 `C`。
5. 单向依赖红线：`@verify` 引用的 `witness` / `fallback` 不得破坏 `specs/` 不可反向依赖 `src/` 的规则；`SirFunction.semantic_digest` 覆盖 `SirVerifyPolicy`，修改 `witness` 或 `fallback` 会立即使旧证书失效。

#### 3.2.2 `decision` 的 `expect_where` 语法与语义

语法：

```rust
decision DEC_PLAN_001 for plan@v1 {
    input: (
        Ledger { 1: 100, 2: 50, 3: 0, 4: 0 },
        Ledger { 1: 0, 2: 0, 3: 80, 4: 70 },
    ),
    expect_where: |steps| executes_to(
        Ledger { 1: 100, 2: 50, 3: 0, 4: 0 },
        steps,
        Ledger { 1: 0, 2: 0, 3: 80, 4: 70 },
    ) && steps.len() <= 3,
    rationale: "多解划转接口只约束合法性与笔数上界，不固定单一方案",
}
```

静态规则：
1. `decision` 中 `expect:` 与 `expect_where:` 二选一（同时出现或均缺失报 `E0102`）。
2. `expect_where: |y| <pred>` 中，绑定变量 `y` 的类型自动绑定为目标契约 `C.ret_ty`，`<pred>` 必须类型为 `bool`、不能含 `inout` 修改、不能调用抽象契约 `C` 自身（`E0205`）。
3. `SirModule` 将 `DecisionCase.expect` 升级为 `DecisionExpect::{Exact(SirExpr), Where { binder_id, binder_name, predicate, span }}`，`semantic_digest` 与 `SIR_VERSION`（`"sir-s2-v0"`）同步更新。
4. `vouch-explore`：
   - 重放 `DecisionExpect::Where` 时，求值候选（或 `via` 投影 `obs_y`）得到 `actual`，再在 `{ binder_id => actual }` 局部环境中求值 `predicate`，必须为 `SirValue::Bool(true)`，否则报 `DecisionMismatch`。
   - `probe` 在 `@nondet` 契约上将 `expect_where` 纳入可行性检查（仅筛选满足谓词的输出），且不把同一输入下的多个合法解误判为失败。

---

### 3.3 `vouch-vir`（`vir-s2-v0`）与 `vouch-codegen-rust`：Witness 包装壳织入（`S2.1c`）

1. **双轨降级策略**：
   - 未带 `@verify` 的函数：与 `vir-s1-v0` 完全一致，生成裸函数（零额外包装，保持 S1.1 三路对拍与缺陷复现）。
   - 带 `@verify(witness = w, fallback = fb)` 的函数 `f`：
     - **模式 1（无 `inout` 参数，如 `plan_buggy_overdraft`）**：
       - 生成私有 `fn f__raw(params...) -> R`；
       - 生成公开 `pub fn f(params...) -> R`（委托 `f_with_observer(..., &mut NoopObserver)`）与 `pub fn f_with_observer<O: WitnessObserver>(params..., observer: &mut O) -> R`（以及返回 `Result<R, WitnessRuntimeError>` 的 `f_checked`）：
         ```rust
         let cand_ret = f__raw(args...);
         if w(args..., &cand_ret) {
             observer.on_event(WitnessEvent::CandidateAccepted { candidate: "f", touched_keys: 0 });
             return Ok(cand_ret);
         }
         observer.on_event(WitnessEvent::CandidateFailed {
             candidate: "f",
             reason: WitnessFailureReason::WitnessRejected,
             touched_keys: 0,
         });
         let fb_ret = fb(args...);
         if w(args..., &fb_ret) {
             observer.on_event(WitnessEvent::FallbackSucceeded { candidate: "f", fallback: "fb", touched_keys: 0 });
             return Ok(fb_ret);
         }
         observer.on_event(WitnessEvent::FallbackFailed {
             candidate: "f",
             fallback: "fb",
             reason: WitnessFailureReason::WitnessRejected,
         });
         Err(WitnessRuntimeError::new("f", "fb", WitnessFailureReason::WitnessRejected))
         ```
     - **模式 2（含 `inout` + `via`，如 `settle_batch_guarded`）**：
       - 生成私有 `fn f__raw(...) -> RawR`，其中每个 `inout Map<K, V>` 参数自动降级为 `&mut DeltaMap<'_, K, V>`（函数体内的 `.get`/`.set`/`.remove`/`.contains`/`.len` 全部生成到 `DeltaMap` 方法），其他 `inout T` 降级为 `&mut CowStage<'_, T>`。
       - 私有生成 `f__adapter_ok` 与 `f__obs`（从 `SirViaClause` 机械降级，复现 §2.4 规则）：
         - 对 `ViaStateDisposition::PreservedByFrame` 的 `inout Map`，**直接生成 `delta.equals_base()`**（$O(M \log N)$，绝不全量扫描或克隆基表！）；
         - 对 `ViaStateDisposition::ExposedInOutcome` 的分支，仅在 `adapter_ok && witness` 全部通过后才 `patch.apply_to(ledger)` 原子提交！
       - **增量观测优化（避免 `obs` 构造触发 $O(N)$ 拷贝的基准路径）**：
         - `DeltaMap::to_btree_map()` 用于通用 Vouch `witness(old_ledger, txs, obs_outcome)`（适用于中小规模通用校验器）；
         - 当 `Status::Rejected`（不暴露 `ledger`）时，`obs = Outcome::Reject`，**完全不需要 `to_btree_map()`**，整条 `AdapterOk`（`delta.equals_base()`）+ 抛弃写集路径严格为 **$O(M \log N)$**；
         - 同步提供 `DeltaMap` 感知的基准对照（在 `vouch-rt` 与集成测试中分别实测 $N = 10\,000, M = 10$ 的“快照打开 / `equals_base()` 校验 / `apply_to()` 提交 / 丢弃回滚”对比“全量 `BTreeMap::clone()` + 整表比较”的时间与分配差异）。
       - **回退隔离**：候选失败时先释放 `DeltaMap` 写集（原 `ledger` 从未被 `&mut` 借用！），再在**新的** `DeltaMap::new(&*ledger)` 上执行 `fb__raw`（若 `fb` 本身也生成了隔离变体则复用，否则在 `DeltaMap` 副本上隔离执行），并对 `fb` 的结果执行**同等 `AdapterOk && witness` 校验**后才原子提交。
2. **禁止隐式绕过**：若 `f` 内部调用另一个带 `inout` 的辅助函数 `helper(inout ledger, ...)`，在隔离模式下同步生成 `helper__staged` 变体（按可达 `inout` 调用图传播 `DeltaMap`/`CowStage` 签名，未覆盖的复杂嵌套形态 fail-closed 报 `VirLowerError::UnsupportedStagedInOutCall`）。

---

### 3.4 多解示例 `examples/plan/` 与 `examples/settlement/verified.vch`

#### `examples/plan/` 目录规划

```text
examples/plan/
├── v1.vch                       # Ledger/Transfer/nonnegative、executes_to、@nondet contract plan、DEC_PLAN_001/002/003
├── candidates.vch               # plan_canonical（全函数回退）、plan_alt（另一合法解）、plan_buggy_overdraft（@verify 包装）
└── proofs/
    └── checker_soundness.vpf    # 证明 plan_buggy_overdraft 的 CheckerSoundness（vcl-k2-v1）
```

- **`plan_canonical`（全函数确定性回退）**：
  - 使用两层有限 `for` 循环遍历 `before.keys()`（无 `while`）：维护 `cur = before`，对外层付款账户 `p`（`cur[p] > target[p]`）与内层收款账户 `r`（`cur[r] < target[r]`），每次转出 `amt = min(surplus, deficit)`，更新 `cur[p]`、`cur[r]` 并将 `Transfer { from: p, to: r, amount: amt }` 压入 `steps`。
  - 100% 满足 K0/K2 `total fn` 准入，在所有合法输入上生成 $\le |K| - 1$ 笔且满足 `executes_to(before, steps, target)` 的清单。
- **`plan_alt`（第二合法解）**：
  - 反向配对收款方（先收集 `receivers` 列表反序或先满足大编号收款方），在 `(100,50,0,0) -> (0,0,80,70)` 上产生 `A→D 70, A→C 30, B→C 50`，而 `plan_canonical` 产生 `A→C 80, A→D 20, B→D 50`——直观演示多解接口下两个不同输出均合法。
- **`plan_buggy_overdraft`（透支缺陷 + `@verify` 保护）**：
  - 标注 `@verify(witness = executes_to, fallback = plan_canonical)`；
  - 在 `(100,50,0,0) -> (0,0,80,70)` 上故意返回 `[A→C 80, A→D 21, B→D 49, B→A 1]`（净额相同但第 2 笔透支）；
  - 裸跑 `vouch check` / `vouch falsify` 抓出 `EnsuresViolated` / `DecisionMismatch`；
  - 生成的 Rust 包装壳经 `executes_to` 拦截透支、记录 `CandidateFailed(WitnessRejected)`、回退到 `plan_canonical` 并验证通过返回合法清单。

#### `examples/settlement/verified.vch`

- 提供 `settle_witness_via_model(before: Ledger, txs: List<Transfer>, out: Outcome) -> bool { out == settle_model(before, txs) }`（`total fn`）以及受保护候选：
  - `settle_batch_guarded`（故意复用 `settle_batch_no_rollback` 逻辑，标注 `@verify(witness = settle_witness_via_model, fallback = settle_batch)`），专门用于端到端验证 DEC-003 场景下 `DeltaMap` 拦截脏写并安全回退且不掩盖原失败。

---

### 3.5 K2.0 小核义务扩展、L1 路径值级 Witness 与 `audit` 账本

#### 3.5.1 `vouch-kernel` 升级至 `vcl-k2-v1`

1. **`VCL_VERSION = "vcl-k2-v1"`**：
   - `vouch-proof::verify_universal_cert_binding` 与 `vouch-cli` `audit --no-cache --cert` 检查 `cert.vcl_version == VCL_VERSION`，旧 `vcl-k1-v1` / `vcl-k1-v2` 证书一律报分歧退出码 `4`。
2. **`PropertyKind` 与 `ObligationId` 扩展**：
   ```rust
   pub enum PropertyKind {
       ContractLaw,
       ContractEnsures,
       AdapterOk,
       CheckerSoundness,
       UserTheorem,
   }
   ```
   - `ObligationId::display_id()` 规范前缀：`law:`、`ensures:`、`adapter_ok:`、`checker_soundness:`、`theorem:`，确保不同类别义务绝不发生 ID 碰撞（并全部计入 `compute_obligation_digest`）。
3. **独立源码义务生成（`vouch-lower::lower_function_env_with_obligations`）**：
   - **`ContractEnsures`**（同签名与 `via` 均生成）：
     - 同签名：$\forall x.\; P_C(x) \Rightarrow \text{ensures}_i(x, f(x))$；
     - `via`：$\forall x.\; P_C(x) \Rightarrow (f\text{\$adapter\_ok}(x) \land \text{ensures}_i(x, f\text{\$obs}(x)))$。
   - **`AdapterOk`**（凡带 `via` 的候选自动生成）：
     - $\forall x.\; P_C(x) \Rightarrow f\text{\$adapter\_ok}(x)$。
   - **`CheckerSoundness`**（凡带 `@verify(witness = w, ...)` 的候选自动生成）：
     - 对每条单点契约约束 $R_k(x, y)$（含 `ensures` 与单点 `law`），生成：
       $$\forall x, y.\; P_C(x) \land w(x, y) \Rightarrow R_k(x, y)$$
     - 特别地，对于 `plan_buggy_overdraft`（`witness = executes_to`），其 `CheckerSoundness` 义务为：
       `∀ before, target, steps. P_plan(before, target) ∧ executes_to(before, steps, target) ⇒ executes_to(before, steps, target)`，可直接通过 `.vpf`（1 步 `assume`）由小核签发 `UniversalProved` 证书；
     - 若 `witness` 写错（例如只检查首尾或恒返 `true`），该义务在小核中**不可证明**且可被反例证伪！
   - **确定性跨输入 `ContractLaw` 与 `via` `ContractLaw`**：
     - 对 `@deterministic` 契约的多调用点 Law（如 `swap_neighbors`、`split_two`），将每个 `C(args_i)` 替换为 `target_fn(args_i)`（或 `via` 下的 `f$obs(args_i)`），并合取所有调用点的前提 $P_C(\text{args}_i)$ 与 Law 自身 `requires` 作为前件，生成标准 `ProofObligation`（从 `UnsupportedUniversalObligation` 升级为可证明的 `UnprovedUniversalObligation`！）。
     - 对 `@nondet` 契约仍拒绝多调用点 Law（保持 `E0209`）。
4. **`expect_where` 闭合目标降级与 T47 延续**：
   - `lower_decision_goal_inner` 对 `DecisionExpect::Where { binder_id, predicate, .. }` 生成：
     - `lhs`: `let y = target_call in predicate(y)`？**不！** 为保持 `check_eval_eq` 要求 `goal.lhs` 直接调用目标的强绑定不变式，引入清晰方案：
       - **方案（推荐）**：在 `VclGoal` 新增可选字段 `rhs_predicate: Option<(VarId, VclTerm)>`（或 `VclGoalKind::{EvalEq { rhs }, EvalPred { result_var, predicate }}`）——先由小核独立求值 `lhs = target(args...)` 得规范值 `v`，再在 `{ result_var => v }` 下求值 `predicate` 并断言等于 `Bool(true)`！
       - 好处：`lhs` 依然严格约束为 `Call(target_def, args)`，对 `predicate` 直接复用 `rhs_transitively_references_any`（延续 T47 传递防自引用禁令！），且证书 `canonical_value` 直接记录目标产出的规范值 `v`（与 SIR 双算逐值比对！）。
5. **L1 函数内路径值级 Witness（`crates/vouch-kernel/src/admit.rs`）**：
   - 强化 `extract_canon_facts` 与 `is_provably_bool`：
     - 当短路合取 `a && b`（即 `If { cond: a, then_branch: b, else_branch: false }`）在条件为 `true` 时，递归把 `a` 与 `b` 均写入 `PathFacts`；
     - 当短路析取 `a || b`（即 `If { cond: a, then_branch: true, else_branch: b }`）在条件为 `false` 时，递归把 `!a` 与 `!b` 均写入 `PathFacts`；
     - 在 `is_provably_bool` 中递归支持 `If { cond: a, then_branch: b, else_branch: false }`（合取消解：同时证明 `a` 与 `b`）与 `If { cond: a, then_branch: true, else_branch: b }`（析取消解：证明 `a` 或 `b`）；
     - 在 `check_domain` 的 `Match` 分支上，对 `Bool` 类型的 `VclPattern::Lit(VclValue::Bool(b))` 模式分支调用 `with_true_cond(scrutinee)` / `with_false_cond(scrutinee)`；
     - 对 `StepContinue` / `StepReturn` 路径继续严格遵守 T42 遮蔽清理（`without_vars`），确保任意 `let` 遮蔽或 `let mut` SSA 重绑定后旧谓词见证立即失效。

#### 3.5.2 `vouch-cli` `audit --no-cache` 的 `RuntimeChecked` 账本

对带 `@verify(witness = w, fallback = fb)` 的候选 `f`，`audit --no-cache`（text & JSON）输出：
1. `verify_policy`: `{ witness, fallback, isolation: "delta_overlay" | "cow" | "pure_value", has_via_adapter_ok }`；
2. `runtime_checked_obligations`：逐条列出受包装壳保护的契约性质（`ensures`、单点 `law`、`AdapterOk`），根据对应 `CheckerSoundness` 证书是否在本轮无缓存核验通过，分别标注：
   - `RuntimeChecked (ProvedChecker)`（附已核验的 `CheckerSoundness` 证书 ID 与 `proof_digest`）；
   - `RuntimeChecked (UnprovedChecker)`（显式提示“仅记录运行期校验事实，Checker 可靠性尚未证明”，并在 `unproved_obligations` 保留 `CheckerSoundness`）。
3. `execution_dependencies`：显式列出 `vouch-vir (vir-s2-v0)`、`vouch-codegen-rust`、`vouch-rt`（含 `DeltaMap`/`CowStage`）、`witness` 包装壳、`fallback` 与 `rustc`。

---

## 4. 模块拆解与并行任务 DAG

任务拆为 **5 条清晰可并行的工作流**，先锁定底层类型/IR，再并行展开运行时、代码生成、小核义务与示例验收：

```mermaid
flowchart TD
    W1["W1 · vouch-rt<br/>DeltaMap / CowStage / WitnessObserver<br/>+ N=10,000 隔离成本测试"]
    W2["W2 · vouch-front + vouch-sir<br/>@verify 语法语义(E0216) + expect_where<br/>+ sir-s2-v0"]
    W3["W3 · vouch-kernel (vcl-k2-v1)<br/>PropertyKind 扩展 + EvalPred(T47)<br/>+ L1 PathFacts 路径 Witness"]
    W4["W4 · vouch-vir (vir-s2-v0) + vouch-codegen-rust<br/>VirWitnessWrapper + DeltaMap 降级<br/>+ 包装壳生成与回退观测"]
    W5["W5 · vouch-lower + vouch-explore + vouch-proof<br/>K2 义务生成 + expect_where 重放/降级<br/>+ .vpf 绑定新义务类型"]
    W6["W6 · vouch-cli + examples/plan + verified.vch<br/>RuntimeChecked 审计 + 迁移拒绝<br/>+ T51–T62 端到端回归套件"]

    W1 --> W4
    W2 --> W4
    W2 --> W5
    W3 --> W5
    W4 --> W6
    W5 --> W6
```

- **并行第 1 波**：`W1`（`vouch-rt`）、`W2`（`vouch-front` + `vouch-sir`）、`W3`（`vouch-kernel`）互相无写文件冲突，可完全并行。
- **并行第 2 波**：`W4`（`vouch-vir` + `vouch-codegen-rust`，依赖 `W1` + `W2`）与 `W5`（`vouch-lower` + `vouch-explore` + `vouch-proof`，依赖 `W2` + `W3`）完全并行。
- **收口第 3 波**：`W6`（`vouch-cli`、`examples/plan/`、`examples/settlement/verified.vch`、端到端 `T51`–`T62`、`README.md` 与全量回归验收）。

---

## 5. 验收测试矩阵（`T51`–`T62`）

在保留全部既有 178 个工作区测试零修改全绿的前提下，新增 `crates/vouch-cli/tests/s2_k2_part1_matrix.rs` 及各 crate 单元测试覆盖以下 12 组验收项：

| 编号 | 验证目标 | 必须断言的关键条件 |
| --- | --- | --- |
| **T51** | `DeltaMap` 与 `CowStage` 语义及成本红线 | $O(1)$ 快照打开；读覆盖/删除墓碑/写后恢复 `equals_base() == true`；残留脏写 `equals_base() == false`；$N = 10\,000, M = 10$ 时 `touched_keys() <= 20` 且不克隆基表，`apply_to()` 后与全量操作完全等价 |
| **T52** | `@verify` 静态语义拒绝（`E0216`） | 缺 `witness`/`fallback`、非 `total` checker、checker 含 `inout`、签名不匹配、fallback 实现不同契约、直接或间接自回退环、挂在非候选函数上均报 `E0216` 与精准 `Span` |
| **T53** | `settle_batch_guarded` 包装壳与零脏写暴露 | 在 DEC-003 上运行生成 Rust：`RecordingObserver` 必须同时记录 `CandidateFailed(AdapterOkFailed)` 与 `FallbackSucceeded`；原账本在候选执行前/后均未被污染；无 `@verify` 的 `settle_batch_no_rollback` 仍忠实复现脏账本 |
| **T54** | 双失败不发布未验证状态 | 构造候选与 `fallback` 均违反 `witness` / `AdapterOk` 的测试：验证上报 `CandidateFailed` + `FallbackFailed`、返回 `WitnessRuntimeError`（或显式 panic），且调用方 `inout` 原账本字节级未变 |
| **T55** | `expect_where` 多解裁决与 T47 防自引用 | `plan_canonical` 与 `plan_alt` 产出不同清单但均通过 `check --kernel` 与 `audit --no-cache`；`expect_where` 谓词直接或经 `map`/辅助函数传递引用目标函数时被小核以 `GoalBindingMismatch` 拒绝 |
| **T56** | `examples/plan/` 端到端多解与透支回退 | `plan_buggy_overdraft` 裸跑被 `check`/`falsify` 证伪；生成 Rust 包装壳在 `(100,50,0,0)->(0,0,80,70)` 上捕获 `CandidateFailed(WitnessRejected)` 并回退到 `plan_canonical`，输出经 `executes_to` 二次验过且与 SIR 一致 |
| **T57** | `CheckerSoundness` 义务生成、证明与防伪 | `plan_buggy_overdraft` 自动生成 `checker_soundness:plan/ensures_0@plan_buggy_overdraft`；`.vpf` 证毕签发 `vcl-k2-v1` 证书；若把 `witness` 换为恒真 `always_true`，义务在小核中无法用恒等式伪造通过 |
| **T58** | `AdapterOk` / `ContractEnsures` / 跨输入与 `via` `ContractLaw` 义务生成 | `settle_model` 的 `swap_neighbors`、`split_two` 升级为 `UnprovedUniversalObligation`（带完整合取前提）；`settle_batch` 自动生成 `adapter_ok:settle@settle_batch` 与 `law:settle/conservation@settle_batch` |
| **T59** | `audit --no-cache` 的 `RuntimeChecked` 分级与执行依赖 | 未提供 `CheckerSoundness` 证书时输出 `RuntimeChecked (UnprovedChecker)`；提供有效 `vcl-k2-v1` 证书后升级为 `RuntimeChecked (ProvedChecker)`；篡改源码或 `witness` 函数后复用旧证书以退出码 `4` 拒绝 |
| **T60** | `vcl-k1-v2` 旧证书零静默升级 | 向 `audit --no-cache --cert` 传入旧版 `vcl-k1-v2` 证书，必须以退出码 `4` 拒绝并提示升级；重新 `prove` 清结算守恒签发 `vcl-k2-v1` 证书后无缓存重验全绿 |
| **T61** | L1 函数内路径值级 Witness（正向） | `if !is_sorted(xs) { return None; } if !nonempty(xs) { return None; } binary_search(xs, t)` 与 `match is_sorted(xs) { true => ..., false => ... }` 在 `vouch-kernel` 准入通过，自动消解 `requires is_sorted(xs) && nonempty(xs)` |
| **T62** | L1 函数内路径值级 Witness（写入/遮蔽失效负向） | 在 `if !is_sorted(xs) { return None; }` 后执行 `xs.push(v)`（或 `let xs = ...` 遮蔽）再调用 `binary_search(xs, t)`，必须被小核拒绝（`UnresolvedCalleePrecondition`），绝不沿用过期 witness |

### 整体验收命令

```sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
cargo run --locked -p vouch-cli -- prove examples/settlement/v1.vch \
  --proof examples/settlement/proofs/conservation.vpf --cert-out target/k20_settlement.vcert
cargo run --locked -p vouch-cli -- audit --no-cache examples/settlement/v1.vch \
  --proof examples/settlement/proofs/conservation.vpf --cert target/k20_settlement.vcert
cargo run --locked -p vouch-cli -- prove examples/plan/v1.vch examples/plan/candidates.vch \
  --proof examples/plan/proofs/checker_soundness.vpf --cert-out target/k20_plan.vcert
cargo run --locked -p vouch-cli -- audit --no-cache --show plan_buggy_overdraft \
  --proof examples/plan/proofs/checker_soundness.vpf --cert target/k20_plan.vcert \
  examples/plan/v1.vch examples/plan/candidates.vch
```

---

## 6. 与 Stage 2 / Stage 3 的接口

- **面向 Stage 2（`S2.2 + K2.1` Alethe 重建，已落地）**：本阶段将 `VCL_VERSION` 统一至 `vcl-k2-v1` 并在 `UniversalCertificate` 中预留可选字段 `proof_source: Option<String>`（默认 `"vpf"`）。Stage 2 已按该预留对 Alethe 证书填写 `"alethe-reconstructed"`，且未再提升 `VCL_VERSION`。
- **面向 Stage 3（`S2.3 + K2.2` 跨函数 `Checked<T, P>`）**：本阶段打通 L1 `PathFacts` 对一般 `total fn` 布尔谓词、短路合取/析取与 `match bool` 的路径事实消解，Stage 3 引入 `Checked<T, P>` 类型后可直接复用同一套 `PathFacts` 与 `ProofObligation` 基础设施。
