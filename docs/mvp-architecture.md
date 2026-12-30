# Vouch 语言与多引擎正确性系统 — MVP 架构设计（v2）

> **版本说明**：本版（v2）在基线 `2db5831` 上全面吸收了 [MVP 架构评审](mvp-architecture-review.md) 的全部 P0/P1 意见，将 **Spec-First（规约先行）工作流**、**按性质组织的诚实信任账本**、**全分支运行时 Witness 校验** 与 **语义变更审查（`vouch diff --semantic`）** 提升为一等架构机制，并将 MVP 路线调整为“先垂直打穿 Spec Explorer 5 步闭环，再横向扩展 MVS 与证明引擎”。
>
> **定位**：面向工程落地的轻量化“高保证核心模块语言（Verified Core Language）”。
> 吸收 Anthropic Rattle 的核心解耦哲学（非交互、代码与证明物理分离、不信任生产者的小核验货、可执行参考实现当 Spec），但剥离其重型系统级复杂度，转而采用 **同源可执行 Spec + 可变值语义（MVS）+ 统一窄腰 IR + 三引擎（矛/护甲/盾）联动** 架构。

---

## 1. 命名、核心原语与文件规范

### 1.1 语言命名：**Vouch**
- **含义**：英文 *vouch* 意为“担保、佐证、出具凭证”（*vouch for correctness*）。
- **核心隐喻**：不同于 Lean（偏数学推演）或 Rattle（偏底层系统），**Vouch 的第一性原则是“先钉死规约，再按性质分级背书”**：
  - 在第一行生产代码写出之前，Vouch 先帮人类消除需求歧义、固化业务裁决；
  - 在生产实现落地之后，静态数学证明只是最高等级的证据之一，最小反例搜索（证伪）、有界验证与运行时 Witness 校验同样是语言的一等公民。

### 1.2 CLI 命令设计：确定性内核原语 vs 上层 AI 编排

为保持核心工具链纯粹、确定性且不绑定特定大模型，Vouch 严格区分**确定性内核命令**与**上层 Agent 工作流**：

| 命令 | 层级 | 职责 |
|---|---|---|
| `vouch probe` | **确定性内核** | **无实现阶段可用**。对单份 Spec 探测可观察歧义（同输入允许两个不同可见结果）与无解矛盾（合法输入无任何允许输出） |
| `vouch diff --semantic <v1> <v2>` | **确定性内核** | 搜索两版 Spec 或两个候选模型间的行为差异（成功→拒绝、拒绝→成功、双成功但可见结果不同），自动标出翻转的历史人类裁决（`DEC-*`） |
| `vouch check` | **确定性内核** | 日常秒级开发闭环：类型/MVS 检查 + 重放人类裁决（`decisions/`）与回归反例（`corpus/`）+ 轻量证伪 |
| `vouch falsify` | **确定性内核** | 深度运行有界枚举/符号执行、覆盖引导 Fuzz 与结构化 Shrinking |
| `vouch prove` | **确定性内核** | 针对声明静态证明的性质生成/增量更新 `.vpf` 答卷与 `.vcert` 凭证 |
| `vouch audit --no-cache` | **确定性内核** | 抛弃一切缓存由独立小核全量重验，打印脱糖命题并输出**按性质组织的信任账本（Trust Ledger）** |
| `vouch clarify` | **上层 Agent Skill** | 编排层工作流：AI 读取模糊需求 → 起草多个候选模型 → 调用确定性 `vouch probe` 与 `vouch diff --semantic` 找出最小区分输入（如 `DEC-001` / `DEC-002`）请业务负责人裁决 |

> [!TIP]
> **备选命名参考**：如果偏好更偏向“符契/核对”的意象，备选 **Tally**（`.tly`）或 **Keel**（`.keel`）。本文档统一使用 **Vouch**。

### 1.3 文件后缀与资产职责边界

| 后缀 / 位置 | 资产角色 | 维护者 / 审计者 | 核心约束 |
|---|---|---|---|
| `specs/decisions/DEC-*.vch` | **Examples · 人类业务裁决** | 业务负责人批准，纳入版本控制 | 记录稳定编号、输入、预期结果、理由与适用 Spec 版本；**与机器自动搜出的 `corpus/` 严格分开** |
| `specs/*_laws.vch` | **Laws · 独立业务性质** | 人类工程师 / AI 共写，**人类必审** | 从业务需求独立写出守恒、成功条件、顺序无关、失败回滚等性质 |
| `specs/*.vch` | **Model · 可执行参考模型** | 人类工程师 / AI 共写，**人类必审** | 宿主语言的 `pure` 子集；定义**包含非法输入在内**的完整对外行为，天生可执行 |
| `src/*.vch` | **工程实现与契约签名** | 人类 / AI 编写 | 干净业务/高性能代码，共用同一门语言，无证明脚本污染 |
| `verify/witnesses/*.vch` | **运行时 Witness Checker** | **人类必审**（体积极小，几十行级） | 须覆盖全部可观察分支（含拒绝分支），并由静态证明引擎证明其可靠性 |
| `verify/proofs/*.vpf` | **静态证明答卷**（Vouch Proof File） | 主要由 **AI Agent / 求解器** 生成 | 人类**无需阅读**；填充编译器生成的证明义务结构，禁止留洞或私加公理 |
| `verify/corpus/*.vcases.json` | **机器反例回归库** | Falsifier 自动固化，提交进 Git | 记录历史自动发现的最小反例，防止实现回归 |
| `target/sir/*.vsir` | **窄腰中间表示**（Spec-Annotated IR） | 编译器生成 | 唯一单一事实源，同时驱动代码生成、Spec Explorer 与三大引擎 |
| `vouch.certs.lock` | **离线证明凭证锁文件** | 静态证明引擎固化 | 加速日常构建；`vouch audit --no-cache` 必须完全绕过它 |

> [!NOTE]
> **渐进生长原则**：`decisions` / `laws` / `model` / `src` 全部支持按需渐进引入，不强制第一天写齐四份文件。团队可以从几行 `laws` 起步 → 用 `probe` 逼出首批 `DEC-*` → 语义收敛后沉淀 `model` → 最后接入高速 `src` 实现与按性质分级验证。

---

## 2. 总体架构与仓库布局

### 2.1 系统架构总览：Spec Explorer 入口 + 统一窄腰 + 可插拔三引擎

遵循 **“轻量语言前端 + 稳定窄腰 SIR + 编排器与三大引擎”** 架构。面向开发者的 **Spec Explorer**（承载 `probe` 与 `diff --semantic`）直接作为编排器之上的查询入口，复用 SIR、Falsifier 的枚举/采样/缩减能力以及 Prover 的 SMT 求解能力，**MVP 阶段不引入第四套独立后端协议**。

```mermaid
flowchart TD
    subgraph Frontend["Vouch 语言前端（轻量、同源 .vch）"]
        DEC["specs/decisions/DEC-*.vch\n人类业务裁决"]
        SPEC["specs/*_laws.vch & model.vch\n独立性质 + 可执行参考模型"]
        SRC["src/*.vch\n工程实现（可选：首轮评审前可为空）"]
        WIT["verify/witnesses/*.vch\n全分支极简 Checker"]
        FE["Parser + Type/MVS Checker\n+ Effect & Dependency Enforcer"]
        DEC --> FE
        SPEC --> FE
        SRC --> FE
        WIT --> FE
    end

    SIR["窄腰：Vouch SIR (.vsir)\n纯 SSA 值流 + SpecExpr + Property Obligation 图 + Decisions"]
    FE --> SIR

    subgraph Codegen["宿主生态集成（MVP 不自建汇编后端）"]
        CG["Codegen Backend\n转译 Rust / WASM / C ABI"]
        SIR --> CG
    end

    subgraph Orchestrator["正确性编排器与 Spec Explorer"]
        EXP["Spec Explorer 入口\nprobe（歧义/无解）/ diff --semantic（行为变更）"]
        ORCH["Orchestrator\n引擎联动 / 按性质聚合 Trust Ledger"]
        SIR --> EXP
        EXP --> ORCH
        SIR --> ORCH

        E1["引擎 1：Falsifier（矛）\n裁决重放 + 有界枚举 + Fuzz + 有界符号执行 + Shrinking"]
        E2["引擎 2：Witness Runtime（护甲）\n全分支校验壳 + 状态未验不提交 + Fallback"]
        E3P["引擎 3a：Prover Producer（不受信）\nSMT 求解器 / AI Proof Agent -> .vpf"]
        E3K["引擎 3b：Minimal Kernel（终极裁判）\n<3k 行独立小核 + --no-cache 无糖打印"]

        ORCH <-->|"歧义探测 / 语义 Diff / 矛喂盾 / 盾喂矛"| E1
        ORCH <-->|"生成 Checker 全分支可靠性义务"| E2
        ORCH <-->|"下发 Open Goals"| E3P
        E3P -->|"产出 Proof Certificate"| E3K
        E3K -->|"Verdict + 脱糖命题"| ORCH
    end

    E2 -.->|"注入运行期零信任校验壳"| CG
```

### 2.2 工程目录布局与单向依赖铁律

```text
clearing-core/
├── vouch.toml                       # 引擎预算、按性质发布门禁、白名单外部假设
├── specs/                           # 【首次评审核心区：无 src/ 即可完整运行与审查】
│   ├── decisions/
│   │   ├── DEC-001.vch              # 裁决：同批次入账能否用于本批次支出
│   │   └── DEC-002.vch              # 裁决：零余额循环债务能否互相抵消
│   ├── settlement_laws.vch          # 独立业务性质：守恒、必须成功条件、顺序无关、失败回滚
│   └── settlement.vch               # 可执行参考模型 v1（覆盖非法输入与边界条件）
├── src/                             # 【第二次评审接入：高性能工程实现】
│   ├── settlement_fast.vch          # 单次遍历净额结算 / 复杂批处理实现
│   └── fee_policy.vch               # 频繁变更的阶梯费率规则
└── verify/                          # 【正确性资产区：与 src 物理隔离】
    ├── witnesses/
    │   └── settlement_check.vch     # 覆盖 Commit 与 Reject 全分支的极简 O(N) Checker
    ├── proofs/
    │   ├── settlement.inv.vpf       # 循环不变量 / 终止度量（实现 Given 接口）
    │   └── settlement.proof.vpf     # 静态证明答卷（实现 Needs 结构体）
    └── corpus/
        └── settlement.vcases.json   # 机器自动搜出的最小反例回归集
```

> [!IMPORTANT]
> **编译器强制执行的 3 条单向依赖铁律**：
> 1. `specs/` **禁止** import `src/` 或 `verify/`（防“拿错误实现当标准”、防证明反向污染规约）。
> 2. `src/` **禁止** import `verify/proofs/`（保证业务代码与静态证明彻底解耦）。
> 3. `verify/proofs/` **禁止**留洞或私自声明 `axiom`；任何外部假设或 FFI 契约必须在 `vouch.toml` 显式列出，并在 `vouch audit` 信任账本中按受影响的性质逐条高亮。

---

## 3. 核心问题一：Spec-First 语法、MVS 与修正后的清结算全景示例

### 3.1 语言设计的 4 项核心决策

1. **可变值语义（MVS）替代全套 Rust 借用检查器**
   - 所有数据结构逻辑上均为值类型，禁止共享可变别名；原地修改必须使用独占 `inout` 参数（底层编译器照常优化为原地指针修改）。
   - 因为无别名，每个 `inout x` 在契约与 IR 中天然对应 `old(x)` 与 `x` 两个纯值，**免去生命周期标注 `'a` 与分离逻辑**，大幅降低编译器和三引擎复杂度。
2. **默认确定性契约 + 显式可观察投影（`obs`）与非确定性豁免**
   - 默认情况下，契约被视为要求**可观察行为唯一确定**（`@deterministic`），从而让 `vouch probe` 在无实现阶段自动抓出“同时允许成功和拒绝”等业务歧义。
   - 若某接口有意允许多个合法解（例如“输出任意一种合法轧差方案”），必须显式声明 `@nondet(obs = ...)`，并指定调用方可观察投影 `obs`（自动屏蔽内部 Witness、哈希表迭代顺序等不可观察细节，避免误报噪音）。
3. **非法输入显式建模，禁止用 `requires` 掩盖接口拒绝义务**
   - `requires` 只用于表达真正由上游保证的不变量（例如内部账本初始非负）；对外部可能传入的非法金额、自转、未知账户，**必须纳入模型显式返回 `Reject`**，否则实现就没有义务拒绝它们。
4. **全分支 Witness 规则（防“永远拒绝”绕过运行期校验）**
   - 凡是允许返回多种可观察分支（如 `Commit` / `Reject`）的函数，其 `@verify(witness = C)` 中的 Checker `C` **必须覆盖全部可观察分支**（不仅校验 `Commit` 的正确性，也必须校验 `Reject` 确实持有合法拒因凭证），或者将“是否提交的判定”保留在已证明核心内、仅对候选构造方案使用 Witness。
   - 运行时检验壳严格执行 **“未验证通过绝不提交状态”**；若检验失败，则在原始输入 `old(state)` 上执行满足同一规约的安全 `fallback`。

### 3.2 清结算全景示例（按真实研发顺序展开）

#### 阶段 1：首次评审（此时尚无 `src/`）——裁决、性质与可执行参考模型

**(1) `specs/decisions/DEC-001.vch` & `DEC-002.vch`（人类业务裁决）**
```rust
// DEC-001: 同批次入账能否用于本批次后续支出？
// 业务裁决（2026-12-30，清结算负责人批准，适用于 settlement@v1）：
// 批准 Commit —— 本批次按最终净额结算，不要求按输入顺序逐笔具备中间余额。
decision DEC_001 for settlement@v1 {
    input: (
        Ledger { 1: 1, 2: 0, 3: 0 },
        [ Transfer { from: 2, to: 3, amount: 1 },
          Transfer { from: 1, to: 2, amount: 1 } ],
    ),
    expect: Outcome::Commit(Ledger { 1: 0, 2: 0, 3: 1 }),
}

// DEC-002: 两个零余额账户互转（循环债务）能否相抵？
// 业务裁决（2026-12-30，清结算负责人批准，适用于 settlement@v1）：
// 批准 Commit —— 允许循环债务在批次内净额抵消。
decision DEC_002 for settlement@v1 {
    input: (
        Ledger { 1: 0, 2: 0 },
        [ Transfer { from: 1, to: 2, amount: 1 },
          Transfer { from: 2, to: 1, amount: 1 } ],
    ),
    expect: Outcome::Commit(Ledger { 1: 0, 2: 0 }),
}
```

**(2) `specs/settlement.vch`（可执行参考模型 v1：明确可观察结果与所有非法输入）**
```rust
pub struct Transfer { from: u64, to: u64, amount: Int }
pub type Ledger = Map<u64, Int>
pub enum Outcome { Commit(Ledger), Reject }

pub pure fn total_balance(l: Ledger) -> Int { l.values().sum() }
pub pure fn all_non_negative(l: Ledger) -> bool { forall (_, b) in l: b >= 0 }

pub pure fn net_delta(txs: List<Transfer>, acct: u64) -> Int {
    txs.filter(|t| t.to == acct).map(|t| t.amount).sum()
      - txs.filter(|t| t.from == acct).map(|t| t.amount).sum()
}

pub pure fn tx_well_formed(before: Ledger, t: Transfer) -> bool {
    t.amount > 0 && t.from != t.to && before.contains(t.from) && before.contains(t.to)
}

// 可执行参考模型 v1：对所有输入（含非法交易）给出唯一可观察结果
@deterministic
pub pure fn settle_spec(before: Ledger, txs: List<Transfer>) -> Outcome
    requires all_non_negative(before)
{
    for t in txs {
        if !tx_well_formed(before, t) {
            return Outcome::Reject;
        }
    }
    let after = before.map_values(|id, bal| bal + net_delta(txs, id));
    if all_non_negative(after) { Outcome::Commit(after) } else { Outcome::Reject }
}
```

**(3) `specs/settlement_laws.vch`（独立于模型写出的核心业务性质）**
```rust
use specs::settlement::{Ledger, Transfer, Outcome, settle_spec, total_balance, all_non_negative, net_delta, tx_well_formed};

// 性质 1：资金守恒（所有成功提交不改变总余额）
law conservation(before: Ledger, txs: List<Transfer>)
    requires all_non_negative(before)
{
    match settle_spec(before, txs) {
        Outcome::Commit(after) => total_balance(after) == total_balance(before),
        Outcome::Reject => true,
    }
}

// 性质 2：必须成功条件（防止“永远拒绝”！）
law must_commit_when_valid_and_solvent(before: Ledger, txs: List<Transfer>)
    requires all_non_negative(before)
    requires forall t in txs: tx_well_formed(before, t)
    requires forall (id, bal) in before: bal + net_delta(txs, id) >= 0
{
    matches!(settle_spec(before, txs), Outcome::Commit(_))
}

// 性质 3：交易顺序无关（排列不变性）
law order_independent(before: Ledger, xs: List<Transfer>, ys: List<Transfer>)
    requires all_non_negative(before) && is_permutation(xs, ys)
{
    settle_spec(before, xs) == settle_spec(before, ys)
}
```

#### 阶段 2：第二次评审——接入工程实现与全分支运行时 Witness

**(4) `src/settlement_fast.vch`（接入 `inout` 实现，精确绑定返回值与可见状态）**
```rust
use specs::settlement::{Ledger, Transfer, Outcome, settle_spec, all_non_negative};
use verify::witnesses::settlement_check::{SettleWitness, check_settle_outcome};

pub enum SettleErr { InvalidTx, InsufficientNetFunds }

// 编译器对 inout 实现自动生成的对齐义务：
//   settle_spec(old(ledger), txs) == Commit(next)  ==>  res == Ok(()) && ledger == next
//   settle_spec(old(ledger), txs) == Reject        ==>  res == Err(_) && ledger == old(ledger)
// 注意：由于使用了全分支 Witness Checker，实现既不能算错余额，也不能偷偷永远返回 Err！
@verify(
    witness  = check_settle_outcome,
    fallback = settle_reference_impl,
    properties = {
        conservation:    Proved,
        rollback_on_err: Proved,
        matches_model:   RuntimeChecked,
    }
)
pub fn settle_batch(inout ledger: Ledger, txs: List<Transfer>) -> (Result<(), SettleErr>, SettleWitness)
    requires all_non_negative(ledger)
    ensures |(res, _)| match settle_spec(old(ledger), txs) {
        Outcome::Commit(next) => res == Ok(()) && ledger == next,
        Outcome::Reject       => matches!(res, Err(_)) && ledger == old(ledger),
    }
{
    // ... 单次遍历 / 并行哈希聚合等高性能实现；
    // 返回时顺带给出 SettleWitness：
    //   - Commit 分支：净变动表 deltas
    //   - Reject 分支：具体违规交易下标 InvalidTxAt(idx) 或净余额为负的账户 NegativeAcct(id)
}
```

**(5) `verify/witnesses/settlement_check.vch`（覆盖 Commit 与 Reject 全分支的极简 Checker）**
```rust
use specs::settlement::{Ledger, Transfer, Outcome, settle_spec, tx_well_formed, all_non_negative};

pub enum SettleWitness {
    CommitDeltas(Map<u64, Int>),
    RejectInvalidTx { index: usize },
    RejectNegativeAcct { acct: u64 },
}

// 只静态证明这个极简 O(N) Checker！
// 同时覆盖 Ok 与 Err 两条可见分支，彻底堵死“永远拒绝”绕过漏洞。
@verify(prove)
pub pure fn check_settle_outcome(
    before: Ledger,
    txs: List<Transfer>,
    after: Ledger,
    res: Result<(), SettleErr>,
    w: SettleWitness,
) -> bool
    requires all_non_negative(before)
    ensures |ok| ok ==> match settle_spec(before, txs) {
        Outcome::Commit(next) => res == Ok(()) && after == next,
        Outcome::Reject       => matches!(res, Err(_)) && after == before,
    }
{
    match (res, w) {
        (Ok(()), SettleWitness::CommitDeltas(deltas)) => {
            // 一次线性扫描确认所有交易合法、deltas 与 txs 一致、且 after == before + deltas 非负
            verify_all_txs_and_deltas(before, txs, deltas, after)
        }
        (Err(_), SettleWitness::RejectInvalidTx { index }) => {
            after == before && index < txs.len() && !tx_well_formed(before, txs[index])
        }
        (Err(_), SettleWitness::RejectNegativeAcct { acct }) => {
            after == before && before.contains(acct)
                && before.get(acct) + linear_net_delta(txs, acct) < 0
        }
        _ => false,
    }
}
```

> [!NOTE]
> **未验证不提交原则**：在运行时，编译器为 `settle_batch` 生成的零信任包装壳绝不会让未验证的 `fast` 实现直接污染外部真实账本；实现先在隔离副本/暂存变更集上产出 `(candidate_after, res, witness)`，经 `check_settle_outcome` 返回 `true` 后才原子提交到 `inout ledger`，否则丢弃暂存态并在 `old(ledger)` 上执行 `fallback`。

---

## 4. 核心问题二：窄腰 `Vouch SIR` 与按性质组织的信任账本

### 4.1 `Vouch SIR`（`.vsir`）核心数据结构 Schema

`Vouch SIR` 作为唯一中间表示，同时承载 **Spec Explorer 查询（无实现可用）**、**代码生成** 与 **三引擎验证**：

```rust
/// 模块级 IR：唯一单一事实源（确定性 CBOR + 可读文本 dump）
pub struct SirModule {
    pub module_id: String,
    pub spec_version: Option<String>,     // 如 "settlement@v1"，用于语义 Diff 与裁决绑定
    pub content_hash: [u8; 32],           // 内容寻址哈希，防止缓存错配
    pub types: Vec<SirTypeDef>,           // 值类型（Struct / Enum / Int / List / Map）
    pub decisions: Vec<DecisionCase>,     // 人类业务裁决（DEC-*），一等公民
    pub laws: Vec<SirLaw>,                // 独立业务性质
    pub functions: Vec<SirFunction>,      // 可执行参考模型 & 工程实现
    pub obligations: Vec<Obligation>,     // 编译器切出的全部性质验证义务
}

pub struct DecisionCase {
    pub id: String,                       // 如 "DEC-001"
    pub spec_version: String,             // 如 "settlement@v1"
    pub target: SymbolId,
    pub input: Vec<ConstVal>,
    pub expected_obs: ConstVal,
    pub rationale: String,
}

pub struct SirFunction {
    pub sym: SymbolId,
    pub role: FnRole,                     // SpecModel | Impl | WitnessChecker | Fallback
    pub is_pure: bool,
    pub determinism: DeterminismMode,     // Deterministic { obs } | Nondet { obs }
    pub params: Vec<SirParam>,            // MVS `inout` 已拆为 (in_var, out_slot)
    pub ret_ty: TypeId,
    pub requires: Vec<NamedSpec>,
    pub ensures: Vec<NamedSpec>,
    pub cfg: Option<SsaCfg>,              // Spec-only 契约可为 None（无实现阶段照样可 probe！）
    pub calls: Vec<CallEdge>,             // 静态调用图，用于按性质追踪依赖
}

/// 统一规约表达式：支持解释求值（枚举/Fuzz）、SMT 编码与极简内核检查
pub enum SpecExpr {
    Var(SsaVal),
    LitInt(BigInt), LitBool(bool),
    BinOp(Op, Box<SpecExpr>, Box<SpecExpr>),
    CallPure(SymbolId, Vec<SpecExpr>),    // 默认 opaque，显式展开
    Ite(Box<SpecExpr>, Box<SpecExpr>, Box<SpecExpr>),
    MapGet(Box<SpecExpr>, Box<SpecExpr>),
    Forall { binder: (VarId, TypeId), domain: Option<Box<SpecExpr>>, body: Box<SpecExpr> },
    Exists { binder: (VarId, TypeId), domain: Option<Box<SpecExpr>>, body: Box<SpecExpr> },
}

/// 按性质索引的原子验证义务（Spec Explorer 与三引擎共用）
pub struct Obligation {
    pub id: ObligationId,                 // 如 "settlement::settle_batch::prop#conservation::ret_ok"
    pub property: PropertyId,             // 归属的业务性质（用于按性质聚合 Trust Ledger）
    pub kind: ObligationKind,             // SpecAmbiguity | SpecInfeasibility | SemanticDiff
                                          // | Law | Ensures | CalleeRequires | LoopInit
                                          // | LoopPreserved | WitnessAllBranches | UncheckedOp
    pub span: SourceSpan,
    pub free_vars: Vec<(VarId, TypeId)>,
    pub known: Vec<NamedFact>,
    pub goal: SpecExpr,
}
```

### 4.2 诚实的正交证据体系与“按性质组织的信任账本”

彻底抛弃“一个函数压成一个最低评级”的粗糙做法，并严格纠正术语：**`Falsified` 仅用于已找到反例的性质**。每条 `(目标, 性质)` 独立记录精确的证据状态与适用边界：

```rust
pub enum Evidence {
    Proved { cert_hash: [u8; 32], assumptions: Vec<String> },
    RuntimeChecked { checker: SymbolId, checker_proved: bool, non_bypassable: bool },
    BoundedVerified { domain: String, inputs_checked: u64 },
    Tested { samples: u64, budget_ms: u64, decisions_replayed: usize },
    Falsified { minimal_counterexample: Counterexample, flipped_decisions: Vec<String> },
    Unknown { reason: UnknownReason },    // Timeout | NoTerminationProof | ReachabilityUnknown | Unchecked
}
```

#### `vouch audit` 信任账本输出示例（`clearing-core::settle_batch`）

| 性质（Property） | 证据等级 | 精确适用范围与依赖假设 | 发布门禁（`vouch.toml`） |
|---|---|---|---|
| `decisions::DEC-001, DEC-002` | `Tested`（全量重放） | 2 条已批准业务裁决全部通过 | 必须 PASS |
| `law::conservation`（资金守恒） | `Proved` | `settle_spec` 全部 `Commit` 路径；依赖 `Int` 算术公理 | 必须 `Proved` ✅ |
| `impl::matches_model`（余额与提交判定） | `RuntimeChecked` | 每次返回经已 `Proved` 的 `check_settle_outcome` 校验（含 `Commit` 与 `Reject` 分支），调用不可绕过 | 至少 `RuntimeChecked` ✅ |
| `law::must_commit_when_valid`（不错误拒绝） | `Proved` | 通过 `check_settle_outcome` 的 `Reject` 分支可靠性定理覆盖 | 至少 `BoundedVerified` ✅ |
| `impl::rollback_on_err`（失败回滚） | `Proved` | 所有正常错误返回；依赖包装壳“未验不提交”协议 | 必须 `Proved` ✅ |
| `runtime::terminates_within_budget`（资源内返回） | `Unknown` | 尚无终止性与栈/堆资源上界证明（已通过 `corpus` 实跑冒烟） | 显式标注（警示） ⚠️ |

---

## 5. 核心问题三：三大生命周期闭环与引擎协同

Vouch 不再只关注“写完代码后去证明它”，而是把正确性引擎嵌入软件生命周期的 **3 个完整闭环**：

### 5.1 闭环 A：无实现阶段的 Spec 探索（第一次评审）

在 AI 写出第一行 `src/` 之前，Spec Explorer 直接在 SIR 上驱动两类确定性查询：

1. **单规约歧义探针（`vouch probe`）**：
   - **歧义检测**（针对默认 `@deterministic` 接口）：
     $$P(x) \land R(x, y_1) \land R(x, y_2) \land \mathrm{obs}(y_1) \neq \mathrm{obs}(y_2)$$
     若找到解，立即并排展示 `(x, obs(y₁), obs(y₂))`（例如对漏写成功条件的 `apply_transfer`，直接甩出 `A=1, B=0, A→B 1` 同时允许 `Ok((0,1))` 与 `Err((1,0))`），请人类决定是否收紧契约或显式标记 `@nondet`。
   - **可行性检测（防空真/矛盾契约）**：
     - 检查前置条件是否自相矛盾（`SAT(P(x))`）；
     - 检查是否存在合法输入没有任何允许输出（`SAT(P(x) ∧ ∀y. ¬R(x, y))`），避免把矛盾契约误判成“唯一解”。
2. **多候选规则区分（`vouch clarify` = AI 起草候选模型 + `vouch diff --semantic`）**：
   - 面对模糊需求，AI 起草多个候选模型（如 `in_order`、`reorderable`、`final_netting`），调用确定性的 `vouch diff --semantic` 找出最小区分输入（即 `DEC-001` 与 `DEC-002`）。
   - 业务负责人批准后，裁决写入 `specs/decisions/DEC-*.vch`，参考模型自动跑完裁决重放与独立 `laws` 检验，首次评审闭环完成。

### 5.2 闭环 B：实现验证与“矛 ↔ 盾”双向联动（第二次评审）

```mermaid
sequenceDiagram
    participant Dev as 开发者 / AI Agent
    participant Orch as 编排器 (Orchestrator)
    participant Fal as 引擎1: Falsifier (矛)
    participant Prv as 引擎3a: Prover Producer
    participant Krn as 引擎3b: Minimal Kernel (盾)

    Dev->>Orch: 接入 / 修改 src/*.vch

    Note over Orch,Fal: 联动 1：矛喂盾（Falsify-First Gate）
    Orch->>Fal: 重放 DEC-* + corpus/ + 对拍 Model vs Impl（Fuzz/有界枚举+Shrinking）
    alt 抓到行为偏差
        Fal-->>Dev: 标记 Falsified，返回最小复现输入（如 DEC-002）并固化至 corpus/
    else 未发现偏差
        Orch->>Prv: 仅对要求 Proved 的性质下发 Obligation 列表
        alt 证明成功
            Prv->>Krn: 提交 Proof Certificate（Alethe / Core Term）
            Krn-->>Orch: 独立小核验收通过 -> 该性质记为 Proved
        else 局部子目标 G 卡住或超时
            Note over Orch,Fal: 联动 2：盾喂矛（Goal-Directed Counterexample）
            Prv-->>Orch: 返回局部切片 G = (free_vars, known, goal)
            Orch->>Fal: 定向求解 SAT(known ∧ ¬goal) + Model Minimizer
            Fal-->>Orch: 返回最小局部反例（或记录有界内无反例）
            Orch-->>Dev: 诚实分流诊断（绝不过度断言）
        end
    end
```

#### “盾喂矛”局部反例的诚实分流规则（修正 v1 过度断言）

当静态证明卡在局部子目标 `G = (free_vars, known, goal)`（例如循环不变量保持性）时，Falsifier 绕过函数入口直接对 `known ∧ ¬goal` 做有界求解 + 字典序 Model Minimizer（先缩减集合长度，再缩减数值绝对值之和），然后按严格语义分流：

| 分流情形 | 判定条件 | 诚实诊断结论与去向 |
|---|---|---|
| **① 入口可复现偏差** | 最小局部反例可从函数入口重放，并真实破坏顶层 `ensures` / `model` | 🔴 **`Falsified`（真实实现或契约缺陷）**：交给实现修复，并写入 `verify/corpus/` |
| **② 局部反例，入口未复现** | 满足局部 `known ∧ ¬goal`，但经入口搜索在预算内未复现（或已被证明入口不可达） | 🟡 **不变量/子契约可能过弱（`ReachabilityUnknown` 或 `Unreachable`）**：展示逃逸的最小局部状态（例如 `i = -1`），提示补强不变量或子函数 `ensures`，**明确标出可达性是否已证实** |
| **③ 有界内无局部反例** | 在给定有界域内 `known ∧ ¬goal` 无解 | 🔵 **`BoundedVerified(bound)`（注意：不等同于“命题为真”！）**：诚实报告已排除的搜索边界，建议补充归纳引理、放宽证明预算或交由 AI Proof Agent 填写 `.vpf` |

### 5.3 闭环 C：需求变更的行为级 Diff 审查（`vouch diff --semantic v1 v2`）

当业务需求变更（例如新增规则“不得使用本批次入账资金”，即任一账户总出账不得超过期初余额，形成 `settlement@v2`）：
1. **三类可观察行为搜索**：引擎自动并行搜索三类差异输入：
   - `Commit → Reject`（原本成功、现在被拒绝）
   - `Reject → Commit`（原本拒绝、现在被放行）
   - `Commit → Commit'`（两版均成功、但可观察状态不同）
2. **历史人类裁决影响分析**：自动在 `v2` 上重放全部 `specs/decisions/DEC-*.vch`，直接报告 **“本次变更翻转了 `DEC-001` 与 `DEC-002`”**，强制要求业务负责人确认并产生带版本链的新裁决（保留旧版本历史记录，不静默覆盖）。
3. **增量联动回归**：裁决批准后，编排器沿 SIR 依赖图精确标记所有受影响的实现、Witness Checker、Fallback 与静态证明为待重验状态。

---

## 6. MVP 落地路线（垂直打穿优先）与安全红线

### 6.1 调整后的 4 里程碑路线：先让 Spec Explorer 惊艳亮相

吸取 Review §5 的关键建议，**不再先花 6 周写底层编译器和重型证明器**，而是第 1–2 周就垂直打通能给业务方直接演示 `DEC-002` 的完整 Spec-First 闭环，再逐层叠加工程能力：

| 里程碑 | 周期 | 核心交付物 | 硬核验收标准 |
|---|---|---|---|
| **M0：Spec Explorer 垂直打穿** | Week 1–2 | 极简 `.vch` 纯函数子集解析 → `SirModule` → 有限域有界枚举 & SMT 求解后端 → `vouch probe` + `vouch diff --semantic` + `decisions/` 重放 + 按性质 Trust Ledger | **端到端演示清结算 5 步**：① 无 `src/` 报出 `A→B 1` 双解歧义；② 用 `DEC-001`/`DEC-002` 区分 3 种规则；③ 审 `settle_spec` 与 `Laws` 输出分性质账本；④ 故意接错的逐笔实现被 `DEC-002` 秒抓，换净额实现通过；⑤ `v1`→`v2` 语义 Diff 标出翻转裁决 |
| **M1：工程实现层 + MVS + 宿主转译** | Week 3–4 | MVS `inout` 别名检查与 SSA 降级、覆盖引导 Fuzz + 结构化 Shrinking、`verify/corpus/`、SIR 转译安全 Rust / WASM crate | 能将 `clearing-core` 编译为可被外部 Rust/WASM 项目直接调用的库，并完整校验 `inout` 成功状态与失败回滚 |
| **M2：护甲（Witness）+ 盾（小核证明）** | Week 5–6 | `@verify(witness)` 全分支零信任包装壳（未验不提交 + Fallback）；SIR `Obligations` 导出 → cvc5 生成 Alethe Proof → Carcara / `<3k` 行独立小核无缓存重验 | `check_settle_outcome` 的 `Commit` 与 `Reject` 全分支可靠性获得 `Proved`，复杂 `settle_batch` 获得 `RuntimeChecked` 且可演示注入 Bug 自动切入 Fallback |
| **M3：深度协同与 Agent 工作流** | Week 7–8 | “盾喂矛”局部反例定向求解与 Model Minimizer、按性质发布门禁（`vouch.toml`）、上层 `vouch clarify` Agent Skill 与审计报告 | 故意删掉循环不变量中的 `i >= 0` 时，能在 1 秒内自动给出最小局部逃逸状态并精准归类 |

### 6.2 必须写进架构铁律的 5 条安全红线（吸收 Rattle 红队教训）

> [!CAUTION]
> 1. **Cache 绝不进入 TCB**：日常开发可用增量缓存与 `vouch.certs.lock` 加速，但 `vouch audit --no-cache` 必须抛弃一切缓存，从原始 `.vch` + `.vpf` 经由独立小核全量重验。
> 2. **强制脱糖命题打印（Anti-Elaborator-Bug）**：小核验完后必须提供 `vouch audit --show <property>`，以无糖标准形式打印核心命题，防止前端优先级/名称解析/宏把你想证的定理 $P$ 悄悄偷换成 $Q$。
> 3. **Checker 强制开启整数溢出检查**：SIR 解释器、枚举器与独立小核的构建配置永久锁死 `overflow-checks = true`，彻底杜绝 Lean 与 AnTT 都中招的“32 位计数器溢出证出 `⊥`”。
> 4. **资源与终止性绝不假装已证**：凡未做终止性与栈/堆资源界证明的函数，Trust Ledger 必须显式标为 `Unknown`，并结合 `decisions/` 与 `corpus/` 实跑确认核心路径能正常返回，杜绝“爆栈即空真”。
> 5. **Trust Ledger 严禁静默降级或掩盖假设**：任何外部 FFI 契约、公理白名单、有界搜索上限、求解超时或 Witness 校验跳过，必须逐条挂在受影响的业务性质下并在 CI 门禁中显式暴露。
