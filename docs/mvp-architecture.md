# Vouch 语言与多引擎正确性系统 — MVP 架构设计

> **定位**：面向工程落地的轻量化“高保证核心模块语言（Verified Core Language）”。
> 吸收 Anthropic Rattle 的核心解耦哲学（非交互、代码与证明物理分离、不信任生产者的小核验货、可执行参考实现当 Spec），但剥离其重型系统级复杂度，转而采用 **同源可执行 Spec + 可变值语义（MVS）+ 统一窄腰 IR + 三引擎（矛/护甲/盾）联动** 架构。

---

## 1. 命名与文件规范

### 1.1 语言命名：**Vouch**
- **含义**：英文 *vouch* 意为“担保、佐证、出具凭证”（*vouch for correctness*）。
- **核心隐喻**：不同于 Lean（偏向数学推演）或 Rattle（偏向系统底层），**Vouch 的第一性原则是“分级背书”**——静态证明只是最高等级的担保方式，最小反例搜索（证伪）和运行时 Witness（单次凭证校验）同样是工程世界的一等公民。
- **CLI 语义极其自然**：
  - `vouch check`：日常秒级开发检查（类型 + 回归反例 + 快速证伪）
  - `vouch falsify`：深度运行最小反例搜索器与 Spec 体检
  - `vouch prove`：生成/增量更新静态证明与 `.vcert` 凭证
  - `vouch audit --no-cache`：零缓存独立重验 + 输出全仓库信任账本（Trust Ledger）

> [!TIP]
> **备选命名参考**：如果偏好更偏向“符契/核对”的意象，备选 **Tally**（`.tly`，古代符木劈两半核对真伪）或 **Keel**（`.keel`，船底龙骨，寓意只承托核心关键逻辑）。本文统一采用 **Vouch** 进行设计展开。

### 1.2 文件后缀与职责边界

| 后缀 | 角色 | 所在目录 | 维护者 / 审计者 | 核心约束 |
|---|---|---|---|---|
| `.vch` | **主源码与同源规约** | `src/`、`specs/`、`verify/witnesses/` | 人类工程师 / AI 共写；**人类重点审 `specs/` 与 `witnesses/`** | 源码和 Spec **共用同一门语言**（Spec 为其 `pure` 子集），彻底消除双语言割裂与 `twin` 冗余 |
| `.vpf` | **静态证明答卷**（Vouch Proof File） | `verify/proofs/` | 主要由 **AI Agent / 自动化求解器** 生成 | 人类**无需阅读**；只负责填充编译器生成的证明义务接口，严禁留洞或私加公理 |
| `.vsir` | **窄腰中间表示**（Spec-Annotated IR） | `target/sir/`（构建产物） | 编译器生成 | 唯一单一事实源，同时喂给代码生成与三大正确性引擎 |
| `.vcases.json` | **最小反例回归集** | `verify/corpus/` | 最小反例引擎自动产出，提交进 Git | 固化历史发现的所有最小反例，防止回归 |
| `vouch.certs.lock` | **离线证明凭证锁文件** | 仓库根目录 | 静态证明引擎固化 | 类似 `Cargo.lock`，锁定已验凭证；CI `audit` 模式支持 `--no-cache` 抛弃它从头重验 |

---

## 2. 总体架构与仓库布局

### 2.1 系统架构总览：语言核心与正确性引擎彻底解耦

遵循 **“轻量语言前端 + 稳定窄腰 IR + 可插拔三引擎后端”** 的架构。三大引擎通过统一的 **VSP（Verification Service Protocol，基于 JSON-RPC/IPC）** 与编排器通信，既可独立运行，又能在编排器调度下互相喂料。

```mermaid
flowchart TD
    subgraph Frontend["Vouch 语言前端（轻量、秒级编译）"]
        SRC["src/*.vch\n工程实现 + 契约签名"]
        SPEC["specs/*.vch\n纯函数规约 / 参考实现"]
        WIT["verify/witnesses/*.vch\n极简运行时 Checker"]
        FE["Parser + Type/MVS Checker\n+ Effect & Trust Grader"]
        SRC --> FE
        SPEC --> FE
        WIT --> FE
    end

    SIR["窄腰：Vouch SIR (.vsir)\n纯 SSA 值流 + SpecExpr + Obligation 图 + Trust 依赖"]
    FE --> SIR

    subgraph Codegen["宿主生态集成（MVP 不自建汇编后端）"]
        CG["Codegen Backend\n转译 Rust / WASM / C ABI"]
        SIR --> CG
    end

    subgraph Orchestrator["正确性引擎编排器（VSP 协议）"]
        ORCH["Orchestrator\n调度策略 / 引擎联动 / 信任账本生成"]
        SIR --> ORCH

        E1["引擎 1：Falsifier（矛）\nCorpus + Fuzz + 有界符号执行 + Shrinking"]
        E2["引擎 2：Witness Runtime（护甲）\n自动插桩校验 + Fallback 强制兜底"]
        E3P["引擎 3a：Prover Producer（不受信）\nSMT 求解器 / AI Proof Agent -> .vpf"]
        E3K["引擎 3b：Minimal Kernel（终极裁判）\n<3k 行独立小核 + --no-cache 无糖打印"]

        ORCH <-->|"矛喂盾 / 盾喂矛 / Spec 体检"| E1
        ORCH <-->|"自动生成 Checker 静态证明义务"| E2
        ORCH <-->|"下发 Open Goals"| E3P
        E3P -->|"产出 Proof Certificate"| E3K
        E3K -->|"Verdict + 脱糖命题"| ORCH
    end

    E2 -.->|"注入运行期校验壳"| CG
```

### 2.2 工程目录布局与单向依赖铁律

```text
clearing-core/
├── vouch.toml                    # 引擎预算、各模块默认 @verify 策略、信任红线配置
├── src/                          # 【工程实现】干净业务逻辑 + 简洁契约（可 --unverified 秒跑）
│   ├── ledger.vch                # @verify(prove)   — 账本核心状态转移
│   ├── netting.vch               # @verify(witness) — 高性能多边轧差净额算法
│   └── fee_policy.vch            # @verify(falsify) — 频繁变更的阶梯费率规则
├── specs/                        # 【人类审计区】纯函数规约与极简参考模型
│   ├── ledger_spec.vch           # 守恒定律、非负不变量
│   └── netting_ref.vch           # 20 行极简参考实现（禁止依赖 src/ 或 verify/）
└── verify/                       # 【正确性资产区】与 src 物理隔离
    ├── witnesses/
    │   └── netting_check.vch     # @verify(prove) 极简 O(N) 校验器，兜住复杂轧差算法
    ├── proofs/
    │   ├── ledger.inv.vpf        # 循环不变量 / 终止度量（实现编译器生成的 Given 接口）
    │   └── ledger.proof.vpf      # 证明答卷（实现编译器生成的 Needs 结构体）
    └── corpus/
        └── fee_policy.vcases.json # 最小反例引擎固化的历史回归用例
```

> [!IMPORTANT]
> **编译器强制执行的 3 条依赖铁律**：
> 1. `specs/` **禁止** import `src/` 或 `verify/`（防“拿错实现当标准”、防证明污染规约）。
> 2. `src/` **禁止** import `verify/proofs/`（保证业务代码与静态证明彻底解耦）。
> 3. `verify/proofs/` **禁止**声明自定义 `axiom` 或留洞；若确需公理或外部 FFI 假设，必须在 `vouch.toml` 显式白名单声明，并永久印在 `vouch audit` 报告顶部。

---

## 3. 核心问题一：语言表层语法与 MVS（可变值语义）手感推演

### 3.1 为什么选 MVS（可变值语义）替代 Rust 全套借用检查器？

Rattle 能把内存和证明彻底分离，靠的是 Polonius 借用检查 + RustHornBelt 预言逻辑。对轻量化工程语言来说，实现这套系统的成本过高。

**Vouch 采用 Mutable Value Semantics（类似 Swift / Hylo）**：
- **核心规则**：所有数据结构（结构体、列表、Map）逻辑上均为**值类型**；彻底禁止“两个可变引用指向同一块内存（共享可变别名）”。
- **原地修改语法**：函数需要修改入参时，必须使用独占的 `inout` 参数（同一调用中禁止把同一变量传给两个 `inout` 或同时传给只读与 `inout` 参数）。底层编译器照常编译为指针原地就地修改（零拷贝开销）。
- **验证红利**：因为不存在可变别名，任何 `inout x` 在逻辑层面天然等价于纯函数状态变换 `old(x) -> x`。**不需要生命周期标注 `'a`，不需要分离逻辑，三个引擎处理 `inout` 的复杂度与纯函数完全相同！**

### 3.2 真实场景全景示例：清结算引擎（三档 `@verify` 协同）

下面的例子展示同一套语言、同一套 Spec 语法下，如何用 **3 档保证等级** 协作完成一个真实的金融清结算核心模块：

#### (1) `specs/ledger_spec.vch` — 同源纯函数规约（人类一眼可审、天生可执行）
```rust
// specs 目录下所有定义隐式为 pure（无副作用、确定性、支持数学大整数 Int）
pub struct Account { id: u64, balance: Int }
pub struct Transfer { from: u64, to: u64, amount: Int }
pub type Ledger = Map<u64, Int>

pub pure fn total_balance(l: Ledger) -> Int {
    l.values().sum()
}

pub pure fn all_non_negative(l: Ledger) -> bool {
    forall (_, bal) in l: bal >= 0
}

// 计算一组流水对某账户的净变动额（用于净额轧差等价性规约）
pub pure fn net_delta(txs: List<Transfer>, acct: u64) -> Int {
    txs.filter(|t| t.to == acct).map(|t| t.amount).sum()
      - txs.filter(|t| t.from == acct).map(|t| t.amount).sum()
}

// 净额轧差的数学规约：压缩后的流水对每个涉及账户的净变动与原流水严格一致
pub pure fn is_equivalent_netting(orig: List<Transfer>, netted: List<Transfer>) -> bool {
    let accts = orig.accounts().union(netted.accounts());
    forall a in accts: net_delta(orig, a) == net_delta(netted, a)
}
```

#### (2) `src/ledger.vch` — 档位 `@verify(prove)`（底座核心，静态全称证明）
```rust
use specs::ledger_spec::{Ledger, Transfer, total_balance, all_non_negative};

pub enum LedgerErr { InvalidAmount, InsufficientFunds, SameAccount }

// MVS: `inout ledger` 无别名，契约里直接用 `old(ledger)` 与 `ledger` 对比
@verify(prove)
pub fn apply_transfer(inout ledger: Ledger, tx: Transfer) -> Result<(), LedgerErr>
    requires all_non_negative(ledger)
    ensures  all_non_negative(ledger)
    ensures  total_balance(ledger) == total_balance(old(ledger))   // 守恒定律
    ensures |res| match res {
        Ok(()) =>
            tx.amount > 0 && tx.from != tx.to
            && ledger.get_or(tx.from, 0) == old(ledger).get_or(tx.from, 0) - tx.amount
            && ledger.get_or(tx.to, 0)   == old(ledger).get_or(tx.to, 0) + tx.amount,
        Err(_) => ledger == old(ledger),                           // 失败严格原子回滚
    }
{
    if tx.amount <= 0 { return Err(LedgerErr::InvalidAmount); }
    if tx.from == tx.to { return Err(LedgerErr::SameAccount); }

    let from_bal = ledger.get_or(tx.from, 0);
    if from_bal < tx.amount { return Err(LedgerErr::InsufficientFunds); }

    let to_bal = ledger.get_or(tx.to, 0);
    ledger.set(tx.from, from_bal - tx.amount);
    ledger.set(tx.to,   to_bal + tx.amount);
    Ok(())
}
```

#### (3) `verify/witnesses/netting_check.vch` + `src/netting.vch` — 档位 `@verify(witness)`（20 行静态证明兜住 5000 行复杂算法）
```rust
// --- verify/witnesses/netting_check.vch ---
// 极简的 O(N) Witness 校验器：只静态证明这 20 行！
use specs::ledger_spec::{Transfer, is_equivalent_netting, net_delta};

pub struct NettingWitness {
    // 复杂算法顺带吐出的辅助凭证：每个账户的预计算净头寸表
    positions: Map<u64, Int>,
}

@verify(prove)
pub pure fn check_netting(
    orig: List<Transfer>,
    netted: List<Transfer>,
    w: NettingWitness,
) -> bool
    // 关键定理（由编译器自动生成并交给引擎 3 静态证明）：
    // 只要 checker 返回 true，原规约必然数学成立！
    ensures |ok| ok ==> is_equivalent_netting(orig, netted)
{
    let mut calc_orig: Map<u64, Int> = Map::empty();
    for tx in orig {
        calc_orig.add_delta(tx.from, -tx.amount);
        calc_orig.add_delta(tx.to,    tx.amount);
    }
    let mut calc_net: Map<u64, Int> = Map::empty();
    for tx in netted {
        calc_net.add_delta(tx.from, -tx.amount);
        calc_net.add_delta(tx.to,    tx.amount);
    }
    calc_orig == w.positions && calc_net == w.positions
}
```

```rust
// --- src/netting.vch ---
use specs::ledger_spec::{Transfer, is_equivalent_netting};
use verify::witnesses::netting_check::{NettingWitness, check_netting};

// 复杂算法内部可用任意图缩环/启发式/并行优化，完全无需写静态证明！
// 编译器自动包一层零信任检验壳：
//   1. 调用 fast_netting 拿到 (netted, witness)
//   2. 运行已静态证明的 check_netting(orig, netted, witness)
//   3. 通过 -> 返回 Verified<List<Transfer>>；失败 -> 告警并无缝切换至 fallback
@verify(witness = check_netting, fallback = identity_netting)
pub fn fast_netting(orig: List<Transfer>) -> (List<Transfer>, NettingWitness)
    ensures |(netted, _)| is_equivalent_netting(orig, netted)
{
    // ... 5000 行复杂多边净额压缩算法（随时可重构，零证明维护负担）...
}

@verify(prove)
pub pure fn identity_netting(orig: List<Transfer>) -> List<Transfer>
    ensures |res| is_equivalent_netting(orig, res)
{
    orig // 兜底方案：不做压缩直接原样结算，trivially 满足等价性
}
```

#### (4) `src/fee_policy.vch` — 档位 `@verify(falsify)`（易变业务规则，秒级最小反例守护）
```rust
// 产品频繁调整的阶梯费率：不写静态证明，保存即在 <1s 内跑最小反例搜索 + 边界检查
@verify(falsify(budget_ms = 800, max_size = 64))
pub pure fn calc_fee(amount: Int, tier: u8, coupon: Int) -> Int
    requires amount >= 0 && coupon >= 0 && tier <= 3
    ensures |fee| fee >= 0 && fee <= amount
    // 关系型性质（可由 Falsifier 自动用双采样验证）：金额越大手续费不降
    ensures_monotonic(amount)
{
    let rate_bps = match tier { 0 => 30, 1 => 20, 2 => 10, _ => 5 };
    let raw = (amount * rate_bps) / 10000;
    max(0, raw - coupon)
}
```

> [!NOTE]
> **信任传播（Trust Grading）效果**：如果顶层 `settle_batch` 调用了 `apply_transfer (Proved)` + `fast_netting (WitnessChecked)` + `calc_fee (Falsified)`，编译器自动计算出 `settle_batch` 的综合信任评级为 `Falsified`，并在 `vouch audit` 里清晰列出每个子调用的担保等级与原因，绝不默默伪装成 `Proved`。

---

## 4. 核心问题二：窄腰设计 —— `Vouch SIR`（Spec-Annotated IR）

`Vouch SIR`（`.vsir`）是语言与所有后端解耦的核心枢纽。设计原则只有三条：
1. **纯 SSA 值流**：MVS 的 `inout` 参数在进入 SIR 前完全消除（SSA 化），IR 中**没有裸指针、没有内存别名**。
2. **一等契约表达式（`SpecExpr`）**：规约与实现共享同一套无副作用表达式 AST，既可直接解释执行（给 Falsifier），也可无损翻译为 SMT-LIB / 极简内核 Proof Term（给 Prover）。
3. **显式义务图（`ObligationGraph`）**：前端在降级到 SIR 时就确定性地切出所有检查点，保证三个引擎看到的是**完全一致的语义快照**。

### 4.1 SIR 核心数据结构 Schema（简化 Rust 定义）

```rust
/// 模块级 IR：唯一事实源（序列化为确定性 CBOR / 可读文本）
pub struct SirModule {
    pub module_id: String,
    pub content_hash: [u8; 32],        // 内容寻址哈希，防止缓存错配
    pub types: Vec<SirTypeDef>,        // 值类型（Struct / Enum / Int / List / Map）
    pub functions: Vec<SirFunction>,
    pub obligations: Vec<Obligation>,  // 编译器自动提取的所有证明/检验义务
}

pub struct SirFunction {
    pub sym: SymbolId,
    pub is_pure: bool,
    pub verify_mode: VerifyMode,       // Falsify | Witness { checker, fallback } | Prove
    pub params: Vec<SirParam>,         // `inout` 已拆为 (in_var, out_slot)
    pub ret_ty: TypeId,
    pub requires: Vec<NamedSpec>,      // 前置条件
    pub ensures: Vec<NamedSpec>,       // 后置条件（引用 `in_var` 即 old 值，引用 `out_slot` 即 new 值）
    pub cfg: SsaCfg,                   // 带块参数的纯 SSA 控制流图（无指针别名）
    pub calls: Vec<CallTrustEdge>,     // 静态调用图，用于计算 Trust Grade
}

/// 统一规约表达式：既可解释求值（Falsifier），又可逻辑编码（SMT / Kernel）
pub enum SpecExpr {
    Var(SsaVal),
    LitInt(BigInt), LitBool(bool),
    BinOp(Op, Box<SpecExpr>, Box<SpecExpr>),
    CallPure(SymbolId, Vec<SpecExpr>), // 仅允许调用 pure 函数（默认 opaque，显式展开）
    Ite(Box<SpecExpr>, Box<SpecExpr>, Box<SpecExpr>),
    MapGet(Box<SpecExpr>, Box<SpecExpr>),
    Forall { binder: (VarId, TypeId), domain: Option<Box<SpecExpr>>, body: Box<SpecExpr> },
    Exists { binder: (VarId, TypeId), domain: Option<Box<SpecExpr>>, body: Box<SpecExpr> },
}

/// 单个原子检查点（相当于 Rattle 的一个 `needs` 字段，但三引擎通用！）
pub struct Obligation {
    pub id: ObligationId,              // 稳定路径 ID，如 "ledger::apply_transfer::ret_ok::conservation"
    pub kind: ObligationKind,          // Ensures | CalleeRequires | LoopInit | LoopPreserved | WitnessSoundness | UncheckedOp
    pub func: SymbolId,
    pub span: SourceSpan,
    pub free_vars: Vec<(VarId, TypeId)>, // 该节点涉及的全部自由变量（直接用于反例采样！）
    pub known: Vec<NamedFact>,         // 到达该程序点前积累的所有路径条件、SSA 等式、被调函数 ensures、循环不变量
    pub goal: SpecExpr,                // 需要成立的目标命题
}
```

### 4.2 同一份 SIR 如何同时驱动四个后端？

| 下游消费方 | 读取 SIR 的哪些部分 | 产物 / 行为 |
|---|---|---|
| **Codegen（MVP 转译 Rust / WASM）** | `SirFunction.cfg` + `VerifyMode` | 忽略 `SpecExpr` 与 `Obligation`；对 `inout` 还原为 `&mut` 零拷贝修改；对 `@verify(witness)` 自动包裹 `if check(...) { Ok } else { alert(); fallback(...) }` |
| **引擎 1：Falsifier（矛）** | `SirFunction`（函数级测试）**或** 单个 `Obligation`（局部反例搜索） | 直接在 SIR 解释器/JIT 上运行类型引导采样 + 覆盖率变异 + 有界 SMT 求解 + 结构化 Shrinking |
| **引擎 2：Witness Runtime（护甲）** | `VerifyMode::Witness { checker, fallback }` | ① 指导 Codegen 生成运行期零信任检验壳；② 向 SIR 自动追加一条 `ObligationKind::WitnessSoundness`（`checker(x, y, w) ==> ensures(x, y)`）交给引擎 3 静态证明 |
| **引擎 3：Static Prover + Kernel（盾）** | `Obligation` 列表 + `verify/proofs/*.vpf` | ① 生成 `Given`（需填的循环不变量）与 `Needs`（需证明的义务接口）；② Producer（SMT/AI Agent）生成证明证书；③ Minimal Kernel 独立无缓存重验 |

---

## 5. 核心问题三：三引擎联动闭环（重点：“盾喂矛”机制）

把三个引擎拆开只是第一步；真正让体验碾压传统验证工具的，是**编排器（Orchestrator）驱动的三条联动回路**。

### 5.1 完整联动时序图

```mermaid
sequenceDiagram
    participant Dev as 开发者 / AI Agent
    participant Orch as 编排器 (VSP)
    participant Fal as 引擎1: Falsifier (矛)
    participant Prv as 引擎3a: Prover Producer
    participant Krn as 引擎3b: Minimal Kernel (盾)

    Dev->>Orch: 提交 .vch 变更（触发 verify）

    Note over Orch,Fal: 联动 1：Spec 体检（Vacuity Check）
    Orch->>Fal: 检查 SAT(requires) 与契约合理性
    Fal-->>Orch: 若 requires 恒假 -> 立即报错“空真规约”

    Note over Orch,Fal: 联动 2：矛喂盾（Falsify-First Gate）
    Orch->>Fal: 整函数快速证伪（Corpus 回归 + 1~2s Fuzz/Shrinking）
    alt 抓到真实反例
        Fal-->>Dev: 返回最小复现输入并写入 verify/corpus/（终止证明，省下 90% 算力）
    else 未找到反例
        Orch->>Prv: 下发 Obligation 列表（仅 @verify(prove) 函数）
        alt 证明成功
            Prv->>Krn: 提交 Proof Certificate（Alethe / Core Term）
            Krn-->>Orch: 独立小核验收通过 -> 写入 vouch.certs.lock
        else 某个子目标 G 超时或卡住（Open Goal）
            Note over Orch,Fal: 联动 3：盾喂矛（Goal-Directed Counterexample）
            Prv-->>Orch: 返回卡住的局部切片 G = (free_vars, known, goal)
            Orch->>Fal: 定向求解 SAT(known ∧ ¬goal) + Model Minimizer
            Fal-->>Orch: 返回“最小局部反例”或“有界内无反例”
            Orch-->>Dev: 自动诊断分流（见下方 3 类精准结论）
        end
    end
```

### 5.2 核心黑科技拆解：“盾喂矛”具体怎么落地？

在传统工具（Lean / Dafny / Rattle）里，卡在一个 `Open Goal` 上是最折磨人的——你完全不知道是**代码有 bug、循环不变量写弱了、还是缺少一条数学引理**。普通整函数 Fuzzing 救不了你，因为当“代码本身是对的、只是循环不变量写弱了”时，从函数入口无论怎么 Fuzz 都不会触发失败！

**Vouch 的“盾喂矛”通过直接攻击局部 `Obligation` 切片来解决这个痛点**：

1. **提取局部状态切片**：假设 `loop_preserved` 证不出来，编译器手里已经现成握着 SIR 里的 `Obligation`：
   - `free_vars`：循环体当前状态变量（例如 `i: Int, sum: Int, xs: List<Int>`）
   - `known`：`[ Invariant(i, sum, xs), i < xs.len(), sum' == sum + xs[i], i' == i + 1 ]`
   - `goal`：`Invariant(i', sum', xs)`
2. **绕过函数入口，直接求局部反例**：
   - Falsifier 不从 `main` 跑起，而是直接把 `known ∧ ¬goal` 扔进**有界模型求解器（Z3/Bitwuzla，限制集合长度 `len <= 4`、整数范围 `[-16, 16]`）**，或者用约束引导采样构造满足 `known` 的自由变量状态。
3. **Model Minimizer（模型最小化缩减）**：
   - SMT 吐出的第一个模型常常很丑（比如 `xs = [94812, -31209, 0, 77]`）。
   - Minimizer 按字典序迭代收紧目标：先最小化集合长度 `len(xs)`，再最小化绝对值之和 `Σ|x|`，通常 3~5 次增量 SMT 调用（< 100ms）就能压成 `xs = [1], i = 0, sum = 0` 这种人眼一秒看懂的**最小局部反例**！
4. **自动诊断分流（最关键一步！）**：
   拿到最小局部反例 `M` 后，编排器自动把 `M` 放回真实函数上下文验证，给出 3 种精确诊断之一：

| 分流情形 | 判定条件 | 工具给开发者 / AI Agent 的精确诊断输出 |
|---|---|---|
| **① 真实代码 Bug** | 从函数入口可复现到达该状态，且最终破坏顶层 `ensures` | 🔴 **代码错误**：给出从入口出发的最小可执行复现输入，自动写入 `verify/corpus/` |
| **② 不变量 / 子契约写弱了** | 局部满足 `known ∧ ¬goal`，但该状态从入口实际不可达（或被调函数真实实现并不会返回该值） | 🟡 **规约/不变量缺失约束**：展示这个“合法但逃逸的幽灵状态”（例如：`i = -1` 满足你写的 `known`，但你的循环不变量忘了写 `i >= 0`！） |
| **③ 缺少证明引理** | 有界搜索 + SMT 反例引擎在预算内均返回 `UNSAT`（未找到反例） | 🔵 **大概率命题为真，缺引理**：建议对递归/集合性质补充归纳引理（或拉起 AI Proof Agent 填写 `.vpf`） |

### 5.3 Spec 体检（专治 Specification Gap）
除上述联动外，`vouch falsify --audit-spec` 提供两项低成本高回报的 Spec 审计：
- **空真警报（Vacuity Check）**：对每个函数求 `SAT(requires)`；若不可满足，红牌警告“前置条件自相矛盾，所有 `ensures` 均为空真废话”。
- **契约过松探针（Underspecification Probe）**：求 `SAT(requires(x) ∧ ensures(x, y) ∧ y != impl(x))`，主动展示 1~2 组“与实现结果不同、但你的 `ensures` 竟然放行”的样本 `(x, y)`，帮人类一眼看出 Spec 漏写了哪条业务约束。

---

## 6. MVP 落地路线与安全红线（吸收 Rattle 血泪教训）

### 6.1 8 周最小可用原型（MVP）实施计划

为了避免陷入 Rattle “先花一年造编译器和证明助手”的泥潭，MVP 坚持**站在成熟工业基座上快速打通闭环**：

| 阶段 | 时间 | 核心交付物 | 关键务实取舍（不造轮子） |
|---|---|---|---|
| **Phase 1：语言核心 + SIR** | Week 1–2 | Vouch 前端（`pure` + MVS `inout` + 契约语法）→ `.vsir` → 转译 Rust crate | **MVP 绝不自写汇编后端**，直接转译为安全 Rust 代码，天然接入 `cargo` 生态与 WASM |
| **Phase 2：矛 + 护甲** | Week 3–4 | 引擎 1（SIR 解释器 + 类型引导 Fuzz + Shrinking + `corpus`）+ 引擎 2（`@verify(witness)` 自动插桩与 `fallback`） | 到 Week 4 结束，语言就已经具备**高实用价值**，可以直接拿来写核心业务库 |
| **Phase 3：盾（小核证明）** | Week 5–6 | SIR `Obligations` 导出 + SMT（cvc5）自动求解并吐出 Alethe Proof + 独立小核（Carcara / 极简自研 Kernel）无缓存重验 | **MVP 绝不从零写 Cubical Type Theory**！先以一阶逻辑 + 代数数据类型 + 归纳引理覆盖 90% 工程核心，依托独立 Proof Checker 守住极小 TCB |
| **Phase 4：三引擎联动 + Agent 闭环** | Week 7–8 | VSP 编排器（矛喂盾 + 盾喂矛局部反例分流 + Spec 体检 + Trust Ledger 报告 + Agent `SKILL.md`） | 拿清结算引擎 / RBAC 权限引擎作为端到端示范工程验收 |

### 6.2 必须写进架构铁律的“反 Rattle 踩坑清单”

从 Anthropic 公开的 591 个红队攻防记录里，直接提炼出 Vouch 从 Day 1 就要守住的 5 条红线：

> [!CAUTION]
> 1. **Cache 绝不进入 TCB**：日常开发可用增量缓存加速，但 `vouch audit --no-cache` 必须抛弃一切缓存和 `.lock`，从原始 `.vch` + `.vpf` 经由独立小核全量重验。
> 2. **强制无糖命题打印（Anti-Elaborator-Bug）**：小核验完后必须提供 `vouch audit --show <fn>`，把脱糖后的真实核心命题打印出来，防止前端宏/优先级/名字解析悄悄把你想证的定理 $P$ 偷换成 $Q$。
> 3. **Checker 强制开启整数溢出检查**：无论是 SIR 解释器还是独立小核，构建配置永久锁死 `overflow-checks = true`，彻底杜绝 Lean 与 AnTT 都中招的“32 位计数器溢出证出 `⊥`”。
> 4. **明确标注“资源耗尽（OOM / 栈溢出）”假设**：避免 Rattle 的“爆栈即空真”错觉——`vouch audit` 必须结合至少一组来自 `corpus` 的真实运行成功样本，证明核心路径在给定资源限制内确实能正常返回。
> 5. **Trust Grade 永不静默降级**：任何未证函数、FFI、超时降级或白名单公理，必须沿调用图向上传染并在 CI 门禁中显式暴露。
