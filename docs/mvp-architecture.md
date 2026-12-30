# Vouch MVP 架构设计 v4 · Contract-first

> Vouch 是一门面向核心业务模块的高保证语言。人类审查允许的行为与边界案例，AI 可以生成候选模型、实现和证明，工具按性质报告每份证据的适用范围。

本版采纳 [R2](design-r2-review.md)、[R3](design-r3-review.md) 与 [R4](design-r4-review.md) 的建议，延续[第一轮评审](mvp-architecture-review.md)提出的规约先行工作流。在 [v3](https://github.com/PseudoPower/vouch/blob/2e2321b781efa87e36c50e29b98ee63e35ea2b94/docs/mvp-architecture.md) 确立 **Contract 定义对外语义、Model 可选、`spec` 为确定性契约语法糖** 的基础上，v4 补齐了原型落地的五处机械边界：带守卫的 `via` 观察子句、受限命令式 `total fn` 到一阶 VCL 的 K0 脱糖准入、`SirLaw` 单点与多点归一化、`@nondet` 关系语义与增量暂存隔离，以及 `SIR` 与可执行降级层 `VIR` 的双层拆分。仓库处于 Pre-MVP，命令、语法、示例证据和里程碑均为提案。

## 1. 一份契约，两种写法

### 1.1 直接描述允许的结果

```rust
@deterministic
contract sort(xs: List<Int>) -> List<Int>
    ensures |ys| nondecreasing(ys)
    ensures |ys| same_multiset(xs, ys)
```

这里 `nondecreasing` 检查相邻元素非降，`same_multiset` 检查每个值的重数不变。对整数排序，这两条已足以确定结果。可以直接验证 `fn sort_fast(...) implements sort`，无需另写参考算法。也可以增加 `total fn sort_model(...) implements sort` 作为待检验的候选和测试对照。

### 1.2 用可执行定义指定唯一结果

```rust
spec sum(xs: List<Int>) -> Int {
    xs.fold(0, |acc, x| acc + x)
}
```

这是上一节契约写法的语法糖。前端将它展开为下列两项。`sum$body` 是编译器生成的私有符号。

```rust
private total fn sum$body(xs: List<Int>) -> Int {
    xs.fold(0, |acc, x| acc + x)
}

@deterministic
contract sum(xs: List<Int>) -> Int
    ensures |result| result == sum$body(xs)
```

若声明了 `requires P`，定义准入和契约都以同一个 `P` 为域。函数体必须先满足第 5 节的准入规则。默认使用结构相等。生成的定义可供解释器对拍，并关联到同一份源码位置。附加 Laws 与 DEC 仍须独立检查，不能由函数体自行宣告成立。

**选择声明方式也就选择了变更的含义。** 修改 `spec sum` 的函数体会触发契约语义审查。修改 `sort_model implements sort` 只更换一个候选。除非显式要求与某个模型相等，候选的偶然选择不会约束其他实现。

### 1.3 契约、性质、裁决与候选

| 资产 | 含义 | 使用边界 |
| --- | --- | --- |
| Contract | 公开输入、前置条件、可见结果与允许行为 | 可单独声明，允许在探索中逐步收紧 |
| Law | 业务规则。可约束一次调用，也可关联多次调用 | 引用抽象契约。定义义务时绑定到具体候选，不能用待证结论作假设 |
| Decision（DEC） | 人类批准的具体输入、期望、理由、版本与替代关系 | 参与契约探索，同时独立重放每个候选。保留历史版本 |
| Model | 可执行的候选函数 | 可选，须满足契约、Laws 和 DEC。可有多个候选 |
| Implementation | 生产实现 | 可直接验证，也可经已验证的模型传递证据 |

`implements C` 声明验证目标，不赋予候选任何已证性质。验证一个模型满足所有规则可为契约提供一个可行解，不能单凭这个模型断定契约只有一个解。一个合法的起点可以只有 `contract` 和几条 Laws。另一种起点是一个 `spec` 函数，前端自动生成对应的 Contract。

### 1.4 关系语义、观察桥与可观察性

设 `x` 包括契约输入（在适配候选上可由入参及 `old(...)` 表达），`z` 是候选函数的原始返回值、更新后的 `inout` 状态和内部凭证。

- **同签名候选**直接写 `implements C`，观察投影为恒等映射，适配条件 `adapter_ok(x, z)` 恒真。
- **异签名候选**（如使用 `inout` 状态或内部状态码的生产入口）必须写出带守卫的 `via` 观察子句。前端从分支覆盖条件机械导出 `adapter_ok(x, z)`，从命中的分支体导出公开结果 `y = obs_C(x, z)`。不允许用丢弃新状态的有损包装掩盖失败分支的状态污染。
- 内部 Witness 与诊断只有在调用方确实无法读取时才能隐藏。若调用方可读取错误码、依赖列表顺序或看到未提交状态，契约必须覆盖这些行为，或先修改公开接口。

```text
P_C(x)            调用方必须保证的输入前提
R_C(x, y)         ensures、归一化后的单点 Laws 与当前版本 DEC 对可见结果的约束
S_C(x)            { y | R_C(x, y) }
B ⊆ X × Y         候选的可见行为关系（对满足 P_C(x) 的正常返回需先满足 adapter_ok）
RelAdm_C(B)       ∀x. P_C(x) ⇒ (∃y. (x, y) ∈ B) ∧ (∀y. (x, y) ∈ B ⇒ y ∈ S_C(x))
H_C(f)            关于确定性候选函数 f 的跨输入 Laws
Adm_C(f)          (∀x. P_C(x) ⇒ f(x) ∈ S_C(x)) ∧ H_C(f)
```

对工程代码，账本分别记录“正常返回时满足 `adapter_ok` 与契约关系”和“对所有合法输入都在资源界内返回”的证据。单个 Law 的条件只保护该条结论，不能收窄整个 Contract 的输入域。

- **可行性**要求前提可满足，并存在符合全部约束的行为。逐输入均有解是必要条件。跨输入约束还可能使这些选择无法同时成立。
- **默认 `@deterministic`** 要求候选关系在 `P_C` 域内单值（`(x, y₁) ∈ B ∧ (x, y₂) ∈ B ⇒ y₁ = y₂`），从而诱导全函数 `f` 并接受跨输入 `H_C(f)` 检查。探针先搜索是否存在两个合规行为在同一输入上结果不同，验证器不能预先假定结果唯一。
- **显式 `@nondet`** 允许候选满足 `RelAdm_C(B)` 而非单值函数：并发或启发式实现即便对同一输入连续调用两次，也可返回不同但均属于 `S_C(x)` 的合法结果，调用方不得假定 `C(x) == C(x)`。MVP 只对 `@nondet` 接口支持逐输入规则，暂不解释跨调用超性质。`@nondet` 不免除可行性、`adapter_ok` 与安全检查。
- **裁决的强度**由声明决定。`expect: y` 要求该输入的所有结果都等于 `y`。多解接口可用 `expect_where` 约束结果性质。一个可行方案只作示例时，不能用精确相等把它固化为唯一答案。

## 2. 清结算示例 · 先审批业务规则

### 2.1 没有模型也能发现遗漏

清结算 v1 以非负账本为输入，金额使用数学整数。接口公开是否提交和调用后的完整账本。`Reject` 对应原账本，无公开原因码。批次可以包含未知账户、零金额、负金额或自转，这些都是接口要处理的输入。

```rust
pub type Ledger = Map<u64, Int>
pub struct Transfer { from: u64, to: u64, amount: Int }
pub enum Outcome { Commit(Ledger), Reject }

pub total fn nonnegative(l: Ledger) -> bool {
    forall (_, b) in l: b >= 0
}

contract settle(before: Ledger, txs: List<Transfer>) -> Outcome
    requires nonnegative(before)

law conservation(before: Ledger, txs: List<Transfer>) for settle {
    match settle(before, txs) {
        Commit(after) => after.values().sum() == before.values().sum(),
        Reject => true,
    }
}
```

只有守恒时，`A=1, B=0` 和 `A→B 1` 允许 `Commit(0,1)`、`Commit(1,0)`、`Reject`，还允许总额为 1 的负余额结果。只补一条“资金充足必须成功”仍允许成功但钱没动。`vouch probe` 应并排呈现同一输入下两个不同的合法结果，并列出当时实际启用的约束。

### 2.2 用两个裁决区分三条规则

`vouch clarify` 是上层 Agent 工作流。AI 草拟候选规则，确定性工具负责搜索区分输入，人类裁决。示例假定负责人选择按最终净额结算，允许同批次入账抵扣支出。

| 裁决 | 期初余额与批次 | 原序逐笔 | 可重排逐笔 | 最终净额 |
| --- | --- | --- | --- | --- |
| DEC-001 | `A=1,B=C=0`，先 `B→C 1` 后 `A→B 1` | 拒绝 | 成功 | 成功 |
| DEC-002 | `A=B=0`，`A→B 1` 和 `B→A 1` | 拒绝 | 拒绝 | 成功 |

```rust
decision DEC_001 for settle@v1 {
    input: (Ledger { 1: 1, 2: 0, 3: 0 }, [
        Transfer { from: 2, to: 3, amount: 1 },
        Transfer { from: 1, to: 2, amount: 1 },
    ]),
    expect: Commit(Ledger { 1: 0, 2: 0, 3: 1 }),
    rationale: "允许使用批内入账，忽略输入顺序",
}

decision DEC_002 for settle@v1 {
    input: (Ledger { 1: 0, 2: 0 }, [
        Transfer { from: 1, to: 2, amount: 1 },
        Transfer { from: 2, to: 1, amount: 1 },
    ]),
    expect: Commit(Ledger { 1: 0, 2: 0 }),
    rationale: "零余额账户间的循环债务可以相抵",
}
```

这两个点不能确定所有批次的含义。下一步要写出适用于整个输入域的规则。AI 可以提交规则变更建议，不能在修复实现时顺手改掉已批准的预期结果。

### 2.3 补全逐输入规则，再加独立的跨输入性质

下表是 `settle@v1` 在纯契约层的规范性约束。记 `V` 为每笔金额严格为正、双方不同且都在期初账本内。对每个期初账户 `a`，令 `B(a)` 等于期初余额加全部入账再减全部出账，`F` 为所有 `B(a) ≥ 0`。不收手续费，无单笔或笔数限制。`inout` 失败回滚属于生产入口的观察适配义务（见 §2.4），不混入抽象 `specs/`。

| Law | 约束 |
| --- | --- |
| `must_commit` | `V ∧ F` 时必须返回 `Commit` |
| `must_reject` | `¬V ∨ ¬F` 时必须返回 `Reject`，即使非法交易的净额为零 |
| `account_delta` | 成功时账户集合不变，每个账户的新余额等于 `B(a)` |
| `nonnegative_after`、`conservation` | 成功后余额非负，总额守恒。保留可独立检查的冗余业务要求 |
| `empty_batch` | 空批次提交原账本 |

跨输入 Laws 引用同一个抽象 `settle`，不调用模型内的合法性判断。下例用相邻交换表示排列不变性，`++` 表示列表拼接。拆分性质只适用于上述无手续费和限额的版本。

```rust
law swap_neighbors(
    l: Ledger, prefix: List<Transfer>, a: Transfer, b: Transfer, suffix: List<Transfer>
) for settle {
    settle(l, prefix ++ [a, b] ++ suffix)
    == settle(l, prefix ++ [b, a] ++ suffix)
}

law split_two(l: Ledger, a: u64, b: u64) for settle
    requires a != b && l.contains(a) && l.contains(b)
{
    settle(l, [Transfer { from: a, to: b, amount: 2 }])
    == settle(l, [Transfer { from: a, to: b, amount: 1 },
                  Transfer { from: a, to: b, amount: 1 }])
}
```

`for settle` 指定被检验的抽象接口。Law 的参数是待量化的变量，所有调用均继承契约前提。有限样本上的相邻交换通过只能说明已测范围。要得到任意排列下的全称结论，还需相邻交换生成所有排列的论证。

**工程选型：何时写完备 Laws，何时收敛为 `spec` 加正交 Laws。** 当验证比构造简单得多（如 `sort`、§6.3 的多解划转 `plan`）时，团队可始终只维护抽象 `contract`。当业务规则本身就是一套确定性计算流程（如清结算）时，探索期可用松散 `contract` 配合 `probe` / `clarify` 逼出 `DEC-001/002`；规则拍板后，团队既可按上表用完备 Laws 彻底省略模型，也可直接将已批准的计算固化为 `spec`（或参考模型），**无需把同一套公式用逐输入谓词再抄一遍**，而是重点维护 `conservation`、`swap_neighbors`、`split_two` 这类低复杂度且不共享辅助谓词的正交代数 Laws，以最小成本拦截共同错误。

### 2.4 可选模型、生产实现与 `via` 观察桥

```rust
pub total fn settle_model(before: Ledger, txs: List<Transfer>) -> Outcome
    implements settle
{
    for t in txs {
        if t.amount <= 0 || t.from == t.to
            || !before.contains(t.from) || !before.contains(t.to) {
            return Reject;
        }
    }
    let after = before.map_values(|id, balance|
        balance
        + txs.filter(|t| t.to == id).map(|t| t.amount).sum()
        - txs.filter(|t| t.from == id).map(|t| t.amount).sum()
    );
    if nonnegative(after) { Commit(after) } else { Reject }
}
```

`implements settle` 继承契约输入域，禁止候选额外排除输入。先用独立 Laws 和 DEC 检验候选，再把它用于诊断或运行时对拍。模型与实现同时复用同一业务辅助函数时，账本应显示共享依赖。若误加 `amount ≤ 1`，两条 DEC 仍会通过，`split_two` 可在 `A=2, B=0` 上发现偏差，详见 [R3 的可复现实验](design-r3-review.md)。

生产入口采用原地更新签名时，通过 `via` 子句声明到抽象契约的观察桥：

```rust
pub enum Status { Committed, Rejected }

pub fn settle_batch(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(ledger),
        Status::Rejected if ledger == old(ledger) => Reject,
    }
{ /* 生产实现 */ }
```

前端检查 `via` 各分支的纯度、总性与类型，并自动导出两类义务：

```text
adapter_ok  ≡  (status == Committed) ∨ (status == Rejected ∧ ledger == old(ledger))
契约满足    ≡  adapter_ok ∧ R_settle((old(ledger), txs), obs_via(status, ledger))
```

由于 `Status::Rejected` 分支带有守卫 `ledger == old(ledger)` 且不存在无条件兜底分支，任何在原地累加差额后直接返回 `Rejected` 却忘记回滚账本的实现都会直接违反 `adapter_ok`（有损包装在 97,632 组有界样本中会漏掉全部 62,874 组脏拒绝，详见 [R4 的对比实验](design-r4-review.md)）。若未来要公开 `InvalidTx`、`InsufficientNetFunds` 或失败交易下标，先升级契约输出类型并约定多种拒因共存时的优先级，再分别规定账本与诊断是否满足顺序无关。

## 3. Spec Explorer 与语义变更

### 3.1 命令与结果

下列命令均为规划接口。工具保存输入版本、域、预算、种子和启用的规则，便于复现。`clarify` 由 Agent 编排，求解与重放可离线独立运行。

| 入口 | 输入与输出 |
| --- | --- |
| `vouch probe` | Contract + Laws + 当前有效 DEC。给出歧义、不可行输入、冲突约束或未决范围，无需 Model 和 `src/` |
| `vouch diff --semantic old new` | 区分契约变化和候选变化，展示差异输入、约束方向、受影响 DEC |
| `vouch check` | 类型、依赖、MVS、`via` 观察检查、裁决重放、历史反例和轻量的性质检查。只提供模型时也能运行 |
| `vouch falsify` | 有界枚举、覆盖引导采样、有界符号执行、缩减与局部反例搜索 |
| `vouch prove` | 为指定目标与性质产生义务，读取或生成 `.vpf`，提交小核检查并保存 `.vcert` |
| `vouch audit --no-cache`、`vouch audit --show <property>` | 从源码与证明材料重新核验，或打印小核实际检查的一阶项、依赖和假设 |
| `vouch clarify` | Agent 提出候选解释并调用 `probe` 或 `diff`。人类确认后才写入裁决 |
| `vouch mutate`（探索项） | 检查独立规则能否识别候选或共享谓词的变异。变异存活需进一步判断 |

### 3.2 `SirLaw` 归一化与探针的精确含义

前端先按抽象目标 `C` 的调用点将每条 `law` 机械切分为单点约束与跨输入超性质：

- **0 次调用 `C`**：静态报错，禁止悬空业务规则。
- **单一调用点 `C(e(u))`**（或多次语法同参的 `C(e(u))`）：归一化进逐输入关系 $R_C(x, y)$。若 `e(u)` 是契约入参的双射变量元组（如 `settle(before, txs)`），直接将 `C(x)` 替换为候选输出变量 `y`；若 `e(u)` 是构造子特化或表达式（如 `empty_batch` 中的 `settle(l, [])`），降级为带守卫的单点约束 `∀u. (P_C(e(u)) ∧ G(u) ∧ x == e(u)) ⇒ body[y / C(e(u))]`（构造子特化可直接按模式匹配求值）。
- **两个及以上潜在不同参数的调用点**（如 `swap_neighbors`、`split_two`）：归入跨输入约束 $H_C(f)$。

仅有单点规则时，先检查 `∃x. P(x)`，再分别搜索以下目标：

```text
不可行    ∃x. P(x) ∧ ¬∃y. R(x,y)
歧义      ∃x,y₁,y₂. P(x) ∧ R(x,y₁) ∧ R(x,y₂) ∧ y₁ ≠ y₂
```

这里的 `y` 已经过公开投影。对 `@nondet` 接口，多解可作为示例展示，不能据此标记失败。对已准入的 `spec` 简写，结果由定义固定，重点转向检查独立 Laws、DEC 和替代定义的差异。

存在跨输入约束时，在 `@deterministic` 作用域内先检查 `∃f. Adm_C(f)`。全局歧义是两个均可满足全部约束的行为在某一点有分歧：

```text
∃f₁,f₂,x. Adm_C(f₁) ∧ Adm_C(f₂) ∧ P_C(x) ∧ f₁(x) ≠ f₂(x)
```

S0 先实现单点有界枚举 `probe`；若存在跨输入 Laws，必须在输出中列出被省略的规则名称并标为**局部候选**，不能声称两个全局合规行为都存在。模型层 `check` 在 S0 即可对 `split_two` 等跨输入性质直接执行多次求值。S1 的跨输入“有限行为表探索”将有界域上的表项 $T[x]$ 编码为 **SAT/SMT 约束求解**（函数表空间为 $|Y|^{|X|}$，禁止暴力枚举函数表）。大输出结构（如 `@nondet plan` 的转账列表）同样交由约束求解或受控采样处理。重放 DEC 时以候选的实际行为对照预期，不得把预期作为候选输出填回表中。

**输入域与输出域必须独立推导并分列报告。** 例如在期初余额 `0..=2` 的三账户枚举中，若把输出账本余额也限制在 `0..=2`，`settle@v1` 下会有 46.1% 的合法成功批次（如 `(2,2,0)` 转 `1→2 1` 得 `(1,3,0)`，或集中收款达 `6`）在当前输出域内找不到解（详见 [R4 实验](design-r4-review.md)）。输出生成器应按类型独立推导边界（例如 `Map` 默认取输入键集并可选附加一个新键以检测越权开户，整数输出放宽至 `[-1, sum_upper_bound]`），超出边界时只能报告“当前输出域内无解”。只有覆盖完整输出域、推导出充分的输出界，或取得相应逻辑证明，才能判定该输入的契约矛盾。未穷尽、超时和不支持的规则均须标注。

### 3.3 差异、精化与版本链

- **候选对比**固定相同输入和公开投影，比较两份候选的可见输出。两个候选不同是调查线索。若均满足多解契约，这种差异可以完全合法。
- **契约对比**先单独列出前提变化，再在共同输入域搜索 `S_old(x) ∖ S_new(x)` 和 `S_new(x) ∖ S_old(x)` 中的结果。报告任意公开字段变化，包括提交状态、成功余额和公开拒因。投影或类型不兼容时须显式给出迁移映射。
- **行为精化**要求新契约可行，不加强旧调用方的前提（`P_old ⇒ P_new`），且所有旧输入上的新结果均获旧契约允许（`S_new ⊆ S_old`）。若有跨输入性质，还要验证新行为限制在旧输入域后满足旧的全部 Laws 和裁决。契约精化不自动证明某个具体实现合规。

例如 `settle@v2` 规定每个账户总支出不得超过期初余额。DEC-001 与 DEC-002 在新规则下都会从提交变为拒绝。这是**不兼容的行为替换**。v1 要求提交，v2 允许的拒绝结果并不属于原集合。即使新增规则看起来更严格，也不能据此复用旧版证明。

比较版本时先分别加载各自生效的裁决，再把历史 DEC 作为外部样本重放。不得把旧预期直接并入新约束来掩盖差异。批准后生成带 `supersedes` 的新裁决，按依赖图标记需要重验的候选、Checker、回退、证明和发布门槛。

## 4. 语言、工程与 `SIR` / `VIR` 双层中间表示

### 4.1 数据流与双层 IR 边界

```mermaid
flowchart TD
    A["Contract / Laws / DEC / 可选 Model"] --> F["类型、效果、依赖、MVS 与 via 检查"]
    B["可选实现 / Checker / Fallback"] --> F
    F --> S["SIR · 规约关系、候选、观察桥、查询与证明义务"]
    S --> E["Spec Explorer · probe / diff"]
    E --> O["编排器"]
    S --> O
    O <--> T["Falsifier · 重放、枚举、采样、缩减"]
    O --> W["Witness 织入 · 校验壳、隔离与回退义务"]
    S --> U["VIR · 可执行降级 IR（剥离量词与证明，显式化 CoW/暂存与算术检查）"]
    W --> U
    U --> G["目标后端 · 首版安全 Rust / WASM，预留多语言后端"]
    O --> P["不受信的证明生产者"]
    S --> V["SIR 到 VCL 一阶脱糖翻译"]
    P --> K["VCL 小核"]
    V --> K
    K --> L["按目标和性质记录证据"]
    O --> L
```

架构将中间表示拆为职责正交的两层：

- **`SIR`（Specification & Verification IR）** 面向语义真值与验证：保留任意精度数学值语义、抽象无体契约、单点与跨输入 `SirLaw`、`via` 观察子句、量词、搜索查询和证明义务。Spec Explorer、Falsifier、Prover 与 `SIR → VCL` 全部工作在 `SIR` 上，S0 / K0 只实现这一层。
- **`VIR`（Verified Execution IR）** 面向代码生成与运行期保护：在 S1 / S2 引入，剥离所有无体契约、量词、抽象 Laws 与证明项，只保留可执行函数体及织入后的 Witness / Fallback 包装壳，并将 MVS 结构共享/增量暂存、算术表示溢出检查及确定性数据布局显式化。首版从 `VIR` 生成安全 Rust（及 WASM），后续扩展其他宿主语言后端时只需对接 `VIR`，不反向污染验证语义与小核翻译桥。

Spec Explorer 复用反例引擎与证明引擎。首版使用进程内接口，后续需要隔离时再经 VSP（JSON-RPC/IPC）传输相同的查询和证据。前端、两层翻译与后端的信任边界见第 7 节。

### 4.2 工程资产与单向依赖

```text
clearing-core/
├── vouch.toml                       # 预算、按性质发布门槛、外部假设
├── specs/
│   ├── settlement_contract.vch      # 公开类型与契约
│   ├── settlement_laws.vch          # 约束抽象行为，独立于候选与实现签名
│   ├── decisions/                   # 经人类批准的版本化裁决
│   │   ├── DEC-001.vch
│   │   └── DEC-002.vch
│   └── settlement_model.vch         # 可选参考模型
├── src/settlement_fast.vch          # 生产实现（含 via 观察桥与运行期校验策略）
├── verify/
│   ├── witnesses/plan_check.vch     # 内部凭证与 Checker
│   ├── proofs/settlement.vpf         # 证明项、归纳引理与不变量
│   └── corpus/settlement.vcases.json
├── target/ir/                       # 确定性 .vsir、.vvir 与可读 dump
└── vouch.certs.lock                 # 已检查证书的内容索引
```

1. `specs/` 不导入 `src/` 或 `verify/`。契约与 Laws 只依赖公开类型、准入的规约定义和抽象目标，不能反向调用可选模型，也不能引用 `src/` 的内部状态类型。`spec` 糖生成的私有定义属于契约本身。
2. `src/` 可依赖接口与 Checker，通过 `implements ... via` 绑定契约，不能导入证明答卷。实现可以请求校验策略，不能覆盖 `vouch.toml` 中的发布门槛。
3. `verify/proofs/` 禁止留洞或自设公理。FFI 契约和外部假设只能来自显式白名单，按受影响性质披露。
4. `verify/witnesses/` 在项目内只能导入 `specs/`。共享业务类型放入 `specs/`，内部 Witness 类型由校验模块声明。自动反例与人类裁决分别保存。

### 4.3 可变值语义与中间表示记录

结构体、列表和映射逻辑上都是值。`inout` 要求独占访问，禁止同一调用中与另一可写路径或只读路径重叠。`SIR` 以 SSA 旧值和新值表达变更，`old(x)` 始终引用入口版本。`VIR` 在降级时按场景选择原地独占修改、持久化结构共享（CoW）或事务增量覆盖层（Delta Overlay），前提是严格保持旧值快照、校验隔离和回滚语义。

下表列出 `SIR` 必须保留的信息。序列化采用稳定标识、确定顺序和内容哈希，语义摘要覆盖传递依赖、`via` 观察子句、逻辑版本及实际生效的假设。

| 记录 | 必要字段与用途 |
| --- | --- |
| `SirModule` | 模块、类型、版本、内容摘要、契约、候选、裁决、查询与义务 |
| `SirContract` | 输入和公开结果类型、`P`、确定性模式（`@deterministic` / `@nondet`）、归一化单点规则、跨输入规则、有效裁决。无函数体也能查询 |
| `SirLaw` / `DecisionCase` | 抽象目标、调用点分类（单点直接、单点守卫特化、多点超性质）、守卫、稳定 ID、输入、期望谓词、理由、版本链和来源 |
| `SirFunction` / `ViaClause` | 角色、候选绑定、`via` 分支守卫与投影表达式、导出的 `adapter_ok`、效果、总性证据、SSA 控制流与脱糖源位置 |
| `SpecExpr` | 值、布尔和算术、条件、匹配、集合、量词及受控调用。区分可直接求值/脱糖进 K0 的表达式与仅用于逻辑查询的量词表达式 |
| `Query` | 查询种类、候选或行为表变量、版本对、独立推导的 `input_domain` 与 `output_domain`、约束覆盖范围、预算和缩减目标 |
| `Obligation` | 目标、性质、义务类型、自由变量、路径事实、结论、依赖 ID 与源码位置。覆盖定义准入、`DomainCheck`、`AdapterOk`、Law、DEC、契约满足、循环、全分支校验和回退 |

搜索查询与证明义务须保留各自的量词和极性。找到两个解可以见证歧义。一次搜索没有找到解，不能直接作为证明证书。

## 5. Vouch Core Logic（VCL）与小核准入

### 5.1 把程序用作数学定义的条件

| 属性 | 承诺 | 不能由此推出 |
| --- | --- | --- |
| `pure` | 无可观察副作用，只操作显式输入与局部值 | 一定返回、任意表达式都可安全展开 |
| `@deterministic` | 契约要求同一输入的可见结果唯一 | 合法输入一定有结果、实现已经符合契约 |
| `total` | 在声明域内终止，所有被执行的操作均有定义，返回符合类型的值 | 在给定时间、栈或堆上限内返回 |

用作定义的 `total fn`（以及 `via` 观察子句中的表达式）还要求纯且确定，且无未决的定义域义务。前端检查并完成一阶脱糖，准入由小核复核。带前提的定义只允许在已建立前提时展开。未验证的程序可供工程执行或有预算的测试，不能凭函数声明把任意递归方程加入逻辑。

```rust
pure fn f(x: Int) -> Int { f(x) + 1 }
```

若允许展开 `f(x) = f(x) + 1`，整数等式推理会得到 `0 = 1`。K0 必须拒绝把该方程登记为定义。未准入符号最多作为不透明名字出现，不附加方程或未经验证的后置条件，也不能据此证明真实调用会返回。

### 5.2 最小逻辑边界与 K0 一阶脱糖

- **项与值。** 采用有类型的多类一阶项。`Int` 为任意精度整数，布尔、记录、枚举、有限列表按值比较。有限 Map 按键集合与逐键值外延相等，缺键与显式零不同。K0 用规范键序遍历键集合，不能依赖宿主哈希迭代顺序。
- **K0 受限命令式脱糖与定义准入。** K0 拒绝 `while` / `loop`、一般递归与逃逸高阶函数，只接受无环调用与有限结构折叠。为支持工程友好的模型与 Checker（如 `settle_model`、`executes_to`），`SIR → VCL` 在 K0 执行两条确定性一阶降级：
  1. 有限集合（`List` 或规范序 `Map`）上的 `for` 循环、局部 `let mut` 与提前 `return` 统一 SSA 化并降级为一阶 `fold_until`，状态类型为 `Step<R, S> = Continue(S) | Return(R)`，一旦产生 `Return(r)` 后续元素原样透传；
  2. 传给 `fold`、`map`、`filter`、`map_values` 等内建有限算子的非逃逸内联闭包，提升为顶层私有纯一阶辅助函数，捕获的只读局部变量作为显式值参数传入。
  小核直接对提升和脱糖后的一阶定义复核无环性与算子良构性。K1 再引入结构递归、显式下降度量及检查过的归纳规则。规模目标不能代替规则规范。
- **部分运算与短路保护。** 容器查询优先采用返回 `Option` 的全函数（如 `Map::get`），在 K0 即可零义务准入。裸下标、解包、整数除法与取模在 VCL 中作为标准二值一阶逻辑下的**欠定义全函数符号**：定义域内按规则归约；定义域外（如 `div(1, 0)`）**无归约规则**（在 `EvalEq` 中保持中性项，不崩溃，更不得赋予 `0` 等任意默认值来完成证明）。短路表达式 `a && b`、`a || b` 在 VCL 中统一表示为受保护分支 `if a then b else false` 与 `if a then true else b`；求值时先归约条件，未命中分支不求值，SIR 则在路径条件 `a` 下为 `b` 生成独立的 `DomainCheck` 义务。存在未消解 `DomainCheck` 的函数不得作为无条件全函数准入 VCL。机器整数的范围、溢出与数学整数之间的对应在 `VIR` 义务中单独验证。
- **判断。** K0 检查定义准入和闭合项求值相等（`EvalEq`）。后续支持上下文中的等式重写、受保护的定义展开、分类讨论、结构归纳和带证书的算术推理。量词和跨输入性质在支持相应规则之前保留为查询或未决义务。
- **证明输入。** 证明项携带规则、参数、前提引用及结论。小核重建每一步，检查类型、作用域、前提、定义环境及最终目标。缺失规则、循环引用、错误目标、未经声明的假设一律不通过。超时或资源耗尽记为未完成。

### 5.3 第一份证书选择 DEC-002

```text
目标    settle_model(DEC_002.input) = DEC_002.expect
环境    经 K0 脱糖准入的一阶定义及其摘要、类型、输入值、期望值、VCL 版本
规则    EvalEq(lhs, rhs)
检查    独立归约两侧闭合项，比较规范值，核对请求的命题
范围    仅此模型、此版本、此输入
```

左侧必须由脱糖后的实际模型定义和输入计算，右侧来自已批准的裁决。不得用契约中的 `expect` 作为证明左侧的假设。通过后，`settle_model::DEC-002` 可记为 `Proved`。任意输入的守恒、生产实现对齐及资源内返回仍各需证据。SIR 命令式解释器与 VCL 小核分别独立计算并对拍（同时验证 `fold_until` 与闭包提升的忠实性），出现分歧时阻止使用这份证据。

`.vpf` 由人或 AI 补充归纳引理、循环不变量和证明项。对于支持的片段，外部求解器可生成 Alethe，再由不受信的重建器转换成 VCL 步骤。第三方检查器可用于诊断，单独通过不能签发 VCL 证书。未实现重建的规则保留 `Unknown`。后续要证明清结算守恒，需准备列表折叠、单笔收支相消、有限 Map 求和交换等引理，并逐条交给小核复核。

## 6. 三引擎如何协作

### 6.1 Falsifier · 先复现，再定位

先重放有效 DEC 与 `verify/corpus/`（含 `via` 的 `adapter_ok` 断言），再做有限枚举、类型引导采样和符号搜索。发现偏差时按批次长度、账户数、金额等缩减，保留导致偏差的约束。只有对指定排序完整排除更小输入，才称为最小反例。

证明卡住时，编排器从 `Obligation` 取出路径事实 `known` 和目标 `goal`，定向寻找 `known ∧ ¬goal`。

| 观察 | 处理 |
| --- | --- |
| 可从入口重放并破坏 `adapter_ok` 或顶层要求 | 记录对应目标和性质的 `Falsified`，保存输入、结果与版本 |
| 局部有解，入口未复现 | 标记可达性未决。若已证不可达，另列证明。提示核查不变量和子契约 |
| 局部有限域已穷尽无解 | 仅该局部义务在所列范围内记 `BoundedVerified` |
| 采样未发现、求解超时、编码不支持 | 保留采样记录或 `Unknown` 原因，不能由此判断缺少引理 |

### 6.2 Witness Runtime · 先增量隔离，再检查，再提交

对 $N$ 个账户和 $M$ 笔交易，结算参考模型逐账户扫描交易，最坏需要 $O(NM)$ 量级的访问。小规模可差分对拍。若候选规模较大，可比较预期 $O(N+M)$ 次操作的聚合校验器与直接采用线性实现的成本。选择专用 Checker 时，仍须证明它检查了完整契约。

源文件可用 `@verify(witness = checker, fallback = fallback_fn)` 指定运行策略。前端检查两者的类型、对应契约和 `via` 结果映射。缺失必需的分支或回退义务时，禁止声称已有完整的运行时保证。

对待提交的原始输出 `z` 和内部凭证 `w`，小核需要验证以下**可靠性**义务：

```text
∀x,z,w. P_C(x) ∧ check(x,z,w) ⇒ adapter_ok(x,z) ∧ R_C(x, obs_C(x,z))
```

`adapter_ok` 由 `via` 子句导出，覆盖状态回滚等边界要求。每个成功或拒绝返回都必须经过校验或另有证明的路径；若实现能拒绝，拒绝也要核验（例如给出确实违规的交易或结算后余额为负的账户，并确认未提交任何脏状态）。跨输入性质和资源界不能从这条单次检查推出。永远返回 `false` 的 Checker 可能满足可靠性，因此还须单独测试接受样本、回退频率与可用性。

为避免当 $N \gg M$ 时入口深拷贝或回滚全量比较退化为 $O(N)$，`VIR` 与运行时按以下协议管理受保护的 `inout` 容器：

1. **轻量快照与增量隔离。** 受 Witness 保护的 `Map` / `List` 采用持久化结构共享（CoW / HAMT）或事务增量覆盖层（Delta Overlay）。入口保存旧根引用或开启空写集为 $O(1)$，批次内修改 $M$ 个条目仅分配 $O(M \log N)$ 或 $O(M)$ 的增量节点，候选不能提前写入外部存储或发出不可回滚的操作。
2. **校验后原子提交。** 检查通过才将新根或增量写集提交至公开 `inout` 绑定；拒绝路径通过清空写集或保留旧根在 $O(1)$ / $O(\Delta)$ 内确保 `ledger == old(ledger)`，公开接口不返回内部 Witness。
3. **失败回退。** 检查失败即丢弃暂存增量，在原快照上运行满足同一契约的回退函数。回退需有独立合规证据或经过同等校验。若没有可交付的结果，不得伪造业务 `Reject`。运行故障另列，资源与返回保证保持未决。

### 6.3 多解示例 · 可逐笔执行的划转清单

```rust
pub total fn executes_to(before: Ledger, steps: List<Transfer>, target: Ledger) -> bool {
    let mut l = before;
    for t in steps {
        if t.amount <= 0 || t.from == t.to {
            return false;
        }
        match (l.get(t.from), l.get(t.to)) {
            (Some(available), Some(received)) if available >= t.amount => {
                l.set(t.from, available - t.amount);
                l.set(t.to, received + t.amount);
            }
            _ => return false,
        }
    }
    l == target
}

@nondet
contract plan(before: Ledger, target: Ledger) -> List<Transfer>
    requires nonnegative(before) && nonnegative(target)
    requires before.keys() == target.keys()
    requires before.values().sum() == target.values().sum()
    ensures |steps| executes_to(before, steps, target)
```

`executes_to` 通过 `Option` 模式匹配读取余额并只修改局部值，零部分运算，按 §5.2 的 `fold_until` 脱糖即可在 K0 直接作为全函数准入，并同时用作运行时 Checker。清单本身是公开结果，观察投影保留条目与顺序，不需要额外凭证时 `w` 可为空。

| 期初 `(100,50,0,0)`，目标 `(0,0,80,70)` | 判断 |
| --- | --- |
| `A→C 80, A→D 20, B→D 50` | 允许 |
| `A→D 70, A→C 30, B→C 50` | 允许。同样满足契约，不同调用可返回任一方案 |
| `A→C 80, A→D 21, B→D 49, B→A 1` | 最终净额相同，但第二笔扣款时 A 余额不足，拒绝候选 |

笔数更少只作优化目标。回退可按规范键序配对剩余付款方与收款方，每次转出剩余应付与应收的较小值，并对清单执行同样的 `executes_to` 检查。接口在前提内没有业务拒绝分支。若未来允许“无可行方案”，必须为这一新分支增加可靠的拒绝依据。

### 6.4 Prover · 对指定目标签发证据

编排器只为目标性质生成所需义务，生产者可以使用 SMT、AI 或手写证明。小核只根据第 5 节的规则验收。一般循环需检查初始成立、保持、退出和适用的终止度量。证明缓存可加速日常构建，不能代替重新检查。每条证书都应绑定目标、依赖、一阶定义摘要、语义版本和假设。

## 7. 按目标、性质与路径记录证据

### 7.1 两条验证路径

```text
直接验证    实现 I ── 满足 adapter_ok 与 ──► Contract C
经模型验证  实现 I ── 经 via 观察相等 ────► Model M ── 满足 ──► Contract C
```

直接验证无需 Model。经模型传递需要相同的输入域、兼容的观察投影和版本，且所有依赖都覆盖目标调用。对 `@nondet` 多解契约应直接证明或校验输出落入 `S_C(x)`，避免把 `obs(I) == M` 当成通用门槛。若仅有模型层的证明和每次返回前的差分检查，账本必须同时显示两者，不能把实现直接标成 `Proved`。

每条记录由 `(目标版本, 性质, 路径, 作用域)` 标识，可同时关联多份证据、依赖、反例和未决项。已复现的冲突必须保留并阻断受影响的门禁，不能被其他测试通过的数量覆盖。

| 证据 | 能声明的事实 |
| --- | --- |
| `Proved` | 指定命题由小核核验，可为单个闭合输入或全称性质。列出假设与证书 |
| `RuntimeChecked` | 给定返回经过不可绕过的校验，列出 Checker 可靠性、`adapter_ok`、包装壳和回退证据。未证明的检查只能记录执行事实 |
| `BoundedVerified` | 明确给出的输入与输出域内已穷尽或已证无反例，记录边界和数量 |
| `Tested` | 已运行的样本、种子、时间预算与裁决重放结果 |
| `Falsified` | 有可重放反例，记录最初输入、缩减结果和受影响裁决 |
| `Unknown` | 未检查、超时、准入失败、可达性未知或规则不支持等原因 |

### 7.2 示例账本

以下演示假定未来已取得表中相应证据。当前仓库没有生成这些证明。

| 目标性质 | 契约或模型层 | 实现层路径 | 额外依赖或缺口 |
| --- | --- | --- | --- |
| `settle_model::DEC-002` | `Proved`，仅该次求值 | 无 | K0 `fold_until`/闭包提升脱糖、VCL 定义准入 |
| `settle_batch::conservation` | 模型守恒 `Proved` | 经 `via` 对拍 `RuntimeChecked` | 包装壳、增量隔离、模型执行、回退与 `SIR→VIR→Rust` |
| `settle_batch::must_commit` | 模型的成功条件 `Proved` | 正常返回时检查提交与拒绝两支 | 无法推出一定在期限内返回 |
| `settle_batch::adapter_ok` | `via` 要求拒绝时账本等于 `old(ledger)` | 直接检查包装壳与 CoW/增量回滚协议 | 仅覆盖已建模的状态与正常错误返回路径 |
| `plan::executes_to` | 无参考模型 | 直接校验清单，附 Checker 可靠性证明 | 覆盖本次返回，不保证笔数最优或两次调用结果相同 |
| `settle_batch::resource_bound` | `Unknown` | 冒烟样本 `Tested` | 堆、栈、时限尚无上界证明 |

`vouch.toml` 按性质选择允许的证据组合、范围、假设和失败策略。证据之间没有通用的高低排序。源文件只描述业务约束、观察映射和校验策略，不能降低项目门槛。

### 7.3 信任边界与审计红线

1. **缓存不充当证据。** `audit --no-cache` 跳过锁文件和增量结果，从 `.vch`、裁决和 `.vpf` 重新生成义务并核验证书。改变目标、定义、依赖、`via` 子句或期望值使对应旧证书失效。
2. **从小核打印脱糖后的真实一阶命题。** `audit --show` 输出小核实际检查的 VCL 一阶项（含 `fold_until` 与提升后的辅助函数）、定义、假设与源码位置。解析、名称解析、`SIR` 生成、义务提取与 `SIR → VCL` 脱糖的忠实性仍需信任或另行验证；SIR 解释器与小核双算持续对拍闭合样本。
3. **列出执行依赖。** 实现证据按路径列出解释器、`SIR → VIR` 降级、目标语言后端、包装壳、CoW/增量暂存运行时、回退、宿主编译器、整数表示对应和 FFI。独立小核只保证送达它的命题。AI、证明生产者、缓存均不得直接授予 `Proved`。
4. **算术与故障显式化。** 检查器、解释器、枚举器与 `VIR` 启用溢出检查，核对索引和计数转换。超时、OOM、栈耗尽、校验跳过或证书解析失败都不能记为通过。用 DEC 和 corpus 执行核心路径，单列资源保证。
5. **没有静默降级。** 任何未验证依赖、外部假设、缺失证据或搜索输出边界均沿依赖边显示到受影响的性质。审计展示使用者可见的命题与验证范围，不能只列出工具是否退出成功。

## 8. MVP 路线与验收

两条工作线共用同一份契约、闭合输入与期望结果，按可验收的能力推进。各行是依赖顺序，具体周期待原型测量后估算。

| 阶段 | 规约与工程线 | 小核与证据线 |
| --- | --- | --- |
| S0 / K0 | 最小类型与纯函数、`contract` 和 `spec` 展开、单点 `SirLaw` 归一化、独立输出域推导的有界 `probe`、候选 `diff`、DEC 重放、给定模型的跨输入样本检查。不接 SMT，暂不引入 `VIR` | 固定 VCL 值语义、K0 `fold_until` 与闭包提升准入规则、欠定义部分运算与 `EvalEq`。与 SIR 解释器双算 `settle_model` 的 DEC-001/002，拒绝循环方程 |
| S1 / K1 | MVS、`implements ... via` 与 `AdapterOk` 检查、历史反例与缩减、基于 SAT/SMT 的有限行为表探索、版本化契约差异、`SIR → VIR → 安全 Rust` 转译 | 可检查的结构归纳、线性算术证书、列表和有限 Map 引理。先用手写 `.vpf` 验证结算守恒 |
| S2 / K2 | CoW/增量暂存隔离、差分校验、原子提交与回退、多解 `plan` 的全函数 `executes_to` Witness。实测成本后再决定专用净额 Checker | 核验 `AdapterOk` 与 Checker 可靠性义务，打印脱糖后实际 VCL 项。逐片段支持 Alethe 重建，破坏证书必须被拒绝 |
| 联合验收 | 局部反例诊断、按性质发布门槛、Agent 澄清流程、WASM 集成与 `VIR` 多后端边界冻结 | 全量重验和依赖审计，确保未支持的证明、`DomainCheck` 或资源义务不会静默通过 |

### 首轮与阶段演示的退出条件

1. 不写 Model 或 `src/` 就能为守恒契约找到两个可见结果；独立放宽输出余额上界后不因 `(2,2) → (1,3)` 误报矛盾，输出域被人为截断时只报告“当前输出域内无解”。
2. 用 DEC-001/002 区分逐笔、可重排、净额三种候选。用错误的逐笔模型代替生产代码完成第一轮对拍。
3. 对同一有限样本，`spec sum` 与显式展开的 Contract 产生一致结果。替换普通候选不改契约。候选与契约的变更分别报告。
4. 对共享谓词增加单笔上限后，原两例仍通过，`split_two` 在 `A=2,B=0` 上失败。比较 v1 与禁止复用入账的候选时，两条旧裁决都翻转。
5. 带 `for`、提前 `return` 与闭包的 `settle_model` 经 K0 脱糖准入后，小核独立重算 DEC-001/002 并与 SIR 解释器结果一致；篡改期望值后重验失败，递归方程 `f(x)=f(x)+1` 不得准入，账本不把单例证书提升为全称结论。
6. 接入原地修改 `inout ledger` 并在 `Rejected` 时忘记回滚的缺陷实现，`implements ... via` 导出的 `AdapterOk` 必须在首轮反例重放与运行时校验中直接拦截该实现，不允许被有损结果投影掩盖。

示例随对应能力纳入前端与解释器测试。首轮（S0/K0）只验收纯函数子集与 `SIR`/`VCL`，S1 起接入 `via` 状态适配、`VIR` 代码生成与 SAT/SMT 行为表求解。变异测试自动化列为探索项，手工注入上述变异即可检验首轮设计。
