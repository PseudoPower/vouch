# Vouch MVP 架构设计 v5 · Contract-first

> Vouch 是一门面向核心业务模块的高保证语言。人类审查允许的行为与边界案例，AI 可以生成候选模型、实现和证明，工具按性质报告每份证据的适用范围。

**Contract 定义对外语义，Model 是可选候选，`spec` 是确定性契约的语法糖。** 本版在 [v4](https://github.com/PseudoPower/vouch/blob/d274edec7f746188ec7a0dbb04a6574ddda4a9eb/docs/mvp-architecture.md) 基础上采纳 [R5 评审](design-r5-review.md)，补齐观察完整性、短路求值和非确定性调用规则，增加覆盖提前拒绝的 DEC-003。早期决策见 [R1](mvp-architecture-review.md)、[R2](design-r2-review.md)、[R3](design-r3-review.md) 和 [R4](design-r4-review.md)。

仓库已落地 S0/K0 至 S2.3/K2.2 及 MVP 联合验收的全部可运行工作区：命令、证书、示例账本、`.vpf` 小核、Alethe 2.0 重建、跨函数一等值级 Witness `Checked<T, P>`、清结算 `settle_model` 全部 4 条 Law 的第一性原理全称证明、局部反例诊断、`vouch.toml` 按性质发布门槛与 `vouch.certs.lock`、`vouch clarify` 澄清审批流程，以及安全 Rust / WASM（`wasm32-unknown-unknown`）/ C11 Oracle 多后端边界冻结均已实现并纳入默认回归矩阵。第一阶段的具体范围、依赖与验收步骤见 [S0/K0 原型实施计划](s0-k0-implementation-plan.md)。S2/K2 各阶段的落地范围与评审见 [S2.1/K2.0](s2-k2-part1-implementation-plan.md)、[S2.2/K2.1](s2-k2-part2-implementation-plan.md)（[评审记录](s2-2-k2-1-review.md)）与 [S2.3/K2.2](s2-k2-part3-implementation-plan.md)。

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
- **异签名候选**（如 `inout` 或自定义状态码）必须写 `via`。前端从命中分支导出 `obs_C(x,z)`，并独立生成分支覆盖、用户守卫和状态保持义务。每个公开 `inout` 的新值都须完整进入结果，或者与入口值相等。用户省略或弱化守卫不能删除状态保持义务，详见 §2.4。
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

每次正常返回都要先检查 `adapter_ok`。失败必须记录在该原始调用上，禁止先过滤失败项再声称剩余关系合规。`RelAdm_C` 的存在条件描述抽象行为覆盖输入域。对于有多条执行路径的程序，存在一条返回路径不能保证所有执行都终止。账本分别记录正常返回的安全性、必然终止和资源界。单个 Law 的条件只保护该条结论，不能收窄整个 Contract 的输入域。

- **可行性**要求前提可满足，并存在符合全部约束的行为。逐输入均有解是必要条件。跨输入约束还可能使这些选择无法同时成立。
- **默认 `@deterministic`** 有两项独立检查。契约层要求任意两个合规行为在合法输入上的结果一致，由 `probe` 搜索反例。候选层要求同一候选的关系在该域内单值，结合覆盖条件得到函数 `f`，再检查 `H_C(f)`。确定性候选满足规则并不能证明契约已经唯一确定。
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

### 2.2 两个成功裁决和一个拒绝裁决

`vouch clarify` 是上层 Agent 工作流。AI 草拟候选规则，确定性工具负责搜索区分输入，人类裁决。示例假定负责人选择按最终净额结算，允许同批次入账抵扣支出。

| 裁决 | 期初余额与批次 | 原序逐笔 | 可重排逐笔 | 最终净额 |
| --- | --- | --- | --- | --- |
| DEC-001 | `A=1,B=C=0`，先 `B→C 1` 后 `A→B 1` | 拒绝 | 成功 | 成功 |
| DEC-002 | `A=B=0`，`A→B 1` 和 `B→A 1` | 拒绝 | 拒绝 | 成功 |
| DEC-003 | `A=1,B=0`，先 `A→B 1` 后 `A→A 1` | 拒绝 | 拒绝 | 拒绝 |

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

decision DEC_003 for settle@v1 {
    input: (Ledger { 1: 1, 2: 0 }, [
        Transfer { from: 1, to: 2, amount: 1 },
        Transfer { from: 1, to: 1, amount: 1 },
    ]),
    expect: Reject,
    rationale: "第二笔自转非法，整批拒绝",
}
```

DEC-001/002 区分三种资金使用规则。DEC-003 来自既有的自转禁止规则，专门覆盖有效前缀之后的提前拒绝。模型层重放它只能确认 `Reject`，生产入口还要单独核验最终账本仍为 `(1,0)`。三条裁决都属于示例，不能替代完整业务规则。AI 可以提出变更建议，不能为修复实现而改写已批准的预期。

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

**工程选型。** 验证比构造简单时（如 `sort` 和 §6.3 的 `plan`），团队可只维护抽象契约。对已确定的计算流程，可保留上表的完整规则，也可将经过审查的算法写成 `spec`，另加 `conservation`、`swap_neighbors`、`split_two` 等不共享关键辅助谓词的独立性质。普通 `implements` 候选不会自动补齐契约。把它提升为 `spec` 是一次需要审查的规约变更，见 §3.3。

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

生产入口采用原地修改签名时，用 `via` 绑定抽象契约。以下示例刻意省略拒绝分支的手写守卫。

```rust
pub enum Status { Committed, Rejected }

pub fn settle_batch(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(ledger),
        Status::Rejected => Reject,
    }
{ /* 生产实现 */ }
```

**观察完整性。** S1 先支持结构化映射。前端检查纯度、总性和类型，随后按以下规则为每个正常返回分支生成 `AdapterOk`。

1. 契约输入按声明顺序绑定原始入参，`inout` 取 `old` 值。首版拒绝过滤或替换输入的表达式。公开状态码与契约构造子须显式一一对应，不能用通配分支吞掉可见错误码。映射本身进入接口审查和证据摘要。
2. 对每个公开 `inout s`，若分支结果把完整新值 `s` 放入可恢复的构造子字段，可直接从结果取回。仅在守卫中提到 `s`，或只返回 `old(s)`、长度或摘要，均不算携带新值。未携带时自动生成 `s == old(s)`。首版不接受需要自定义逆变换的编码。
3. `adapter_ok` 要求恰有一个有效分支，且该分支的自动保持条件和手写守卫全部成立。任何一项失败都必须报告，不能视为调用前提未满足。对通过的分支，给定原输入 `x`，从观察结果必须能恢复全部公开返回与最终状态。

```text
完整性      adapter_ok(x,z) ⇒ restore(x, obs_C(x,z)) = public(z)
提交分支    status == Committed ∧ y = Commit(ledger_after)
拒绝分支    status == Rejected ∧ y = Reject ∧ ledger_after = ledger_before
adapter_ok  ≡ (status == Committed) ∨ (status == Rejected ∧ ledger_after == ledger_before)
契约满足    ≡ adapter_ok ∧ R_settle((ledger_before, txs), y)
```

`Reject` 中没有账本字段，所以 `restore` 从入口恢复旧账本。显式写 `if ledger == old(ledger)` 与省略它效果相同。改写为 `if nonnegative(ledger)` 也不能替换自动相等检查。DEC-003 的未回滚实现返回 `Rejected` 与 `(0,1)`，此时余额非负，仍要报 `AdapterOk` 失败。R5 在 R4 的枚举域中复现了 10,962 组这类错误。

将来若要公开具体拒因，需在接口中加入相应的可见字段和构造子，明确多种拒因的优先级，并分别规定诊断和账本是否需要满足顺序无关。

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

前端在内联与公共子表达式消除之前，给抽象目标 `C` 的各个调用事件分配独立标识。一个 `let` 绑定的多次引用共享原事件。先检查确定性模式，再决定能否合并调用。

- **0 次调用**时报告悬空规则。
- **非确定性目标**在首版 Law 中只支持一个独立调用事件。即使参数相同，`plan(b,t) == plan(b,t)` 也有两次调用，须报告 `UnsupportedNondetCalls`，不能归一化成 `y == y`。`let p = plan(b,t)` 后重复引用 `p` 只有一次调用。会产生多次调用的迭代或间接调用在首版同样拒绝。
- **单个调用点**或**确定性目标的多次同参调用**归入逐输入关系 `R_C(x,y)`。同参按已解析的符号与表达式结构判断。若 `e(u)` 是契约入参的双射变量元组，直接把 `C(x)` 替换为 `y`。构造子特化或其他表达式降级为单点约束 `∀u. (P_C(e(u)) ∧ G(u) ∧ x == e(u)) ⇒ body[y / C(e(u))]`。`empty_batch` 的 `settle(l, [])` 可直接按模式匹配。若无法完整确定前像，S0 必须标明省略或受限的参数域。
- **确定性目标的不同参数调用**（如 `swap_neighbors`、`split_two`）归入 `H_C(f)`。归一化是对抽象规则的处理，不能用来提前合并尚未验证的生产调用。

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

例如 `settle@v2` 规定每个账户的总支出不得超过该账户的期初余额。DEC-001 与 DEC-002 会从提交变为拒绝，DEC-003 仍拒绝。前两项是**不兼容的行为替换**。v1 要求提交，v2 的拒绝不属于原集合。不能因增加限制就直接复用旧版证明。

比较版本时先分别加载各自生效的裁决，再把历史 DEC 作为外部样本重放。不得把旧预期直接并入新约束来掩盖差异。批准后生成带 `supersedes` 的新裁决，按依赖图标记需要重验的候选、Checker、回退、证明和发布门槛。

**把候选固化为 `spec`。** 先按旧输入域检查候选与全部旧 Laws、DEC 的一致性，再列出被排除的旧结果以及尚未覆盖的输入或规则。只有经人类审查才生成新版本。S0 的候选差异只能展示已运行样本。完整的契约精化检查和拟议的 `vouch refine` 留待后续，不能把样本一致视为证明。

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
│   │   ├── DEC-002.vch
│   │   └── DEC-003.vch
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
| `SirLaw` / `DecisionCase` | 抽象目标、确定性模式、独立调用标识与引用、调用点分类、守卫、稳定 ID、输入、期望谓词、理由、版本链和来源 |
| `SirFunction` / `ViaClause` | 角色、候选绑定、公开状态清单、分支到构造子的对应、投影与自动保持条件、用户守卫、`adapter_ok`、效果、总性证据、SSA 控制流与脱糖位置 |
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
  1. 有限集合（`List` 或规范序 `Map`）上的 `for` 循环、局部 `let mut` 与提前 `return` 统一 SSA 化并降级为一阶 `fold_until`，状态类型为 `Step<R, S> = Continue(S) | Return(R)`。遇到 `Return(r)` 后不再执行后续步骤，并向外传播至当前函数出口，不能继续求值循环后的表达式。
  2. 传给 `fold`、`map`、`filter`、`map_values` 等内建有限算子的非逃逸内联闭包，提升为顶层私有纯一阶辅助函数，捕获的只读局部变量作为显式值参数传入。
  小核直接对提升和脱糖后的一阶定义复核无环性与算子良构性。K1 再引入结构递归、显式下降度量及检查过的归纳规则。规模目标不能代替规则规范。
- **部分运算。** 容器查询优先使用 `Map::get -> Option`。裸下标、解包、整数除法和取模须检查定义域。除法向零截断，余数满足 `a = q*b + r`，域内要求 `b != 0`。域外不归约，不能赋予默认值，也不能把两个相同的卡住项当作已计算的规范值。存在未消解的 `DomainCheck` 时不得将定义作为全函数准入。机器整数与数学整数的对应在 VIR 另行验证。
- **判断。** K0 检查定义准入和闭合项求值相等（`EvalEq`）。后续支持上下文中的等式重写、受保护的定义展开、分类讨论、结构归纳和带证书的算术推理。量词和跨输入性质在支持相应规则之前保留为查询或未决义务。
- **证明输入。** 证明项携带规则、参数、前提引用及结论。小核重建每一步，检查类型、作用域、前提、定义环境及最终目标。缺失规则、循环引用、错误目标、未经声明的假设一律不通过。超时或资源耗尽记为未完成。

**短路与路径义务。** 令 `Γ` 为进入表达式时已建立的事实。先在 `Γ` 下检查并求值 `a`，再根据实际分支为右侧生成域义务。未命中的分支不执行。小核从 VCL 条件项复核分支事实，不能依赖前端的布尔标记。

```text
a && b    →    if a then b else false    检查 b 的条件为 Γ ∧ a
a || b    →    if a then true else b     检查 b 的条件为 Γ ∧ ¬a
```

因此 `x == 0 || 100 / x > 0` 的右侧可知 `x != 0`。若改为 `x != 0 || 100 / x > 0`，在零点就会执行除法，必须拒绝无条件准入。K0 只识别常量和直接可得的非零事实，无法消解的情况保留为未决。

### 5.3 第一份证书选择 DEC-002

```text
目标    settle_model(DEC_002.input) = DEC_002.expect
环境    经 K0 脱糖准入的一阶定义及其摘要、类型、输入值、期望值、VCL 版本
规则    EvalEq(lhs, rhs)
检查    独立归约两侧闭合项，比较规范值，核对请求的命题
范围    仅此模型、此版本、此输入
```

左侧必须由实际模型和输入计算，右侧来自裁决，不能把 `expect` 当作模型行为的假设。通过后，`settle_model::DEC-002` 可记为 `Proved`，范围仅此闭合命题。SIR 解释器执行源级控制流，VCL 独立解释一阶项。两者都要对照外部期望，彼此不一致时阻断证据。两条路径不得共用提前返回、短路或闭包求值实现。共同的解析和翻译假设见 §7.3。

同样重算 DEC-001 和 DEC-003。DEC-003 的第一笔有效、第二笔非法，直接触发 `Return(Reject)`。若错误地忽略提前返回，脱糖模型会得到 `Commit(0,1)`，即使两条成功样本都通过也必须检测到该偏差。未回滚的生产状态另由 S1/S2 检查。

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

`adapter_ok` 包括 §2.4 中的自动状态保持义务及用户守卫。每次原始返回都要在发布前检查或另有证明。拒绝时既要检验拒绝依据，也要检查候选账本未变。跨输入性质与资源界不能从单次检查推出。永远返回 `false` 的 Checker 可能满足可靠性，因此须另测接受样本、回退频率与可用性。

为避免当 $N \gg M$ 时入口深拷贝或回滚全量比较退化为 $O(N)$，`VIR` 与运行时按以下协议管理受保护的 `inout` 容器：

1. **快照与隔离。** 使用持久化结构共享或事务增量覆盖层。保存入口根或开启空写集的目标成本为 O(1)。增量成本按实际触碰的键数或路径计量。候选不能提前写入外部存储或发出不可回滚的操作。
2. **先检查候选，再发布。** 在丢弃或提交前对候选状态检查 `AdapterOk`。共享同一不可变根可快速确认相等。根不同或写集非空时，比较所有受影响键的存在性与最终值，允许写后恢复。若不能保证写集完整，退回完整值比较。通过后才原子发布成功状态，拒绝则保持旧根。
3. **失败回退。** 检查失败须记录原始偏差，再丢弃暂存状态，从原始快照执行满足同一契约的回退。回退需有独立证据或经过同等校验。不得把运行故障伪装为业务拒绝。回退成功不消除原始候选的失败。测试应观察发布事件，防止账本曾被提前暴露。快照、比较和内存回收分别测量。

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
直接验证    实现 I ── 检查 adapter_ok 和契约关系 ──► Contract C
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
| `settle_batch::adapter_ok` | 编译器为 `Reject` 自动补入 `ledger == old(ledger)` | 对丢弃暂存前的候选检查，另验包装壳未提前发布 | 仅覆盖已建模的状态与正常错误返回路径 |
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

进入原型阶段后优先用可重放的输入检验设计。详见 [S0/K0 实施计划](s0-k0-implementation-plan.md)。下表按依赖排序，后续阶段的代码生成与运行时能力不纳入第一阶段验收。

| 阶段 | 规约与工程线 | 小核与证据线 |
| --- | --- | --- |
| S0 / K0 | 先演示 `abs` 欠约束、补约束和错误候选，再接入 `spec` 展开、单点 `probe`、候选 `diff`、DEC 重放和跨输入样本检查 | 固定 VCL 值语义、定义域检查、`fold_until`、闭包提升和 `EvalEq`，独立重算 DEC-001/002/003，拒绝循环方程 |
| S1 / K1 | MVS、`implements ... via` 与 `AdapterOk` 检查、历史反例与缩减、基于 SAT/SMT 的有限行为表探索、版本化契约差异、`SIR → VIR → 安全 Rust` 转译 | 可检查的结构归纳、线性算术证书、列表和有限 Map 引理。先用手写 `.vpf` 验证结算守恒 |
| S2 / K2 | CoW/增量暂存隔离、差分校验、原子提交与回退、多解 `plan` 的全函数 `executes_to` Witness，以及跨函数一等值级 Witness `Checked<T, P>`（`Checked::check` + `Checked::from_proved` 零开销封装与 `vouch codegen` 门禁）。S2.1–S2.3 均已落地 | 核验 `AdapterOk`、Checker 可靠性与 `CheckedConstruct` 义务（两阶段拓扑防环），打印脱糖后实际 VCL 项。S2.2/K2.1 已支持 Alethe 2.0 Core + QF_UF + QF_LIA 重建；S2.3/K2.2 升级至 `vcl-k2-v2`（`sir-s2-v1`、`vir-s2-v1`）并由 `examples/settlement/proofs/all_laws.vpf` 完成清结算 4 条 Law 全称证明（`conservation`、`empty_batch`、`split_two`、`swap_neighbors`） |
| 联合验收 | 局部反例诊断（`falsify --local-obligations` / `audit --diagnose-unproved`）、按性质发布门槛与锁文件（`vouch gate`：`vouch.toml` + `vouch.certs.lock`）、Agent 澄清流程（`vouch clarify`）、WASM 集成（`vouch codegen --target wasm` / `wasm32-unknown-unknown`）与 `VIR`（Rust / WASM / C11 `-Wshadow -Wconversion`）多后端边界冻结。已全部落地（[T96–T100](../crates/vouch-cli/tests/mvp_joint_acceptance.rs)） | 全量重验、`§4.2` 单向依赖检查、`[assumptions].allowed` 白名单与依赖审计，确保未支持的证明、`@verify` 包装壳、`DomainCheck` 或 `resource_bound` 不会静默通过 |

### S0/K0 的退出条件

1. 在给定域内重放 `abs` 的歧义与错误实现反例。没有 Model 或 `src/` 时也能为守恒契约找到两个可见结果。输出域遗漏 `(1,3)` 时只能报告域内无解。
2. DEC-001/002 区分三种结算规则。DEC-003 触发提前拒绝。用纯候选重放，无需生产接口。
3. 对同一有限样本，`spec sum` 与显式展开的 Contract 产生一致结果。替换普通候选不改契约。候选与契约的变更分别报告。
4. 给共享定义加入单笔上限，三条 DEC 仍通过，`split_two` 在 `A=2,B=0` 上失败。禁止复用批内入账后，仅 DEC-001/002 翻转。
5. SIR 和 K0 对三个 DEC 分别计算，与期望一致。丢失提前返回、篡改期望、引入循环定义或错误的短路路径均不得取得有效证据。不得把单例证书提升为全称结论。
6. 区分同一个非确定性调用结果的两次引用和两次独立调用。后者在 Law 中须拒绝，不能归一化为恒真。

### 后续阶段的退出条件

- S1 对未回滚的 DEC-003 实现分别使用完整守卫、非负守卫和无守卫。三种写法都要产生同一条自动账本相等义务并抓到错误。
- S2 记录发布事件，验证隔离和回退。回退成功时仍保留对原始候选的反例，拒绝路径不得发布任何暂存状态。
- S2.2/K2.1 对 QF Alethe 证明重建后必须经小核复核；`trust` / `hole` / 未知规则、缺求解器与非 QF 义务返回 `Unknown`，篡改证明不得签发证书。
- S2.3/K2.2（`vcl-k2-v2`）要求跨函数 `Checked<T, P>` 满足谓词总性与拓扑无环，未证 `Checked::from_proved` 被小核准入与 `vouch codegen` fail-closed 拒绝，生成 Rust 通过私有字段与 `pub(super)` 封死外部伪造，且旧版 `vcl-k1-*` / `vcl-k2-v1` 证书一律以退出码 `4` 拒绝。
- 联合验收（T96–T100）：`local_diag` 区分并验证 `Falsified` / `ReachabilityUnknown` / `BoundedVerified` / `Unknown` 四类状态；`vouch gate` 实施非层级证据与 `§4.2` 单向依赖检查、`[assumptions]` 白名单及 `vouch.certs.lock` 篡改与 `--no-cache` 全量重验（退出码 `4`）；`vouch clarify` 在未显式传入 `--confirm-human` 时不落盘且禁止覆写既有裁决；`vouch codegen --target wasm` 产出零导入 `wasm32-unknown-unknown` 模块并在边界校验 `Checked<T, P>` 标量防伪；C11 Oracle 通过 `-Wshadow -Wconversion -Wframe-larger-than=512` 校验，且 `audit`/`gate` 显式披露 `resource_bound` 与整数表示依赖。
