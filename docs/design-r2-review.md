# Vouch 设计第二轮评审 · 接上 Spec-First 与可信小核的断点

评审对象为 [MVP 架构设计 v2](mvp-architecture.md)（基线 `1cc401d`）。上一轮意见见 [MVP 架构评审](mvp-architecture-review.md)。

v2 把两条主线都立起来了：**Spec-First 工作流**负责在实现之前钉死业务语义，**可信小核**负责让 `Proved` 不依赖生产者的可信度。两条线同样重要，各自都还有一个断点。

- **Spec-First 线**：laws 是对着可执行模型写的，所以在模型出现之前，`vouch probe` 找不到可以探测的对象。
- **可信小核线**：文档没有定义小核检查哪一种逻辑，也没有说明 `.vch` 里的 `pure fn` 怎样进入这个逻辑。任何不终止的规约函数都能借此证出 `⊥`。

两条线可以在一处自然汇合：**DEC 重放本质上是对闭合项求值，它可以作为小核的第一份证书**（§2.4）。

| 优先级 | 主线 | 评审意见 | 建议验收方式 |
| --- | --- | --- | --- |
| P0 | Spec-First | laws 绑定在模型上，无模型阶段的 probe 没有对象 | 只给 contract + laws，probe 报出 laws 漏掉的逐账户正确性与必须拒绝条件 |
| P0 | 可信小核 | 小核的逻辑与语义桥未定义，不终止的 `pure fn` 可证 `⊥` | 小核拒绝准入 `f(x) = f(x) + 1`，并能独立确认 DEC-002 在模型上成立 |
| P1 | 两者 | 信任账本把模型层证明记在实现名下，可信基未列出 | 实现层每条性质同时列出模型层证据、实现↔模型证据和额外可信基 |
| P1 | Spec-First | `Reject` 不带原因，错误类型的可观察性没有定义 | 显式声明 `obs`，或由 probe 逼出拒因优先级的裁决 |
| P1 | 可信小核 | 清结算示例里的 Witness 不划算，还引入了额外的归纳义务 | 护甲示例换成 `@nondet` 且验证便宜的问题 |
| P2 | 工程 | `src/` 与 `verify/witnesses/` 循环依赖，示例引用了未定义符号 | 增加第 4 条依赖铁律，示例可通过前端检查 |
| P2 | 路线 | M0 范围过大，M2 的证明需要归纳却没有排期 | 改为 Spec 轨与小核轨并行推进 |

下文的语法、命令和报告均为设计提案。数字结论附有可复现脚本。

## 1. Spec-First 线：让 probe 在模型之前就有对象

### 1.1 laws 写成了模型的镜像

v2 §1.3 的渐进路径是"几行 laws → probe 逼出 DEC → 沉淀 model"。但 §3.2 的三条 laws 都在调用 `settle_spec`。如果模型还没写，laws 就无法表达；如果模型已经写好，`settle_spec` 是带函数体的 `@deterministic pure fn`，天然单值，probe 不可能报出歧义。

这三条 laws 还存在两个反方向的问题：

- **作为模型的性质，它们偏于同义反复。**`must_commit_when_valid_and_solvent` 的三个前提正是模型 `Commit` 分支的判定条件，展开定义即可证完。`order_independent` 在 `net_delta` 的写法下同样近乎平凡。
- **作为独立规约，它们又不够。**把 `settle_spec` 换成一个只受 laws 约束的抽象函数 `settle`，下列结果都满足三条 laws：

| 输入 | laws 允许的结果 | 漏掉的业务要求 |
| --- | --- | --- |
| `A=1, B=0`，`A→B 1`（合法且资金充足） | `Commit(A=0, B=1)`、`Commit(A=1, B=0)`、`Commit(A=2, B=−1)` | 逐账户余额正确、提交后非负 |
| `A=0, B=0`，`A→B 1`（资金不足） | `Reject`、`Commit(A=−1, B=1)` | 资金不足时必须拒绝 |
| `A=1, B=0`，`A→A 1`（自转） | `Reject`、任意总额为 1 的 `Commit` | 非法交易必须拒绝 |

守恒只约束总额，必须成功条件只约束"何时不能拒绝"。laws 本应是独立于模型、用来检验模型的第二条腿，现在实际上全部依赖模型来定义。

### 1.2 建议：引入抽象 `contract`，模型只是它的一个候选实现

```rust
// specs/settlement_contract.vch —— 无模型阶段即可 probe
contract settle(before: Ledger, txs: List<Transfer>) -> Outcome
    requires all_non_negative(before)

// specs/settlement_laws.vch —— laws 只引用抽象的 settle
law conservation for settle(before, txs) {
    match settle(before, txs) {
        Outcome::Commit(after) => total_balance(after) == total_balance(before),
        Outcome::Reject        => true,
    }
}

// specs/settlement.vch —— 模型声明自己实现了哪个 contract
@deterministic
pub pure fn settle_spec(before: Ledger, txs: List<Transfer>) -> Outcome
    implements settle
{ /* 同 v2 */ }
```

三个确定性原语的输入随之变得清晰：

| 原语 | 输入 | 输出 |
| --- | --- | --- |
| `vouch probe` | contract + laws + 已批准的 DEC | 两个都满足全部约束、可观察结果却不同的候选，或者没有任何允许结果的合法输入 |
| `vouch check`（模型层） | model + laws + DEC | 模型违反某条 law 或某个 DEC 的最小反例 |
| `vouch diff --semantic` | 实现同一 contract 的两个 model | 三类行为差异，以及翻转的 DEC |

按 §1.1 的表格，probe 会依次逼出"逐账户余额""资金不足必须拒绝""非法交易必须拒绝"三条 laws。补齐之后，laws 才真正能独立地审查模型。这也正是 v2 第 ① 步演示需要的载体。

### 1.3 probe 需要为跨输入的性质定义语义

v2 §5.1 的歧义公式 `P(x) ∧ R(x, y₁) ∧ R(x, y₂) ∧ obs(y₁) ≠ obs(y₂)` 只适用于逐输入的关系。`order_independent` 关联两个输入，是一条超性质（hyperproperty），无法写成单个 `R(x, y)`。

建议把 probe 的语义定义为：**存在两个函数 `f₁`、`f₂`，都满足全部 laws 和 DEC，却在某个 `x` 上给出不同的 `obs`**。在有限输入域上，可以把 `f` 表格化后做模型搜索（类似 Alloy 的 SAT 编码）。可行性检查 `∃x. ∀y. ¬R(x, y)` 含有量词交替，同样只在有界域上才实际可解。

M0 可以先只把逐输入的 laws 放进 probe，超性质留给模型层的 `check`，并在报告中注明这一限制。

### 1.4 `Reject` 不带原因：既是漏洞，也是现成的演示素材

模型只返回 `Reject`，实现却区分 `InvalidTx` 和 `InsufficientNetFunds`，Witness 还要求给出违规交易或负余额账户。所以错误类型完全不受规约约束，调用方若依赖它，就是在依赖未验证的行为。

如果把拒因加入 `Outcome`，马上会出现两个需要业务裁决的问题。下表基于有界枚举：三个账户，初始余额 0–2，每批 0–3 笔交易，交易取自 12 种合法转账和 3 种非法转账（金额为 0、自转、未知账户），共 97,632 组输入。拒因取"第一笔非法交易本身"，否则取"编号最小的负余额账户"。

| 问题 | 最小例子 | 受影响输入 |
| --- | --- | --- |
| 拒因优先级：非法交易与资金不足同时成立时报哪一个 | `A=B=C=0`，`[A→B 1, A→B 0]` | 27,864 |
| 顺序相关：多笔非法交易时报哪一笔 | `A=B=C=0`，`[A→B 0, A→A 1]` 与其逆序 | 6,642 组输入与其某个排列的结果不同 |

第二行意味着，一旦拒因带上具体交易，v2 的 `order_independent` 就会被直接违反。这有两种处理方式：

1. 在 v1 中显式声明 `obs = (是否提交, 最终账本)`，错误类型不可观察，实现的 `SettleErr` 仅作诊断用途；
2. 把拒因纳入 `Outcome`，由 probe 产出 DEC-003（拒因优先级）和 DEC-004（多笔非法交易时的报告规则），并相应修改 `order_independent`。

两种都可以，关键是必须二选一，并写进规约。

<details>
<summary>复现有界枚举（Python 3，仅使用标准库）</summary>

```python
from collections import Counter
from itertools import permutations, product

ACCTS = (0, 1, 2)
TXS = [(a, b, n) for a, b in permutations(ACCTS, 2) for n in (1, 2)]
TXS += [(0, 1, 0), (0, 0, 1), (0, 3, 1)]  # 金额为 0、自转、未知账户

def ok(t):
    a, b, n = t
    return n > 0 and a != b and a in ACCTS and b in ACCTS

def after_of(before, txs):
    after = list(before)
    for a, b, n in txs:
        after[a] -= n
        after[b] += n
    return after

def spec_reason(before, txs):
    for t in txs:
        if not ok(t):
            return ("Reject", "InvalidTx", t)
    after = after_of(before, txs)
    neg = [a for a in ACCTS if after[a] < 0]
    return ("Reject", "NegativeAcct", neg[0]) if neg else ("Commit", tuple(after))

stats = Counter()
for before in product(range(3), repeat=3):
    for k in range(4):
        for txs in product(TXS, repeat=k):
            stats["inputs"] += 1
            r = spec_reason(before, txs)
            if any(spec_reason(before, list(p)) != r for p in set(permutations(txs))):
                stats["order_dependent"] += 1
            wf = [t for t in txs if ok(t)]
            if len(wf) < len(txs) and min(after_of(before, wf)) < 0:
                stats["two_reasons"] += 1
print(stats)  # inputs 97632, two_reasons 27864, order_dependent 6642
```

</details>

## 2. 可信小核线：先定义小核检查什么

### 2.1 缺少的是一份"小核规约"

v2 M2 写的是"cvc5 生成 Alethe Proof → Carcara / `<3k` 行独立小核"。Carcara 是 Alethe 的证明检查器，它本身不是那个 `<3k` 行的小核；两者是二选一还是串联，文档没有说明。更根本的问题是：**小核所检查的逻辑、证明项格式和推理规则都没有定义。**

建议先写一份独立的 **Vouch Core Logic（VCL）** 规约，作为小核唯一的语义依据。一个可行的最小形态是：

| 组成 | 内容 | 备注 |
| --- | --- | --- |
| 项语言 | 多类一阶逻辑；`Int` 为任意精度整数；struct / enum / `List` / 有限 `Map` 为代数数据类型 | 与 SIR 的值类型一一对应 |
| 定义扩展 | `pure fn` 只能以定义方程的形式准入，且必须先通过终止性检查（§2.2） | 不允许私加公理，与铁律 3 一致 |
| 推理规则 | 等式重写、定义展开、情况分析、`List` / `Nat` 上的结构归纳 | 规则总数控制在几十条以内 |
| 算术判定 | 线性整数算术步骤携带证书（例如 Farkas 系数），由小核复核 | 消除 v2 账本中"依赖 `Int` 算术公理"这一条 |
| 求值 | 闭合项可以直接归约求值 | 用于 DEC 重放（§2.4） |

这样分工就清楚了：cvc5 的 Alethe 证明负责无量词部分，再重建为 VCL 步骤；归纳和引理由 `.vpf`（AI Proof Agent 或人工）提供；小核只检查 VCL 证明项。`<3k` 行的目标落在 VCL 检查器上才有意义。

### 2.2 不终止的 `pure fn` 是小核的可靠性漏洞，不只是资源问题

v2 红线 4 把终止性当作资源性质：未证终止的函数标为 `Unknown`。但对规约层而言，问题严重得多：

```rust
pub pure fn f(x: Int) -> Int { f(x) + 1 }
```

如果 `f` 以定义方程 `f(x) = f(x) + 1` 准入逻辑，两边相减立刻得到 `0 = 1`。此后任何定理都能"证明"。所以建议把这一条从红线 4 中拆出来，单列为一条铁律：

- 凡被 `specs/`、laws、Witness Checker 引用的 `pure fn`，必须由小核检查终止性（结构递归或显式度量）后才能准入为方程；未通过检查的只能作为不透明符号。
- 部分运算（`Map` 取不存在的键、`List` 下标越界、除以零）必须在 VCL 中有确定的全函数语义，并且与 SIR 解释器、代码生成保持一致。`check_settle_outcome` 里的 `txs[index]` 依赖 `index < txs.len()` 的短路求值，这一点也要在 VCL 中表达出来。

### 2.3 翻译层在可信基内，脱糖打印必须从小核侧出发

SIR → VCL 的翻译属于可信基。红线 2 的"无糖命题打印"要真正防住"想证 P、实际证了 Q"，就**必须打印小核实际检查过的 VCL 项**，而不是打印 SIR。否则翻译层的 bug 恰好落在盲区里。

同时，Falsifier 的 SIR 解释器与 VCL 的求值语义是两份独立实现，需要持续对拍（§2.4 正好提供了样本）。

### 2.4 汇合点：DEC 重放就是小核的第一份证书

`settle_spec(DEC_002.input) = DEC_002.expect` 是一个闭合命题，可以由小核通过求值直接确认。这带来三个好处：

1. 模型层的 DEC 证据可以从 `Tested` 升为 `Proved`（求值证明）。对实现而言，DEC 仍然是测试或运行时证据。
2. 小核在第 1–2 周就有真实的输入，无需等待 SMT 重建。
3. 每次 DEC 重放都由解释器和小核各算一遍，顺带对拍两份语义（§2.3）。

### 2.5 归纳绕不开，需要排进路线

- `law::conservation` 对 `settle_spec` 成立，需要证明 `Σ_acct net_delta(txs, acct) = 0`，这要求对 `txs` 做归纳，并用到有限 `Map` 求和的交换引理。
- `check_settle_outcome` 用 `linear_net_delta`，模型用 `filter/map/sum`，两者等价同样需要归纳。

SMT 求解器不会自动做归纳，所以 M2 的验收标准"全分支可靠性获得 `Proved`"实际依赖一套 `List` / `Map` 折叠引理库。建议把这套引理作为小核的标准前置库，用 `.vpf` 写出并由小核检查。

### 2.6 清结算示例里的 Witness 不划算

当规约可执行且计算便宜时，最好的 Checker 就是规约本身：`(res, after) == settle_spec(before, txs)`。它的正确性按定义成立，只需信任求值。v2 的 `check_settle_outcome` 在 `Commit` 分支里本质上是在重算净额，与直接运行规约的复杂度相同，还额外引入了 §2.5 的归纳义务；fallback 又直接调用参考实现。

Witness 真正划算的条件是：规约**非确定**（`@nondet`），或**计算昂贵而验证便宜**，或**根本不可执行**（含无界量词）。建议：

- 清结算主线改用差分运行时检查，即实现结果与 `settle_spec` 结果对比。
- 护甲示例换成"给出一份可逐笔执行的划转清单"：声明 `@nondet(obs = 净头寸)`；Witness 检查清单中每笔划转金额为正、净头寸与输入一致、逐笔执行时中间余额非负。"笔数尽量少"只作为优化目标，不进入保证范围。这个例子同时补上了 v2 中 `@nondet(obs = ...)` 缺少示例的问题。

## 3. 信任账本：证据要按层组合

v2 §4.2 的表头写的目标是 `settle_batch`，但 `conservation: Proved` 证明的对象是 `settle_spec`。对实现来说，这实际上是"模型层 `Proved` ∘ 实现↔模型 `RuntimeChecked`"的复合证据。`must_commit_when_valid` 同理。这恰恰是账本本来要杜绝的过度断言。

建议实现层的每条性质都拆成三列：

| 性质（`settle_batch`） | 模型层证据 | 实现↔模型证据 | 额外可信基 |
| --- | --- | --- | --- |
| DEC-001、DEC-002 | `Proved`（小核求值） | 每次调用经差分检查 | 包装壳、codegen |
| 资金守恒 | `Proved`（依赖 §2.5 引理） | 同上 | 同上 + fallback 即 `settle_spec` |
| 不错误拒绝 | `Proved`（定义展开） | 同上 | 同上 |
| 失败回滚 | — | 由包装壳协议保证 | 包装壳"未验不提交"的实现 |
| 资源内返回 | `Unknown` | `Unknown` | — |

账本的"额外可信基"一栏至少要能列出：SIR → VCL 翻译、SIR → Rust 代码生成、生成的包装壳、fallback、rustc，以及规约中 `Int` 与实现中机器整数之间的精化（对应 SIR 中的 `UncheckedOp` 义务）。MVP 阶段不必消除它们，但必须如实列出。

另外，v2 同时在 `src/` 的 `@verify(properties = {...})` 和 `vouch.toml` 里声明证据门槛，形成两份事实源。建议只保留 `vouch.toml` 一处，`src/` 保持干净。

## 4. 工程细节

- **循环依赖**：`src/settlement_fast.vch` 从 `verify::witnesses` 导入 `SettleWitness`，而 `check_settle_outcome` 又使用定义在 `src/` 中的 `SettleErr`。建议把对外的接口类型放进 `specs/`，并新增第 4 条依赖铁律：**`verify/witnesses/` 只能 import `specs/`**。
- **未定义符号**：`is_permutation`、`linear_net_delta`、`verify_all_txs_and_deltas`、`settle_reference_impl` 都没有定义。建议在 M0 中让示例本身通过前端检查，示例即测试。
- **v1 → v2 的 DEC 翻转**：已核对，DEC-001 中账户 2、DEC-002 中账户 1 的总出账都超过了期初余额，v2 下两例均翻转，与文档一致。

## 5. 路线：Spec 轨与小核轨并行

v2 的 M0 在两周内要交付 parser、SIR、有界枚举、SMT、probe、diff、DEC 重放和账本，第 ④ 步还用到了实现层。小核要等到第 5–6 周才出现，而且其中最难的归纳部分没有排期。既然两条线同样重要，建议从第 1 周起并行推进：

| 周期 | Spec 轨 | 小核轨 |
| --- | --- | --- |
| Week 1–2 | **S0**：`contract` + laws + DEC 的解析与 SIR；只做有界枚举，不接 SMT；probe 与 `diff --semantic`。第 ④ 步用第二个"逐笔扣款"模型代替 `src/` | **K0**：VCL 规约文档；闭合项求值；`pure fn` 的终止性检查与定义准入；DEC 重放由解释器与小核双算 |
| Week 3–4 | **S1**：MVS `inout`、Fuzz 与 Shrinking、`corpus/`、Rust/WASM 转译 | **K1**：结构归纳与线性算术证书；`List` / `Map` 引理库；用手写 `.vpf` 证明 `settle_spec` 的资金守恒 |
| Week 5–6 | **S2**：差分运行时检查与包装壳；`@nondet` 划转清单的 Witness | **K2**：cvc5 Alethe 重建为 VCL；Witness Checker 的全分支可靠性证明；`audit --show` 打印 VCL 项 |
| Week 7–8 | **M3**：盾喂矛、按性质门禁、`vouch clarify` | （同 M3） |

建议新增的小核验收标准：

1. 小核拒绝准入 `f(x) = f(x) + 1`；
2. DEC-001、DEC-002 在 `settle_spec` 上由小核求值确认，且与解释器结果一致；
3. `vouch audit --show conservation` 打印的是小核实际检查过的 VCL 命题；
4. 故意破坏一个线性算术证书时，小核拒绝整份证明。

上一轮评审问的是：在 AI 写出第一行实现之前，Vouch 能否帮业务负责人发现并回答 DEC-002？这一轮建议再加一个问题，问小核：**在不信任 SMT、不信任 AI、不信任缓存的前提下，它能否独立确认 DEC-002 在模型上成立，同时拒绝一个永不终止的规约函数？**
