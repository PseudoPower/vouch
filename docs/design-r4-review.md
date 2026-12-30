# Vouch 设计第四轮评审 · 打通原型落地的五处接口断层

本轮评审对象为 [架构 v3（2e2321b）](https://github.com/PseudoPower/vouch/blob/2e2321b781efa87e36c50e29b98ee63e35ea2b94/docs/mvp-architecture.md)，衔接 [R1](mvp-architecture-review.md)、[R2](design-r2-review.md) 与 [R3](design-r3-review.md)。采纳本轮建议后的设计见 [架构 v4](mvp-architecture.md)。

v3 已经把核心概念收拢到位：`contract` 负责定义对外允许的行为，`spec` 是确定性契约的语法糖，`model` 是可选候选，`DEC-002` 的闭合项求值成为小核签发的第一份证书。但把视角切到 **S0/K0 → S1/K1 动手写编译器与小核**，文档里还有五处从“数学描述”到“机械规则”的断层。

| 优先级 | 模块 | 评审意见 | 建议验收方式 |
| --- | --- | --- | --- |
| P0 | 语言与适配桥 | 纯函数 `contract` 与 `inout` 实现签名不同，缺少显式观察语法；普通有损包装会漏检“返回拒绝但改脏账本” | 引入带守卫的 `implements ... via` 观察子句，自动导出 `adapter_ok`，拦截未回滚的 `Rejected` |
| P0 | K0 小核准入 | 一阶 VCL 与示例中的 `for`、`let mut`、提前 `return`、捕获闭包及 `Map::get` 裸值假定存在断层 | 固定 K0 结构化 `fold_until` 与非逃逸闭包提升规则，统一 `Option` 全函数查询与域外不归约语义 |
| P1 | Spec Explorer | `law` 缺少逐输入与跨输入的机械切分规则；S0 无 SMT 时复用输入界做输出枚举会在合法输入上误报无解 | 按调用点归一化单点 `SirLaw`（含 `empty_batch`），分离输入/输出域推导，明确 S1 行为表探索依赖 SAT/SMT |
| P1 | `@nondet` 与 Witness | 候选行为写成函数 `f(x)` 排除了合法的运行期多解选择；大账本深拷贝与全量比较使隔离退化为 $O(N)$ | 用序列关系建模一般候选（`@deterministic` 收敛为函数）；MVS 集合采用结构共享或增量暂存隔离 |
| P2 | 工作流与 IR 边界 | 完整逐输入 Laws 与模型重复劳动；`SIR` 同时承担逻辑验证与目标代码生成，职责过重 | 明确“`contract` vs `spec` + 正交 Laws”选型准则；在 `SIR` 与多语言后端之间拆分可执行降级层 `VIR` |

下文的语法与规则为 v4 修订提案，数字结论附有仅依赖 Python 3 标准库的复现脚本。

## 1. 观察桥不能是有损投影：`implements ... via` 与 `adapter_ok`

v3 §2.1 的清结算契约是纯函数签名：

```rust
contract settle(before: Ledger, txs: List<Transfer>) -> Outcome
```

而 §2.4 的生产入口是可变值语义（MVS）签名：

```rust
pub fn settle_batch(inout ledger: Ledger, txs: List<Transfer>) -> Status
```

两者的参数模式和返回类型都不同。v3 在正文里用散文描述了映射关系（`Committed ⇒ Commit(ledger_after)`，`Rejected ⇒ Reject ∧ ledger_after = ledger_before`），并在 §2.3 的抽象 Laws 表里列了一条 `rollback_on_err`。这里有两个直接问题：

1. **违反单向依赖铁律。** `specs/` 不导入 `src/`，抽象契约层并不知道生产代码用了 `inout` 还是定义了 `Status`，`rollback_on_err` 无法在 `specs/settlement_laws.vch` 中写出。
2. **有损包装会静默吞掉状态污染。** 如果开发者或 AI 手写一层普通包装函数，把 `Status::Committed` 映射为 `Commit(ledger)`、把 `Status::Rejected` 映射为 `Reject`，那么在 `Rejected` 分支上，`ledger_after` 被直接丢弃了。

考虑一个非常典型、由 AI 生成原地净额结算时极易写出的缺陷实现：原地把每笔交易的差额累加到 `inout ledger`，遇到非法交易或最终出现负余额时直接 `return Status::Rejected`，**忘记恢复已修改的 `ledger`**。

沿用 [R2 的枚举域](design-r2-review.md)（3 个账户、期初余额 0–2、批次长度 0–3、12 种合法转账加 3 种非法转账，共 97,632 组输入）：

| 检查方式 | 检查结果 |
| --- | ---: |
| `DEC-001`、`DEC-002` 重放 | 全部通过 |
| 有损包装 `Rejected => Outcome::Reject` 对照 `settle_model` | **97,632 / 97,632 组全部一致（0 偏差）** |
| 返回 `Rejected` 时实际已改脏调用方 `ledger` 的输入 | **62,874 组**（纯合法交易域 50,895 组中占 36,630 组） |

因为 `Outcome::Reject` 本身不携带账本（它隐含了纯函数不修改入参的前提），所有抽象 Laws（守恒、必须提交、必须拒绝、逐账户差额、相邻交换、金额拆分）在有损投影后都会 100% 放行这份破坏账本的实现。

### 建议：在候选声明处引入带守卫的 `via` 观察子句

当候选函数与契约签名一致时，直接写 `implements C`，默认观察为恒等投影，`adapter_ok ≡ true`。当候选使用 `inout`、自定义状态码或携带内部诊断时，必须显式写出 `via` 子句：

```rust
pub enum Status { Committed, Rejected }

pub fn settle_batch(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(ledger),
        Status::Rejected if ledger == old(ledger) => Reject,
    }
{ /* 生产实现 */ }
```

这条语法同时解决了三个问题：

- **前端可做严格类型检查。** `settle(...)` 实参类型必须匹配契约输入，每个分支右侧必须匹配契约返回类型 `Outcome`，`via` 内部只能使用无副作用的 K0 准入表达式。
- **`adapter_ok` 由分支覆盖条件机械导出。** 上例中 `Status::Rejected` 带有守卫 `ledger == old(ledger)`，且没有兜底分支。编译器自动提取分支覆盖条件 `(status == Committed) ∨ (status == Rejected ∧ ledger == old(ledger))` 作为该候选的 `Obligation::AdapterOk`。未回滚的 `Rejected` 在反例重放、Witness 校验和证明义务生成中都会在 `adapter_ok` 处直接失败。
- **职责归位。** `specs/` 保持纯业务语义，不再混入实现层的 `rollback_on_err`；状态回滚成为 `settle_batch` 绑定契约时不可绕过的适配义务。

## 2. K0 一阶小核如何准入命令式 `total fn`

v3 §5.2 规定 VCL 采用**多类一阶项**，K0 只接受无环定义与内建有限结构迭代（`map`、`filter`、`fold`）。但文档中两段核心受检代码都使用了命令式或高阶特性：

- §2.4 `settle_model` 使用了带提前返回的 `for t in txs { if ... { return Reject; } }`，以及捕获外层变量 `id`、`txs` 的嵌套闭包；
- §6.3 `executes_to` 使用了 `let mut l = before; for t in steps { ... l.set(...); }`，并且先判断 `!l.contains(t.from)`，随后直接写 `let available = l.get(t.from); if available < t.amount`，隐含假定 `l.get` 返回裸 `Int` 而非 §5.2 所说的 `Option`。

在没有 SMT 和路径条件证明器的 K0 阶段：
1. 若没有从受限命令式子集到一阶 VCL 的确定性脱糖规则，K0 无法准入 `settle_model`，也就无法签发 `DEC-002` 的第一份证书；
2. 若 `Map::get` 是依赖路径前提 `l.contains(k)` 的部分解包运算，K0 无法自动消解该路径上的定义域义务。

### 建议：固定 K0 结构化脱糖规则与全函数优先约定

1. **有限循环降级为 `fold_until`。** 在 `total fn` 中禁止 `while` / `loop` 与一般递归（留给 K1 结构递归与下降度量），但允许在有限集合（`List<T>`，或按规范键序遍历的 `Map<K, V>`）上编写 `for` 循环、局部 MVS 变量 `let mut s` 和提前 `return r`。SIR → VCL 将循环体SSA 化后统一降级为一阶折叠算子：
   $$\text{Step}\langle R, S\rangle ::= \text{Continue}(S) \mid \text{Return}(R)$$
   每次迭代是纯一阶转移 $(S, \text{Elem}) \to \text{Step}\langle R, S\rangle$；一旦进入 `Return(r)`，后续元素原样透传 `Return(r)`。
2. **非逃逸闭包一阶提升。** 传给 `fold`、`map`、`filter`、`map_values` 的内联闭包不得逃逸或存入数据结构；SIR → VCL 将其提升为顶层私有纯一阶辅助函数，捕获的只读局部变量作为显式值参数传入。
3. **部分运算采用“全函数欠定义 + SIR 独立域义务”。**
   - 容器查询优先使用全函数签名 `Map::get(k) -> Option<V>`，通过模式匹配 `match (l.get(t.from), l.get(t.to))` 取值。这样 `executes_to` 在 K0 即为零部分运算的纯全函数。
   - 裸下标、整数除法与取模在 VCL 中保持为二值一阶逻辑下的**欠定义全函数符号**：定义域内按算术/列表公理归约；定义域外（如 `div(1, 0)`）**无归约规则**（保持中性项，不崩溃，也不赋予 `0` 等任意默认值）。
   - 短路布尔运算 `a && b`、`a || b` 在 VCL 中统一表示为受保护分支 `if a then b else false` / `if a then true else b`；`EvalEq` 先归约条件，未命中分支不触发求值卡死，SIR 则在路径条件 `a` 下为 `b` 生成独立的 `DomainCheck` 义务。无未决 `DomainCheck` 是 `total fn` 进入逻辑定义环境的前提。
4. **脱糖对审计透明。** `SIR → VCL` 的脱糖与闭包提升位于可信基内，因此 `vouch audit --show` 打印的必须是脱糖后小核实际检查的 VCL 一阶定义与命题，并通过 SIR 命令式解释器与 VCL `EvalEq` 的持续双算交叉校验。

## 3. `SirLaw` 归一化与 S0/S1 `probe` 的搜索边界

### 3.1 单点与多点 Law 的机械切分

`ensures |y| ...` 直接绑定输出变量 `y`，而 `law` 通过调用抽象契约 `settle(...)` 书写。除了 `settle(before, txs)` 这种原样转发参数的写法，§2.3 还有 `empty_batch`：

```rust
law empty_batch(l: Ledger) for settle {
    settle(l, []) == Commit(l)
}
```

`empty_batch` 只调用了一次 `settle`，但第二个实参是常量 `[]` 而非自由参数 `txs`。从语义上看，它只约束 `txs == []` 这一类单点输入，理应进入 S0 的逐输入 `probe`。前端应按抽象目标 `C` 的调用点作机械切分：

- **0 次调用 `C`**：前端静态报错（`law for C` 未约束目标契约）。
- **单一调用点 `C(e(u))`**（或多次完全同参的 `C(e(u))`）：归入逐输入关系 $R_C(x, y)$。
  - 若 `e(u)` 是契约入参的双射变量元组（如 `settle(before, txs)`），直接替换 `C(x)` 为 `y`：`G(x) ⇒ body[y / C(x)]`；
  - 若 `e(u)` 是构造子特化或表达式（如 `settle(l, [])`），归一化为带守卫的单点约束 `∀u. (P_C(e(u)) ∧ G(u) ∧ x == e(u)) ⇒ body[y / C(e(u))]`（构造子模式如 `(l, [])` 可直接模式匹配求值，无需反搜 `u`）。
- **两个及以上潜在不同参数的调用点**（如 `swap_neighbors`、`split_two`）：归入跨输入超性质 $H_C(f)$。S0 在 `check` 中对候选模型直接求值两次调用；S0 `probe` 跳过它们并显式标记 `LocalCandidate(omitted = [...])`。

### 3.2 输出域推导与 S1 行为表求解

S0 不接 SMT，靠有界枚举实现逐输入 `probe`。这要求**输入域与输出域不仅在报告中分列，在生成器里也必须按类型独立推导**：

- 在前文的 97,632 组清结算输入中，期初余额均取自 `0..=2`，共有 14,265 组输入在 `settle@v1` 下应当成功提交。如果 `probe` 直接复用输入整数界 `0..=2` 去枚举输出账本余额，其中 **6,570 组（占全部成功批次的 46.1%）** 因为至少一个账户收款后余额升至 `3..=6`，会在输出域内找不到任何合法的 `Commit` 解，从而把完备一致的契约误判为“该输入无解”。
- 反之，将输出账本的键集设为“输入键集（可选加 1 个新键以检测越权开户）”，将输出余额范围按输入总和放宽到 `-1..=sum(before)`（`-1` 足以暴露漏写 `nonnegative_after` 的负余额歧义，上界 `6` 覆盖全部守恒非负分配），每个输入至多只需扫描 $1 + 8^3 = 513$ 个候选输出，且找到第二个合法解即可提前终止。
- 但这种纯枚举只适合**小值域输出的单点 `probe`**。对于 `@nondet contract plan(...) -> List<Transfer>`，即便在 4 账户、金额 `1..=2`、长度 `0..=3` 的微缩域上，候选输出列表也有 $1 + 24 + 24^2 + 24^3 = 14,425$ 条，金额放到 100 时立刻膨胀到 $1.73 \times 10^9$ 条；对于 S1 的跨输入“有限行为表探索”（`∃f₁, f₂`），即便固定期初账本 `(2, 0, 0)`、仅看长度 `0..=2` 的 157 个批次，函数表空间也是 $513^{157} \approx 10^{425}$。因此文档应明确：**S0 纯枚举仅覆盖单点小输出域 `probe`；大输出结构与 S1 有限行为表探索必须编码为 SAT/SMT 约束求解，不能靠暴力枚举函数表**。

<details>
<summary>复现实验：有损观察漏检、K0 `fold_until` 双算与输出域边界（Python 3，仅使用标准库）</summary>

```python
from itertools import permutations, product

ACCTS = (0, 1, 2)
VALID_TXS = [(a, b, n) for a, b in permutations(ACCTS, 2) for n in (1, 2)]
ALL_TXS = VALID_TXS + [(0, 1, 0), (0, 0, 1), (0, 3, 1)]  # 零金额、自转、未知账户

def ok_tx(n_accts, t):
    a, b, n = t
    return n > 0 and a != b and 0 <= a < n_accts and 0 <= b < n_accts

def fold_until(xs, init, step):
    tag, val = "Continue", init
    for x in xs:
        if tag == "Continue":
            tag, val = step(val, x)
    return tag, val

def settle_imperative(before, txs):
    for t in txs:
        if not ok_tx(len(before), t):
            return None
    after = list(before)
    for a, b, n in txs:
        after[a] -= n
        after[b] += n
    return tuple(after) if min(after) >= 0 else None

def settle_vcl_k0(before, txs):
    tag, val = fold_until(
        txs, (), lambda _, t: ("Continue", ()) if ok_tx(len(before), t) else ("Return", None)
    )
    if tag == "Return":
        return val
    after = tuple(
        bal
        + fold_until(txs, 0, lambda acc, t, i=i: ("Continue", acc + (t[2] if t[1] == i else 0)))[1]
        - fold_until(txs, 0, lambda acc, t, i=i: ("Continue", acc + (t[2] if t[0] == i else 0)))[1]
        for i, bal in enumerate(before)
    )
    return after if all(b >= 0 for b in after) else None

def settle_batch_no_rollback(ledger, txs):
    for t in txs:
        if not ok_tx(len(ledger), t):
            return "Rejected"
        a, b, n = t
        ledger[a] -= n
        ledger[b] += n
    return "Rejected" if min(ledger) < 0 else "Committed"

# DEC-001 与 DEC-002：有损包装全部放行，命令式模型与 K0 折叠模型结果一致
for before, txs, exp in [
    ((1, 0, 0), [(1, 2, 1), (0, 1, 1)], (0, 0, 1)),
    ((0, 0), [(0, 1, 1), (1, 0, 1)], (0, 0)),
]:
    assert settle_imperative(before, txs) == settle_vcl_k0(before, txs) == exp
    work = list(before)
    st = settle_batch_no_rollback(work, txs)
    assert (tuple(work) if st == "Committed" else None) == exp

total = k0_mismatch = lossy_diff = via_failures = commits = narrow_oob = 0
for before in product(range(3), repeat=3):
    for k in range(4):
        for txs in product(ALL_TXS, repeat=k):
            total += 1
            expected = settle_imperative(before, txs)
            k0_mismatch += (expected != settle_vcl_k0(before, txs))
            if expected is not None:
                commits += 1
                narrow_oob += (max(expected) > 2)
            work = list(before)
            status = settle_batch_no_rollback(work, txs)
            lossy_obs = tuple(work) if status == "Committed" else None
            lossy_diff += (lossy_obs != expected)
            adapter_ok = (status == "Committed") or (status == "Rejected" and tuple(work) == before)
            via_failures += (not adapter_ok or lossy_obs != expected)

assert (total, k0_mismatch, lossy_diff, via_failures, commits, narrow_oob) == (
    97632, 0, 0, 62874, 14265, 6570
)
print(total, k0_mismatch, lossy_diff, via_failures, commits, narrow_oob)
```

</details>

## 4. `@nondet` 的关系语义与大状态 Witness 隔离协议

1. **一般候选应建模为输入到可见结果的序列关系。**
   v3 §1.4 用单值函数 `f(x)` 表示候选行为。但对于 `@nondet contract plan` 这类多解接口，生产实现可能采用多线程工作窃取、带随机种子的启发式搜索或依赖宿主哈希桶顺序的贪心算法，并在出口挂载 `@verify(witness = executes_to, fallback = greedy_plan)`。此时同一进程对完全相同的输入 `x` 连续调用两次 `plan(x)`，可能返回两份不同但均满足 `executes_to` 的清单。
   建议把候选的可见行为一般地定义为关系 $B \subseteq X \times Y$（要求在 $P_C(x)$ 内总有输出，且 $\forall (x, y) \in B.\ P_C(x) \Rightarrow y \in S_C(x)$）：
   - 在 `@nondet` 下，不要求 $B$ 单值，调用方也不能假定 `plan(x) == plan(x)`；
   - 在默认 `@deterministic` 下，额外要求 $(x, y_1) \in B \land (x, y_2) \in B \Rightarrow y_1 = y_2$，关系 $B$ 退化为全函数 $f: X \to Y$，跨输入超性质 $H_C(f)$ 随之获得良好定义。

2. **大状态 `inout` 的 Witness 隔离不能退化成 $O(N)$ 全量拷贝。**
   v3 §6.2 讨论了 $N$ 个账户、$M$ 笔交易下的校验复杂度，同时要求“保存原始输入，在隔离副本或暂存变更集上运行候选”，并在拒绝路径保证 `ledger == old(ledger)`。若账本有 $N = 10^6$ 账户而单批仅 $M = 100$ 笔交易，每次调用前深拷贝整张 `Map` 或在 `Rejected` 时逐键比较两张百万级 `Map`，单次隔离开销就是 $O(N)$，会直接抹平快速实现相比 $O(NM)$ 模型的工程收益。
   建议明确 MVS 容器的运行期与代码生成契约：逻辑上保持值语义，底层对受 Witness 保护或需回滚核验的 `Map` / `List` 采用**持久化结构共享（CoW / HAMT）或事务增量覆盖层（Delta Overlay）**。这样入口建快照为 $O(1)$，批次内修改 $M$ 个键仅产生 $O(M \log N)$ 或 $O(M)$ 的增量节点，校验失败丢弃暂存为 $O(1)$，`ledger == old(ledger)` 只需核对暂存写集或版本根指针，把隔离开销严格控制在批次改动规模内。

## 5. 工作流选型与 `SIR` / `VIR` 双层中间表示

### 5.1 避免把同一套算法写成“模型 + 逐输入 Laws”双份副本

在 §2.3 中，为了说明纯抽象 `contract` 不依赖模型也能钉死语义，文档补齐了 `must_commit`、`must_reject` 和 `account_delta`。但写出 `V`、`B(a)` 和 `F` 的工作量与直接写 `settle_model` 几乎同构。面向实际用户和 AI 工作流时，建议明确区分两种高性价比路线：

- **验证比构造简单（如 `sort`、`plan`）**：始终保持抽象 `contract` + `ensures`，无需维护参考模型；
- **业务规则本身是确定性计算流程（如 `settle`）**：前期用欠约束 `contract` 配合 `probe` / `clarify` 逼出关键裁决（`DEC-001`、`DEC-002`）；规则拍板后，可直接写成 `spec`（或选定参考模型），**不必再用逐输入谓词重写第二遍等价公式**，而是把精力放在 `conservation`、`swap_neighbors`、`split_two` 这类**不共享辅助谓词、低复杂度的正交代数 Laws** 上，用最小维护成本防住共同错误。

### 5.2 在 `SIR` 与多语言后端之间拆出可执行降级层 `VIR`

v3 §4.1 让 `SIR` 直接驱动 `Rust / WASM 代码生成`。随着后续考虑多语言后端（例如核心业务模块既要产出 Rust/WASM，也可能嵌入 Go、TypeScript 或 JVM 服务），单层 `SIR` 会同时背负两套互相冲突的需求：

- **验证侧（Spec Explorer、Falsifier、Prover、`SIR → VCL`）** 需要数学值语义、任意精度 `Int`、量词、抽象无体 `contract`、`via` 关系和证明义务；
- **执行与代码生成侧** 只需要可执行函数体、已织入的 Witness/Fallback 包装壳、显式的 CoW/增量暂存操作、带溢出检查的机器整数或大数映射，以及确定性内存/序列化布局，所有量词、抽象 Laws 和证明项都应在此前剥离。

建议在架构上确立 **`SIR`（规约与验证 IR）→ `VIR`（Verified Execution IR，可执行降级 IR）→ 目标语言后端** 的双层边界：

1. **S0 / K0 只实现 `SIR` 与 `VCL`**，打通前端、解释器、`probe`、`DEC` 双算，不提前背负后端代码生成复杂度；
2. **S1 / S2 引入精简的 `VIR`**，专门承接 MVS 存储复用/CoW 暂存分析、Witness 包装壳织入和算术表示检查，首版从 `VIR` 生成安全 Rust（及 WASM），后续新增其他语言后端只需对接 `VIR`，不会反过来污染验证语义与小核翻译桥。
