# Vouch 设计第三轮评审 · 从 Spec-First 到 Contract-first

本轮回应 [R2 评审](design-r2-review.md)，评审基线为 [架构 v2（1cc401d）](https://github.com/PseudoPower/vouch/blob/1cc401d55f8f87bf686a09610d9a38578b17de66/docs/mvp-architecture.md)。采纳后的设计见 [架构 v3](mvp-architecture.md)。下文的实验使用 Python 模拟，Vouch 语法和工具仍在设计阶段。

**接受 R2 的两个 P0。** 在写模型之前，开发者需要一份能独立提问的契约。在把可执行代码当作数学定义之前，小核需要判断这段代码能否安全地进入逻辑。两者共同决定 Vouch 究竟能为哪一句话提供证据。

## 1. 对 R2 的处理

| R2 意见 | 本轮判断 | 对设计的影响 |
| --- | --- | --- |
| §1.1–1.3 · 缺少抽象契约 | 采纳，并允许完全省略 Model | `contract` 表示允许的行为。逐输入约束和跨输入性质分别处理 |
| §1.4 · 拒因可见性 | 采纳 | 结算 v1 对外只返回提交结果与完整账本，拒因留在内部。公开拒因须改契约版本 |
| §2.1–2.5 · 逻辑准入、闭合项、归纳 | 采纳，缩小首版范围 | 先规定 VCL 的值、归约、定义准入及证书边界。先验 DEC，再做归纳和外部证明重建 |
| §2.6 · 替换 Witness 示例 | 采纳新示例，修正复杂度判断 | 小规模结算可对拍，大规模保留线性校验选项。用划转清单展示多解 |
| §3 · 证据分层 | 采纳，补上无模型路径 | 区分直接满足契约、经模型传递、单次运行检查。发布门槛只放在 `vouch.toml` |
| §4 · 依赖与示例 | 采纳 | 公开类型放在 `specs/`，Checker 只能依赖 `specs/`。示例通过前端检查列为未来验收项 |
| §5 · 双轨路线 | 采纳交付顺序，暂不承诺八周全部完成 | 两轨共用 DEC、反例与语义测试，以可检查的退出条件排期 |

## 2. 哪个行为算错？

假定两个实现都通过了全部 Laws 和 DEC，却给出了不同答案。要判断差异是否为缺陷，先问一件事，**谁有权定义允许的结果？**

建议把选择留在声明处。以下两种写法都只需要维护一份业务定义。

### B · 用契约约束结果

```rust
contract sort(xs: List<Int>) -> List<Int>
    ensures |ys| nondecreasing(ys)
    ensures |ys| same_multiset(xs, ys)
```

这里 `nondecreasing` 要求任意相邻元素非降，`same_multiset` 要求每个整数出现次数相同。对整数列表，这两条已经唯一确定答案。团队可以直接验证实现满足它们，不必再写一个参考排序算法。若另外写出 `sort_model implements sort`，它也是需要受检的候选。

### A · 用可执行定义写出唯一结果

```rust
spec sum(xs: List<Int>) -> Int {
    xs.fold(0, |acc, x| acc + x)
}
```

把 A 展开成 B。设准入后的函数体为 `M`，对外契约就是 `R(x, y) ≡ y = M(x)`。函数体给出了唯一的允许结果。这份语法糖让工程师保留写参考实现的习惯，探针、验证器和审计仍然只处理一种契约语义。

这一区别必须体现在代码审查中。

- 改写 `implements sort` 的候选模型，只要满足原契约，业务规则保持不变。两个候选在确定性契约下分歧时，检查契约是否漏约束、候选是否违规、证据是否充分。
- 改写 `spec sum` 的函数体就是修改规约定义。即使作者认为只是性能优化，也应做语义差异检查。实际行为是否变化由检查结果决定。
- 若接口允许多个合法输出，不能因某个参考模型选了其中之一，就拒绝其他符合契约的答案。对拍相等可能引入额外限制。

这还改变了 `diff --semantic` 要回答的问题。给定旧调用方的输入，新契约若允许原来不允许的结果，就不能直接替换旧约定。比如禁止复用批内入账后，DEC-002 从“必须提交”改成“必须拒绝”。这条新限制改变了结果集合，不能按兼容精化处理。

## 3. 一个共同错误能穿过多少层检查？

R2 指出 v2 的 `must_commit_when_valid_and_solvent` 复用了模型的判断条件。更危险的是，拒绝分支的 Checker 也复用了 `tx_well_formed`。只改一行就能观察后果。

```diff
     t.amount > 0
+    && t.amount <= 1
```

原例没有单笔上限。对 `A=2, B=0` 和 `A→B 2`，正确结果是 `Commit(0,2)`。变异后的模型给出 `Reject`。此时“必须成功”的前提为假，守恒性质对拒绝分支直接通过，顺序无关仍成立，`RejectInvalidTx(0)` 甚至提供了一个符合错误定义的凭证。

我沿用[第一轮的枚举域](mvp-architecture-review.md)，用三账户、初始余额 0–2、金额 1 或 2、长度 0–3 的有序批次做了两组对照。

| 检查 | 结果 |
| --- | ---: |
| DEC-001、DEC-002 | 原模型和变异模型均通过 |
| 变异模型的守恒、必须成功、顺序无关 | 50,895 组输入均通过 |
| 原模型成功、变异模型错误拒绝 | 10,818 组 |
| 其中可以给出通过变异后拒绝分支的凭证 | 10,818 组 |

这里改变的是共享定义。若业务负责人有意加入单笔上限，这些差异就可能正是预期结果。实验说明的是**现有独立证据不足以区分这两种意图**。它没有证明两个实现满足同一份固定契约。

### 一条来自业务的独立性质

在不计手续费、没有单笔限额或笔数限制、按最终净额结算的版本中，同一对账户之间把金额 2 拆成两笔金额 1，应得到完全相同的可见结果。

```text
settle(before, [A→B 2]) = settle(before, [A→B 1, A→B 1])
```

这条性质不引用 `tx_well_formed`，也不需要独立重写一遍结算算法。固定三个账户，取 27 种期初余额和 6 个有序账户对，原模型的 162 个比较全部一致，变异模型有 **54 个反例**。例如前述 `A=2, B=0` 的批次，拆分后就被放行了。

这也说明 R2 §1.3 的取舍可以再细分。首版 `probe` 可以暂缓求解任意跨输入约束，`check` 只需在给定模型上执行两次就能验证一个拆分样本。两项能力的实现成本差别很大。

<details>
<summary>复现实验（Python 3，仅使用标准库）</summary>

```python
from itertools import permutations, product

def valid(before, t, cap):
    a, b, n = t
    return (a in range(len(before)) and b in range(len(before))
            and a != b and n > 0 and (cap is None or n <= cap))

def net(before, txs):
    return tuple(balance + sum(n for a, b, n in txs if b == i)
                 - sum(n for a, b, n in txs if a == i)
                 for i, balance in enumerate(before))

def settle(before, txs, cap):
    after = net(before, txs)
    if all(valid(before, t, cap) for t in txs) and min(after) >= 0:
        return after
    return None  # Reject，保留原账本

for cap in (None, 1):
    assert settle((1, 0, 0), [(1, 2, 1), (0, 1, 1)], cap) == (0, 0, 1)
    assert settle((0, 0), [(0, 1, 1), (1, 0, 1)], cap) == (0, 0)

pairs = list(permutations(range(3), 2))
transfers = [(a, b, n) for a, b in pairs for n in (1, 2)]
tested = changed = accepted_reasons = comparisons = 0
split_failures = {None: 0, 1: 0}
for before in product(range(3), repeat=3):
    for size in range(4):
        for txs in product(transfers, repeat=size):
            tested += 1
            original, mutant = (settle(before, txs, cap) for cap in (None, 1))
            assert mutant is None or sum(mutant) == sum(before)
            if all(valid(before, t, 1) for t in txs) and min(net(before, txs)) >= 0:
                assert mutant is not None
            # 每个排列都在枚举域中，比较共同的规范顺序即可。
            assert mutant == settle(before, sorted(txs), 1)
            if original != mutant:
                assert original is not None and mutant is None
                changed += 1
                i = next(i for i, t in enumerate(txs) if t[2] == 2)
                # 拒绝时 after = before，复查 RejectInvalidTx 的其余条件。
                accepted_reasons += i < len(txs) and not valid(before, txs[i], 1)
    for a, b in pairs:
        comparisons += 1
        for cap in split_failures:
            one = settle(before, [(a, b, 2)], cap)
            two = settle(before, [(a, b, 1)] * 2, cap)
            split_failures[cap] += one != two

assert (tested, changed, accepted_reasons) == (50895, 10818, 10818)
assert comparisons == 162 and split_failures == {None: 0, 1: 54}
print(tested, changed, accepted_reasons, comparisons, split_failures)
```

</details>

### 对工具链的建议

把 `vouch mutate` 放在探索性路线中。先固定受审的 Laws 和 DEC，分别变异候选模型与共享谓词，显示哪些独立检查失败、哪些检查也依赖了被改定义。保留原始版本做语义对照。若变异存活，展示能区分两个版本的输入，请人决定补性质、确认规则变化，或接受有意的自由度。有界搜索未找到差异时保持未决。存活数量不宜直接充当正确性评分。

## 4. 小核应该先给什么背书？

R2 选择 DEC-002 作为第一份证书，我赞成。它足够小，能同时测试列表、整数、有限映射和两笔循环交易。需要区分三件事。

1. **人类批准了什么。** DEC-002 记录特定输入的预期输出与理由。小核无法判定这项业务决策是否明智。
2. **模型在该输入算出了什么。** 小核从已准入的定义计算 `settle_model(DEC_002.input) = DEC_002.expect`。证明时不能把这条 DEC 自身当作候选模型满足它的前提。
3. **生产实现会返回什么。** 还需直接验证实现，或验证它与模型的对应关系。双解释器对拍能发现语义分歧，共享的解析或翻译错误仍是风险。

R2 的 `f(x) = f(x) + 1` 揭示的是**把未证全定义的程序当作无条件数学等式**的危险。仅仅允许程序不终止不会自动导致逻辑矛盾。K0 可以先接受非递归定义和内建有限折叠，对尚未检查的递归拒绝展开。后续再加入可验证的结构递归与下降度量。独立列出逻辑准入、具体调用返回、资源界三种职责，避免用一次成功运行替代全称证明。

## 5. Witness 的价值需要分别看成本和语义

R2 §2.6 对现有参考模型的成本判断需要修正。设有 N 个账户、M 笔交易。v2 在每个账户上执行 `net_delta`，每次扫描整批交易，直接执行的最坏情形有 N×M 次量级的访问。若使用预期常数时间的哈希操作，单次聚合加全账本核对可做到预期 O(N+M) 次操作。这里忽略大整数位宽，且尚无性能实测。

因此建议对小批次用模型对拍，在实际负载上测量校验、分配和回退成本后再决定是否专门证明线性 Checker。若 Checker 已经重算全部净额，还要比较直接采用这套线性算法的成本。

我更喜欢 R2 的划转清单案例，不过要保留**清单本身**的可见性。调用方若逐笔执行，清单顺序和条目就是业务结果。仅投影到净头寸会把所有正确方案压成同一个可见值，反而掩盖了多解。把合法性、逐步余额和最终头寸作为契约条件，允许输出不同的合法清单，笔数优化另做基准。这才适合演示 `@nondet` 和 Witness。

## 6. 让下一轮原型能够推翻这份设计

- 去掉所有模型和生产代码，只留下欠约束的交易契约。探针应能并排展示“转账成功但钱没动”和“余额正确变动”。如果输出搜索域过窄，应报告边界。
- 把单笔上限注入共享谓词。现有两条 DEC 仍通过，独立的拆分性质应失败。去掉这条性质后，工具应能说明失去了哪条独立证据。
- 换一个同样合法的划转方案。候选对拍可以展示差异，契约检查应放行。把金额改错后，Checker 必须拒绝。
- 让小核重算 DEC-002，再修改期望值和定义内容，旧证书都不能复用。尝试准入 `f(x) = f(x) + 1` 时必须失败。

这些例子能检验 Vouch 是否分得清业务错误与合法选择，也能让读者看清每份证据究竟覆盖到哪一层。
