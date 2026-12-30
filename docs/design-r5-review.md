# Vouch 第五轮设计评审 · 验证条件也要经得起修改

评审基线为 [架构 v4（d274ede）](https://github.com/PseudoPower/vouch/blob/d274edec7f746188ec7a0dbb04a6574ddda4a9eb/docs/mvp-architecture.md) 和 [R4 评审](design-r4-review.md)。采纳的规则见 [架构 v5](mvp-architecture.md)，开发顺序见 [S0/K0 原型实施计划](s0-k0-implementation-plan.md)。

**R4 最有价值的改动，是让编译器能从源码提取具体验证义务。** 下一步应检验这些义务在源码被错误修改时能否继续发挥作用。尤其是 AI 同时编写实现和 `via` 的场景，漏写一条守卫就可能让实现和检查一起出错。

| 优先级 | 对 R4 的判断 | 本轮决定 |
| --- | --- | --- |
| P0 | `via` 解决了异签名绑定，但分支覆盖不保证状态完整 | 由编译器为每个分支、每个公开 `inout` 独立生成义务。用户守卫只能增加约束 |
| P0 | K0 一阶脱糖可保留工程语法，但两条成功裁决都未触发提前拒绝 | 加入 DEC-003，将提前返回、结果投影、未回滚分层验收 |
| P0 | `&&` 与 `\|\|` 的右侧路径条件不同 | 从控制流路径生成 `DomainCheck`，由小核重新检查 |
| P1 | `SirLaw` 的同参合并与 `@nondet` 有冲突 | 先区分调用事件和引用。首版拒绝包含多个独立非确定性调用的 Law |
| P1 | 保留双层 IR、增量隔离和独立的输出域 | S0/K0 先试验 SIR 与 VCL，S1 才引入 VIR。用错误变异测试两条求值路径 |
| 后续 | 从探索中的契约切换到可执行 `spec` 需要审查 | 先提供差异报告，暂缓自动固化命令 |

## 1. 删除一行守卫，谁来发现？

R4 的纯契约用 `Commit(Ledger) | Reject` 表达结果。生产接口另有 `inout ledger`。下面三种写法都能通过一般的分支类型检查。

```rust
// 三种互斥的候选写法
Status::Rejected if ledger == old(ledger) => Reject,
Status::Rejected if nonnegative(ledger)   => Reject,
Status::Rejected                          => Reject,
```

v4 的示例第一行正确。但若只把“存在能匹配的分支”当作 `adapter_ok`，第三行会让所有拒绝都通过。第二行也不能保护调用方，余额仍然非负的账本完全可能已经改错。

### 决定 · 让未表达的状态默认保持不变

先限制 `via` 的能力，再给用户扩展空间。S1 对公开状态只接受两种可机械检查的处理。

1. **完整返回新值。** 例如 `Committed => Commit(ledger)`。构造子中直接携带整个新账本，契约可以检验它。
2. **保留入口值。** `Rejected => Reject` 没有携带账本，编译器自动补上 `ledger == old(ledger)`。加写 `if nonnegative(ledger)` 只能与它合取，不能替换它。

使用 `ledger.len()`、余额总和或 `old(ledger)` 都没有公开完整的新账本。首版拒绝无法机械还原公开结果的自定义编码。状态码与构造子的对应关系仍需人类审查，检查器不能从名字判断业务意图。

给定入口输入 `x`，应能从契约结果恢复候选的全部公开返回值和最终状态。对每个被接受的原始结果 `z`，要求 `restore(x, obs(x,z)) = public(z)`。这条等式解释了为什么 `Reject` 可以省掉账本字段，也解释了为什么省掉字段以后必须验证保持不变。实现切换、映射修改和代码生成都不能绕过它。

## 2. 一个输入，三层不同的失败

建议把下面这条场景加入清结算示例。它直接来自 v1 的“自转非法、整批拒绝”，不改变原规则。

```text
DEC-003
期初       A=1, B=0
批次       A→B 1，然后 A→A 1
模型期望   Reject
公开状态   A=1, B=0
```

| 变异 | 实际表现 | 最早能发现的阶段 |
| --- | --- | --- |
| 降级时丢掉循环内的 `Return(Reject)` | 第二笔自转净额为零，错误模型返回 `Commit(0,1)` | K0 对同一输入双算，VCL 与 SIR 或 DEC 不一致 |
| 原地实现扣完第一笔就拒绝第二笔，忘记回滚 | 状态码正确，候选账本却为 `(0,1)` | S1 检查 `AdapterOk`，无守卫或弱守卫同样失败 |
| 包装壳提前发布暂存状态 | 最终拒绝，调用方却可能看见中途写入 | S2 记录对外发布事件，验证失败前无可见写入 |

最后一项不能靠检查最终值发现。S2 应分别验收候选是否合规、包装壳是否保护了调用方。包装壳丢弃脏写集后对外安全，仍应报告候选在本次调用上违反了适配义务。

### 有界对照实验

沿用 R4 的 97,632 组输入。三个账户，期初余额各为 0–2，批次长度 0–3，交易取自 12 种合法转账和 3 种非法转账，允许重复并区分顺序。以下均为 Python 模拟，尚未运行 Vouch 编译器。

| 观察 | 数量 |
| --- | ---: |
| 未回滚实现经有损投影后与参考结果不同 | 0 |
| 返回拒绝且账本已改变 | 62,874 |
| 其中账本仍非负，弱守卫会漏检 | 10,962 |
| 另一组变异中，忽略提前拒绝后可见结果改变 | 16,083 |

前两条 DEC 都成功，无法覆盖此次变异。10,962 是 62,874 的子集。16,083 来自另一项实验，不能与回滚失败数相加。枚举域没有代表生产流量的含义。

<details>
<summary>独立复现实验（Python 3 标准库）</summary>

```python
from collections import Counter
from itertools import permutations, product

moves = [(a, b, n) for a, b in permutations(range(3), 2) for n in (1, 2)]
moves += [(0, 1, 0), (0, 0, 1), (0, 3, 1)]

def valid(t, size):
    a, b, n = t
    return 0 <= a < size and 0 <= b < size and a != b and n > 0

def model(before, batch, ignore_return=False):
    if not ignore_return and not all(valid(t, len(before)) for t in batch):
        return None
    after = tuple(v + sum(n for a, b, n in batch if b == i)
                    - sum(n for a, b, n in batch if a == i)
                  for i, v in enumerate(before))
    return after if min(after) >= 0 else None

def no_rollback(before, batch):
    ledger = list(before)
    for t in batch:
        if not valid(t, len(before)):
            return False, tuple(ledger)
        a, b, n = t
        ledger[a] -= n
        ledger[b] += n
    return min(ledger) >= 0, tuple(ledger)

stats = Counter()
for before in product(range(3), repeat=3):
    for k in range(4):
        for batch in product(moves, repeat=k):
            stats["inputs"] += 1
            expected = model(before, batch)
            ok, after = no_rollback(before, batch)
            assert (after if ok else None) == expected
            if not ok and after != before:
                stats["dirty"] += 1
                stats["nonnegative_dirty"] += min(after) >= 0
            stats["lost_return"] += model(before, batch, True) != expected

assert stats == dict(inputs=97632, dirty=62874,
                     nonnegative_dirty=10962, lost_return=16083)
x, ts = (1, 0), [(0, 1, 1), (0, 0, 1)]
assert model(x, ts) is None
assert model(x, ts, True) == (0, 1)
assert no_rollback(x, ts) == (False, (0, 1))
print(stats)
```

</details>

## 3. 两条需要精确到求值路径的规则

### 3.1 短路的另一半

设当前路径条件为 `Γ`。`a && b` 只有在 `Γ ∧ a` 时执行 `b`，`a || b` 只有在 `Γ ∧ ¬a` 时执行 `b`。v4 §5.2 中的 `if` 展开写对了，后文却为两者都指定了 `a` 作为右侧前提。

| 表达式 | `x = 0` 时执行除法吗 | 定义域结论 |
| --- | --- | --- |
| `x != 0 && 100 / x > 0` | 否 | 可由右侧路径推出分母非零 |
| `x == 0 \|\| 100 / x > 0` | 否 | 同上 |
| `x == 0 && 100 / x > 0` | 是 | 不得准入为无条件全函数 |
| `x != 0 \|\| 100 / x > 0` | 是 | 同上 |

原型只需识别简单的非零事实。无法证明时保留未决义务。小核应从实际检查的条件项复核路径，不能只接受前端写入的“已安全”标记。

### 3.2 两次调用与一个值的两次引用

看到 `plan(b,t) == plan(b,t)`，前端若仅按文本合并，就会把可能为假的判断改写成 `y == y`。同一输入可以产生两份不同的合法清单。相比之下，`let p = plan(b,t)` 之后的 `p == p` 只调用一次。

首版在内联和公共子表达式消除前给调用分配独立标识。多次相同参数的确定性契约调用可在规则中归一化。非确定性目标的 Law 若有两次独立调用，应明确诊断为暂不支持，不能静默证明通过。验收时只需检查前端分类，无需实现多线程调度。

## 4. 哪些边界现在就定，哪些留给原型

**保留 SIR、VCL、VIR 的分工。** SIR 解释器保留结构化的命令式执行，VCL 小核检查脱糖后的闭合项。两条路径独立实现提前返回、短路和捕获变量求值。若它们都调用同一个 `fold_until` 实现，双算会失去发现同源错误的能力。VIR 在 S1 接入状态和执行布局，S0 无需模拟存储后端。

**增量隔离按语义验收。** 同一个持久化根可以快速确认相等。根不同或写集非空时，可能只是写入后又改回原值，需要核对受影响键的最终值与键是否存在。丢弃暂存引用的成本和实际回收内存的成本要分开测量。

**保留独立输入域和输出域。** R4 的 14,265 个成功批次中有 6,570 个输出超过期初余额界。能找到两个结果就有局部歧义见证，但只找到一个结果需要同时披露输出域。拒绝把局部唯一或无解升级成全称结论。

**给规约固化留一条审查路径。** 从松散契约转成 `spec` 时，先检查候选是否保留旧 Laws 和 DEC，再展示原本允许、现在被排除的结果。对于曾经有意保留的多解，收紧本身值得审批。以后可把这套操作命名为 `vouch refine`。S0 先通过 `check`、候选 `diff` 和人工审查完成，不能由工具擅自把候选提升为业务定义。

## 5. 进入原型

建议暂时冻结高层架构。第一条演示只需要一个 `abs` 契约、一个遗漏的结果约束和一个返回原值的错误实现。第二条演示再把同样的机制用到清结算，验证 DEC-001、002、003 和错误变异。后续设计修订优先由可以复现的失败样本驱动。
