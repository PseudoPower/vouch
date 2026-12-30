# S0/K0 演示说明与 K0 小核规则

本文对应 [S0/K0 原型实施计划](s0-k0-implementation-plan.md) 首轮交付物说明，给出从干净检出开始的复现步骤、`vouch-kernel`（`vcl-k0-v2`）的准入与闭合求值规则、三条清结算闭合目标的复核方式，以及首阶段明确留待 S1/K1 与 S2/K2 的语义边界。

---

## 1. 从干净检出开始运行

要求 Rust 工具链支持 `edition = "2024"`（`cargo` / `rustc` 1.85+）。全工作区启用 `#![forbid(unsafe_code)]`。

### 1.1 运行完整回归与验收矩阵

```sh
git clone https://github.com/PseudoPower/vouch.git
cd vouch

# 运行单元、标量矩阵、清结算矩阵与 97,632 组 SIR/VCL 双算回归
cargo test --workspace

# 代码格式与严格静态检查
cargo fmt --all --check
cargo clippy --workspace --all-targets -- -D warnings
```

### 1.2 最小演示：`abs` 从歧义契约到候选反例

```sh
# 1) 无候选实现时探查契约：x = -1 在 0..=2 上找到 0 和 1 两个合法结果 -> Ambiguous (退出码 1)
cargo run -p vouch-cli -- probe examples/abs/loose.vch \
  --target abs --input 'x=-1' --output '0..=2'

# 2) 补齐约束后在显式有限域上探查：33 × 33 = 1,089 对中每输入唯一解 -> BoundedUnique (退出码 0，不宣称全称 Proved)
cargo run -p vouch-cli -- probe examples/abs/strict.vch \
  --target abs --input 'x=-16..=16' --output=-16..=16

# 3) 错误候选触发反例：定位到 ensures |y| y >= 0 -> Falsified (退出码 1)
cargo run -p vouch-cli -- check examples/abs/strict.vch \
  --target abs_bad --input 'x=-1'

# 4) 正确候选在有限域上通过并经 K0 双算校核 -> BoundedPassed (退出码 0)
cargo run -p vouch-cli -- check examples/abs/strict.vch \
  --target abs_ok --input 'x=-16..=16' --kernel

# 5) 截断输出域与真正矛盾契约的区分：
#    0..=0 遗漏解 -> NoResultInDomain (退出码 3)
#    Bool 全域穷尽无解 -> Infeasible (退出码 1)
cargo run -p vouch-cli -- probe examples/abs/strict.vch \
  --target abs --input 'x=-1' --output '0..=0'
cargo run -p vouch-cli -- probe examples/abs/contradiction_bool.vch \
  --target impossible_bool --input 'x=0'
```

### 1.3 清结算演示：契约探针、三条 DEC 双算与语义差异

```sh
# 1) 仅含守恒约束时：发现 Reject 与 Commit({1: 0, 2: 1}) 两个允许结果 -> Ambiguous (退出码 1)
cargo run -p vouch-cli -- probe examples/settlement/conservation.vch \
  --target settle --domain examples/settlement/small.toml

# 2) 补上 must_commit 但未约束逐账户净额时：仍发现 Commit({1: 0, 2: 1}) 与 Commit({1: 1, 2: 0}) -> Ambiguous (退出码 1)
cargo run -p vouch-cli -- probe examples/settlement/must_commit_incomplete.vch \
  --target settle --domain examples/settlement/small.toml

# 3) 逐笔顺序候选 in_order 与双笔重排候选 reorder_two 分别被 DEC-001 / DEC-002 区分 (退出码 1)
cargo run -p vouch-cli -- check examples/settlement/v1.vch \
  --target in_order --decisions examples/settlement/decisions
cargo run -p vouch-cli -- check examples/settlement/v1.vch \
  --target reorder_two --decisions examples/settlement/decisions

# 4) 净额模型 settle_model：重放三条 DEC、抽样跨输入 Law（swap_neighbors / split_two），
#    并由 K0 独立求值签发三条闭合 EvalEq 证书 -> BoundedPassed (退出码 0)
cargo run -p vouch-cli -- check examples/settlement/v1.vch \
  --target settle_model --decisions examples/settlement/decisions --kernel

# 5) 候选语义对比：禁止复用批内入账的 gross.vch 使 DEC-001 与 DEC-002 由 Commit 翻转为 Reject，
#    DEC-003 仍保持 Reject -> DifferenceFound (退出码 1)
cargo run -p vouch-cli -- diff --semantic \
  examples/settlement/v1.vch examples/settlement/gross.vch \
  --target settle_model --decisions examples/settlement/decisions

# 6) 审计一阶 VCL 脱糖定义、可信依赖、三条闭合目标与未作全称证明的义务 -> 退出码 0
cargo run -p vouch-cli -- audit --show settle_model \
  --decisions examples/settlement/decisions examples/settlement/v1.vch
```

所有命令均支持全局 `--format json` 输出同等事实的结构化报告。

---

## 2. 退出码约定

| 退出码 | 含义 | 典型结论（`finding` / 诊断） |
| --- | --- | --- |
| `0` | 显式有限范围内完成检查且无违反项 | `BoundedUnique`、`BoundedFeasibleNondet`、`BoundedPassed`、`NoDifferenceInDomain` |
| `1` | 发现具体见证（歧义、反例、真正无解或语义差异） | `Ambiguous`、`Infeasible`、`Falsified`、`DecisionMismatch`、`CrossLawViolated`、`DifferenceFound` |
| `2` | 参数、语法、类型、不支持特性或 K0 定义准入错误 | `E0001`–`E0301`（含 `@nondet` 多调用 `E0209`、非穷尽匹配 `E0212`、小核拒绝 `E0301`） |
| `3` | 无法在当前约束或预算下给出完整判定 | `NoResultInDomain`、`VacuousInputDomain`、`LocalCandidate`、`BoundedConsistentPartial`、`BudgetExhausted` |
| `4` | SIR 与 VCL 双求值器分歧，或证书与请求目标/摘要绑定不匹配 | `DualEvalDivergence` |

同一运行若出现多类问题，外层按 `4 → 2 → 1 → 3 → 0` 优先级汇总。

---

## 3. K0（`vouch-kernel` · `vcl-k0-v2`）规则说明

### 3.1 独立可信边界

- `vouch-kernel` 不依赖 `vouch-front`、`vouch-sir`、`vouch-explore` 或 `vouch-lower`，仅依赖任意精度整数（`num-bigint` / `num-traits`）、序列化（`serde`）与摘要（`sha2`）。
- SIR 解释器（`vouch-explore`）直接在 AST 控制流帧上执行 `for`、`return`、短路与闭包；降级器（`vouch-lower`）将程序脱糖为一阶 VCL 定义并交由 `vouch-kernel` 独立求值。小核绝不回调 SIR 解释器，也不接受外部预计算的值替代左侧模型调用。

### 3.2 值域与规范表示

- 基础与复合值：`Unit`、`Bool`、任意精度 `Int`、`u64`、`Tuple`、`Option<T>`、`List<T>`、`Map<K, V>`、`Struct`、`Enum` 与循环控制代数类型 `Step<R, S>`（`Continue(S)` / `Return(R)`）。
- `Map<K, V>` 键类型仅准入有序标量（`Bool`、`Int`、`u64`），内部以 `BTreeMap` 维护严格升序规范键序，确保折叠、映射、序列化与结构相等性完全独立于宿主哈希随机种子。

### 3.3 定义准入检查（`admit_env`）

任何 VCL 环境在求值前必须通过以下静态检查，任一失败即报 `E0301`（退出码 `2`）：

1. **声明与作用域封闭性**：所有 `StructId`、`EnumId`、`DefId` 唯一且存在；函数体与前提中无自由变量，模式绑定变量不重复。
2. **调用图无环性**：对定义间引用与高阶组合子静态目标执行三色 DFS，拒绝直接递归与互递归（如 `f(x) = f(x) + 1`）。
3. **模式匹配穷尽性**：独立检查 `Bool`、`Unit`、`Tuple`、`Option`、`Enum` 与 `Step` 的无守卫分支覆盖完备性；带守卫分支不计入穷尽性覆盖。
4. **路径敏感的部分运算消解**：`/` 与 `%` 必须在当前静态路径条件下具有除数非零事实（非零整数字面量，或外层 `if` 恢复出的 `d != 0` / `d > 0` / `d < 0` 等路径事实；`a && b` 降级为 `if a then b else false`，`a || b` 降级为 `if a then true else b`）。严禁因为测试样本恰好不含 `0` 而放行未受保护的除法。
5. **被调函数前提（`requires`）校核**：全函数调用带前提定义时，调用点路径事实必须静态蕴含被调前提；K0 无法静态消解的前提明确拒绝准入。

### 3.4 一阶循环与闭包脱糖契约

- **有限循环与提前返回**：`for pat in coll { ... }` 降级为 `fold_until(coll, init_state, step_def, env_captures)`，返回 `Step<R, S>`。`fold_until` 遇到 `Return(r)` 立即终止迭代并向外层 `match` 传递函数出口值，不再求值剩余元素或循环后尾表达式。
- **非逃逸闭包提升**：`map`、`filter`、`fold`、`map_values` 与 `forall`/`exists` 中的闭包按已解析的 `LocalId` 升序排列捕获只读环境参数，提升为顶层一阶 `VclDef`，消除同名局部变量遮蔽或跨迭代串值风险。

### 3.5 闭合等式证据（`check_eval_eq`）

- 目标格式固定为 `EvalEq(lhs, rhs)`，其中 `lhs` 必须是对目标 `DefId` 的直接闭合调用，`rhs` 不得引用被测目标定义（防止 `f(x) == f(x)` 自证）。
- 核对目标定义版本（`expected_target_version`）与定义摘要（`expected_target_digest`）。
- 两侧分别在步数预算内完全归约为同类型闭合规范值 `v_lhs` 与 `v_rhs`。**任何求值卡住、域错误或预算耗尽均拒绝出证**（即使两侧写出语法相同的卡住项如 `1 / 0 == 1 / 0` 也必须拒绝）。
- 仅当 `v_lhs == v_rhs` 时签发 `VclCertificate`，附带 `vcl_version`、`goal_id`、`target_digest`、`env_digest` 与双向步数。外层 `verify_certificate_binding` 再次核对证书与当前请求目标和环境摘要的一致性，防止旧证书跨目标或跨版本复用。
- **证据范围边界**：每张 `VclCertificate` 的范围严格标记为 `ClosedInputEvalEq`（仅证明该单一闭合输入下的归约等式），绝不冒充对任意输入成立的全称 `Proved`。

---

## 4. 三个可复核的闭合目标与扩展回归基线

通过 `vouch audit --show settle_model --decisions examples/settlement/decisions examples/settlement/v1.vch` 可直接审查三条清结算裁决在 `vcl-k0-v2` 下的闭合目标：

| 闭合目标 ID | 输入场景 | 规范归约值 | 验证重点 |
| --- | --- | --- | --- |
| `settle_model::DEC_001` | 账本 `{1: 1, 2: 0, 3: 0}`，批次 `[2→3 (1), 1→2 (1)]` | `Commit({1: 0, 2: 0, 3: 1})` | 区分原序逐笔拒绝（`in_order`）与批内净额结算 |
| `settle_model::DEC_002` | 账本 `{1: 0, 2: 0}`，批次 `[1→2 (1), 2→1 (1)]` | `Commit({1: 0, 2: 0})` | 区分有限重排（`reorder_two`）与循环净额结算 |
| `settle_model::DEC_003` | 账本 `{1: 1, 2: 0}`，批次 `[1→2 (1), 1→1 (1)]` | `Reject` | 验证有效前缀交易之后的循环内提前返回（丢失 `Return` 降级将触发退出码 `4` 双算分歧） |

在 `crates/vouch-cli/tests/s0_k0_settlement_matrix.rs` 的 `a0_extended_97632_settlement_regression` 中，3 账户初始余额 `0..=2`（27 种账本）与长度 `0..=3` 的 15 候选交易批次（3,616 种批次，共 **97,632** 组输入）同时在 SIR 解释器与 VCL 小核上完成双算对齐：

- `Commit` 成功批次：**14,265** 组；
- 结算后存在账户余额超出初始上界 `2` 的成功批次：**6,570** 组（对应 `T02` 输出域截断必须报 `NoResultInDomain` 而非矛盾的实证依据）；
- 注入丢失循环提前返回故障（`DropLoopEarlyReturn`）时被捕获的语义差异：**16,083** 组。

---

## 5. 首版（S0/K0）未覆盖语义清单

以下能力按架构计划留待后续阶段，S0/K0 前端或小核遇到相关语法/义务时会明确拒绝或标注为有界检查，不作静默放行：

1. **外部可变状态与观察桥（留待 S1/K1）**：`inout` 参数、`implements ... via` 状态适配、未公开字段保持入口值的 Frame Condition 检查，以及 R4/R5 中的 62,874 组原地修改未回滚与 10,962 组弱守卫漏检实验。
2. **执行降级与代码生成（留待 S1/K1）**：执行层 `VIR`、增量快照/回滚织入与目标语言（Rust）代码生成。
3. **全局行为表求解与全称归纳证明（留待 S1/K1）**：多调用 `@nondet` Law 的并发/全局行为表 SAT/SMT 搜索（当前报 `E0209`），以及 `ensures` 和跨输入 `law`（如 `conservation`、`swap_neighbors`、`split_two`）的全称证明（当前在 `audit` 中明确列为 `BoundedCheckOnlyInK0`）。
4. **生产运行时隔离与发布回退（留待 S2/K2）**：Witness 包装壳、线上断言隔离、故障回退及外部证明重建。
