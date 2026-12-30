# S1/K1 实施计划 · 状态适配、VIR 与安全 Rust 代码生成

依据 [架构 v5](mvp-architecture.md)、[R4 评审](design-r4-review.md)、[R5 评审](design-r5-review.md) 与已落地的 [S0/K0 原型](s0-k0-implementation-plan.md)。

S1/K1 按垂直闭环拆为两批推进：

- **第一批（`S1.1 + K1.0`，本文实施范围）**：打通 `inout` 可变值语义、`implements ... via` 观察桥与 `AdapterOk` 自动状态保持义务、`K1.0` 状态候选闭合 VCL 双算，以及 `SIR → VIR → 安全 Rust` 代码生成（`vouch codegen --target rust`）。阶段结束时，同一份原地修改的生产实现可同时在 **SIR 解释器、VCL 小核与 `rustc` 编译出的原生 Rust** 上三路对拍，并在编译器中完整复现 `DEC-003` 三种守卫写法与 97,632 组输入下的未回滚拦截实验。
- **第二批（`S1.2 + K1.1`，后续专项计划）**：接入反例缩减（Shrinking）、基于 SAT/SMT 的跨输入有限行为表探索、契约级版本精化对比（`S_old \ S_new`），以及 K1 `.vpf` 证明检查器（结构归纳、上下文等式重写、列表与有限 Map 求和引理，验证结算总额守恒）。

---

## 1. 先跑通状态适配与代码生成最小闭环

### 1.1 不改抽象契约，接入原地修改的生产候选

保持 `examples/settlement/v1.vch` 中的纯契约 `settle`、业务 Laws 与 `examples/settlement/decisions/` 中的三条 DEC 不变（严格遵守 `specs/` 不反向依赖 `src/` 的单向依赖规则）。新增 `examples/settlement/fast.vch`，声明生产返回状态码与两个原地修改候选：

- `settle_batch`：仅触碰批次内出现的最多 $2M$ 个账户（$O(M \log N)$，不克隆或扫描整张 $O(N)$ 账本）。首次修改某账户前在局部 `saved: Ledger` 中记录入口余额；中途遇到非法交易（如 `DEC-003` 的第二笔自转）或期末被触碰账户出现负余额时，按 `saved` 原地恢复 `ledger` 后返回 `Status::Rejected`。
- `settle_batch_no_rollback`：与前者执行相同的扣款，但在提前拒绝或负余额返回 `Status::Rejected` 前**漏掉回放 `saved`**。

```rust
pub enum Status { Committed, Rejected }

pub total fn settle_batch(inout ledger: Ledger, txs: List<Transfer>) -> Status
    implements settle(old(ledger), txs) via |status| {
        Status::Committed => Commit(ledger),
        Status::Rejected  => Reject,
    }
{
    let mut saved = Ledger {};
    for t in txs {
        if t.amount <= 0 || t.from == t.to {
            for (id, orig) in saved {
                ledger.set(id, orig);
            }
            return Status::Rejected;
        }
        match (ledger.get(t.from), ledger.get(t.to)) {
            (Some(from_bal), Some(to_bal)) => {
                if !saved.contains(t.from) {
                    saved.set(t.from, from_bal);
                }
                if !saved.contains(t.to) {
                    saved.set(t.to, to_bal);
                }
                ledger.set(t.from, from_bal - t.amount);
                ledger.set(t.to, to_bal + t.amount);
            }
            _ => {
                for (id, orig) in saved {
                    ledger.set(id, orig);
                }
                return Status::Rejected;
            }
        }
    }
    for (id, _) in saved {
        match ledger.get(id) {
            Some(final_bal) if final_bal < 0 => {
                for (rid, orig) in saved {
                    ledger.set(rid, orig);
                }
                return Status::Rejected;
            }
            _ => {}
        }
    }
    Status::Committed
}
```

### 1.2 三条验收主命令

```sh
vouch check examples/settlement/v1.vch examples/settlement/fast.vch \
  --target settle_batch_no_rollback --decisions examples/settlement/decisions

vouch check examples/settlement/v1.vch examples/settlement/fast.vch \
  --target settle_batch --decisions examples/settlement/decisions --kernel

vouch codegen examples/settlement/v1.vch examples/settlement/fast.vch \
  --target rust -o target/gen/settlement_fast.rs
```

| 命令 | 必须观察到的结果 |
| --- | --- |
| `check settle_batch_no_rollback` | 在 `DEC-003` 上报 `Falsified`（退出码 `1`），失败类别为 `AdapterOkViolated`：原始返回 `Status::Rejected`，但最终账本 `{1: 0, 2: 1}` 违反编译器为 `Rejected` 分支自动补入的 `ledger == old(ledger)`。即便把 `via` 改为弱守卫 `if nonnegative(ledger)`，结论也不变 |
| `check settle_batch --kernel` | 三条 DEC 与跨输入采样全部通过（退出码 `0`）。K0/K1.0 小核对三条闭合目标分别核验 `(adapter_ok, obs) == (true, DEC.expect)`，日志分列显示原始返回值、调用后账本、`AdapterOk` 结论、投影结果与证据范围 |
| `codegen --target rust` | 产出含 `#![forbid(unsafe_code)]` 的独立 `.rs` 源码（退出码 `0`）。经 `rustc` 链接 `vouch-rt` 编译执行后，`settle_batch` 与 `settle_batch_no_rollback` 在三条 DEC 与采样集上的返回值及 `&mut BTreeMap` 终态与 SIR/VCL 完全一致 |

---

## 2. 工程边界与共享接口

全工作区保持 `edition = "2024"` 与 `#![forbid(unsafe_code)]`。在 S0/K0 的 6 个 crate 基础上新增 3 个 crate，严守单向依赖：

```text
crates/
  vouch-cli/           参数编排、check / probe / diff / audit / codegen
  vouch-front/         词法、解析、inout 独占别名检查、via 类型与结构检查
  vouch-sir/           类型化 SIR、ViaClause 归一化、自动 FramePreserve 合成
  vouch-explore/       SIR 状态解释器、AdapterOk 优先校核、跨签名候选 diff
  vouch-lower/         inout 纯状态元组脱糖、(adapter_ok, obs) 闭合 VCL 目标构造
  vouch-kernel/        VCL 小核（零向上依赖，不引入可变内存语义）
  vouch-vir/           SIR → VIR 可执行降级（剥离规约/量词，显式化原地更新与算术检查）
  vouch-codegen-rust/  VIR → 安全 Rust 源码生成（仅依赖 vouch-vir）
  vouch-rt/            生成 Rust 的极薄零 unsafe 运行时（Int = BigInt、向零截断除余、u64 checked_*）
```

**两条硬隔离约束：**

1. `vouch-kernel` 继续零依赖前端、SIR、探索器、VIR 和代码生成器；所有 `inout` 状态变化均在 `vouch-lower` 中降为一阶纯值元组传递。
2. `vouch-codegen-rust` **仅依赖 `vouch-vir`**，不读取 `SirContract`、`ViaClause` 或 `DecisionCase`。未来新增 WASM / Go / TypeScript 后端只需消费 `VirModule`。

| 接口 | 固定的数据与语义契约 |
| --- | --- |
| `compile(sources) → SirModule` | 记录 `ParamMode::{In, InOut}`、调用点 `inout` 绑定、`ViaClause` 分支映射及编译器自动合成的 `auto_preserve` 条件。拒绝同调用别名冲突与有损伪造携带 |
| `evaluate_stateful(fn_id, args) → (ret, inout_after)` | 按值传入入口快照，独立执行原地 `set`/`remove`/`push`、`for (k, v) in map` 与提前 `return`，返回原始返回值与各 `inout` 终值 |
| `check(candidate, cases)` | 每次调用先核验 `AdapterOk(x, z)`；一旦失败立即在该输入上报 `AdapterOkViolated`，禁止跳过失败调用或用有损投影掩盖脏状态；通过后再把 `obs(x, z)` 送入 `ensures`、Laws 与 DEC |
| `lower_stateful(fn_id, dec)` | 将候选降为纯一阶函数 `x -> (ret, inout_1, ...)`，构造辅助一阶定义 `via_ok` 与 `via_obs`，交由小核核验 `EvalEq((via_ok, via_obs), (true, dec.expect))` |
| `lower_vir(sir_module) → VirModule` | 仅提取可执行定义；有界 `forall`/`exists` 降为显式早退循环；识别局部/入参容器自更新并转为原地指令；显式标注 `VirIntRepr` 与借用模式 |
| `emit_rust(vir_module) → String` | 生成零 `unsafe`、基于 `BTreeMap`/`Vec`/`vouch_rt::Int` 的 Rust 代码。忠实编译候选本身控制流，不替未挂 Witness 的候选偷偷回滚 `&mut` 参数 |

### `S1.1` 新增表面语法子集

除 S0 已支持语法外，`S1.1` 仅按需补齐以下 4 项工程原语：

1. **显式 `inout` 形参与实参**：`fn f(inout a: T, b: U) -> R` 与调用 `f(inout x, y)`。`spec` 与 `contract` 参数保持纯只读输入，不得声明 `inout`。
2. **可变容器原地操作**：在 `let mut` 局部变量或 `inout` 形参上支持 `m.set(k, v)`（已有）、`m.remove(k)`、`xs.push(v)`，以及空映射 `Ledger {}` 与带类型上下文的空列表 `[]`。
3. **有限 `Map` 循环**：支持 `for (k, v) in map { ... }`，在 SIR、VCL（复用 K0.2 `Map` 上的 `fold_until`）与生成 Rust（`BTreeMap` 迭代）中统一按规范键升序执行。
4. **异签名观察桥**：`implements C(arg_1, ..., arg_n) via |ret| { pat [if guard] => expr, ... }`，其中 `old(s)` 仅允许出现在契约实参绑定列表及 `via` 分支的 `guard` 中。

---

## 3. 从前端、`via` 到小核与 `VIR` 的机械规则

### 3.1 `inout` 独占无别名规则

1. `inout` 实参必须是当前作用域内可写的局部变量或外层 `inout` 形参（首版先要求根变量标识符，暂不支持嵌套字段路径 `inout a.b` 以保持别名分析完全精确）。
2. 同一次函数调用中，任意 `inout v` 的根变量 `v`：
   - 不得在同一调用的另一个 `inout` 实参中再次出现（拒绝 `swap(inout l, inout l)`）；
   - 不得在同一调用的任意只读实参表达式中被引用（拒绝 `apply(inout l, l.len())` 之外的共享别名冲突；注：若只读实参按值求值完毕再进入被调函数，在 Rust 生成代码中 `f(&mut l, l.len())` 会触发借用冲突，因此 VIR 生成代码时统一先将所有非 `inout` 实参求值绑定到临时局部变量，前端则直接禁止同一变量既作 `inout v` 又作同调用的另一 `inout v` 或按引用容器只读实参 `f(inout l, l)`，从源头保证值语义与 Rust 借用检查器一致）。
3. 内联闭包（`map`、`filter`、`fold`、`map_values`）与量词体内严禁修改外层 `let mut` 或 `inout` 变量。

### 3.2 `via` 观察完整性与 `AdapterOk` 生成规则（R5 §1）

对候选函数 `fn f(params...) -> Ret implements C(c_args...) via |r| { arms... }`：

1. **输入双射绑定**：`c_args` 数量与类型必须匹配 `contract C`。对普通只读形参 `x`，对应槽位必须直接传入 `x`；对 `inout s`，对应槽位必须写 `old(s)`。首版拒绝在绑定列表里做算术变换、过滤或常量替换，确保候选覆盖完整契约输入域。
2. **返回分支覆盖与禁通配吞码**：`arms` 对 `Ret` 类型的模式匹配必须完备（无守卫模式若不完备需报非穷尽；带守卫分支不计入完备性覆盖）。当 `Ret` 为枚举或布尔状态时，**禁止使用顶层 `_` 或变量通配分支一次性吞掉多个未列出的构造子**，迫使每个公开状态码显式对应契约结果。
3. **按分支、按 `inout` 静态判定状态携带与自动保持**：
   对每个分支 $i$（右侧表达式为 $E_i$，可选手写守卫为 $G_i$）与每个 `inout` 形参 $s$：
   - **完整携带（`Carried`）**：$E_i$ 为零层或多层枚举构造子/结构体/元组包装（纯单射数据构造），且某个叶子字段直接放置新值变量 `s`（例如 `Commit(ledger)`）。
   - **未携带（`Omitted`）**：新值变量 `s` 在 $E_i$ 中完全未出现（例如 `Reject`）。编译器为该分支自动生成保持条件 `s == old(s)`。
   - **有损或歧义引用（静态报错拒绝）**：若 $E_i$ 引用了新值 `s` 但并非单射构造子原样携带（例如 `CommitSummary(ledger.len())`、` ledger.values().sum()`），或把 `old(s)` 放进右侧构造子伪装成新状态（如 `Commit(old(ledger))`），前端直接报观察不完整诊断（`E0215`），不予编译通过。
4. **合成 `AdapterOk` 与契约满足条件**：
   设 $x$ 为入口输入快照，$z = (r, s_1', \dots, s_k')$ 为候选正常返回后的原始输出与 `inout` 终值：
   $$\text{AutoPreserve}_i(x, z) \equiv \bigwedge_{s \in \text{Omitted}_i} (s' == s_{\text{old}})$$
   $$\text{BranchOk}_i(x, z) \equiv \text{Match}_i(r) \land \text{AutoPreserve}_i(x, z) \land G_i(x, z)$$
   命中首个匹配模式 $\text{Match}_i(r)$ 的分支时（或按互斥模式判定），必须满足 $\text{AutoPreserve}_i(x, z) \land G_i(x, z)$，否则 `AdapterOk(x, z) = false`；成立时令 $y = E_i(x, z)$，再检查契约单点关系 $R_C(x, y)$ 及跨输入性质。

### 3.3 `K1.0` 状态候选闭合 VCL 双算

1. **候选定义纯化**：`fn f(inout s: S, x: X) -> R` 在 `vouch-lower` 中降级为一阶 `VclDef`：`def f(s: S, x: X) -> (R, S)`。所有循环与提前返回统一走 `Step<(R, S), LoopState>`，确保中途 `return Status::Rejected` 时携带当时的真实 `s`（若未回滚，携带的就是改脏后的 `s`）。
2. **观察桥一阶化**：`vouch-lower` 额外生成两个受小核准入检查的顶层一阶定义：
   - `def f$adapter_ok(s_old: S, x: X, z: (R, S)) -> Bool`（内含编译器自动生成的 `s_new == s_old` 合取项）；
   - `def f$obs(s_old: S, x: X, z: (R, S)) -> ContractRet`。
   以及一个闭合验证入口 `def f$dec_eval(s_old: S, x: X) -> (Bool, ContractRet)`，其函数体为：
   `let z = f(s_old, x) in (f$adapter_ok(s_old, x, z), f$obs(s_old, x, z))`。
3. **闭合目标核验**：对每条裁决 `DEC`，构造 `EvalEq` 目标：
   $$\text{lhs} = f\text{\$dec\_eval}(\text{DEC.input}), \qquad \text{rhs} = (\text{true}, \text{DEC.expect})$$
   - 当未回滚实现运行 `DEC-003` 时，小核独立归约 `lhs` 得到 `(false, Outcome::Reject)`，`rhs` 为 `(true, Outcome::Reject)`，精确拒绝出证并暴露 `adapter_ok == false`；
   - 若 `vouch-lower` 被注入故障（如漏生成 `s_new == s_old`），SIR 解释器报 `AdapterOkViolated` 而 VCL 归约为 `(true, Outcome::Reject)`，外层立即捕获双算分歧并返回退出码 `4`。
4. **审计透明**：`vouch audit --show settle_batch` 原样打印 `settle_batch`、`settle_batch$adapter_ok` 与 `settle_batch$obs` 的一阶 VCL 定义，人类可直接核查 `Rejected` 分支是否包含自动生成的相等判断。

### 3.4 `SIR → VIR → 安全 Rust` 转译规则

1. **类型与整数表示（首版默认精确 `Int`）**：
   - `Bool` → `bool`；
   - `Int` → `vouch_rt::Int`（`num_bigint::BigInt` 封装，算术与向零截断除/余同 VCL 完全一致，无位宽溢出鸿沟）；
   - `u64` → `u64`，所有 `+`/`-`/`*`/`/`/`%` 在 `VIR` 中降为 `VirArithOp::CheckedU64*`，生成代码调用 `vouch_rt::u64_checked_add` 等辅助函数（溢出显式 panic，绝不回绕）；`VIR` 同时预留 `CheckedI64`/`CheckedI128` 枚举位以备后续定宽整数扩展；
   - `List<T>` → `Vec<T>`，`Map<K, V>` → `std::collections::BTreeMap<K, V>`，`Option<T>` → `Option<T>`，结构体与枚举派生 `#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]`。
2. **参数传递与借用消除**：
   - `inout T` → `&mut T`；
   - 只读标量（`Bool`、`u64`）按值传；只读复合值/大整数按 `&T` 借用（或在函数入口按需轻量绑定，跨调用实参先求值到临时变量以避免 `&mut` 与 `&` 同时出现在同一 Rust 调用表达式中触发 E0502）。
3. **原地更新降级**：
   - `SIR` 中形如 `target = MapInsert(target, k, v)`、`MapRemove(target, k)`、`ListPush(target, elem)` 的自更新语句，在 `VIR` 中直接降级为 `VirStmt::MapSet` / `VirStmt::MapRemove` / `VirStmt::ListPush`，生成 `target.insert(k, v);` / `target.remove(&k);` / `target.push(elem);`，避免在循环内克隆整张 `BTreeMap` 或 `Vec`。
4. **不偷加回滚保护壳**：
   - S1 生成的函数体严格对应候选源码自身的执行行为。自动快照、校验拦截与失败回退包装壳留待 S2 `@verify(witness = ..., fallback = ...)` 显式织入。

---

## 4. 实施顺序与交付单元

| 单元 | 依赖 | 主要工作 | 完成标志 |
| --- | --- | --- | --- |
| `S1.1a` · `inout` 与原地容器 | S0/K0 | 前端与 SIR 支持 `inout` 形参/实参、无别名静态检查、`Map::remove`、`List::push`、空 `Ledger {}` 与 `for (k, v) in map`；扩展状态解释器 | 非法别名重叠报明确诊断；合法原地更新在 SIR 解释器中给出精确 `(ret, inout_after)` |
| `S1.1b` · `via` 与 `AdapterOk` | `S1.1a` | 解析并检查 `implements ... via`；禁止通配吞码与有损伪造携带；自动合成 `FramePreserve`；升级 `check` 与跨签名 `diff --semantic` | `DEC-003` 三种守卫写法均抓住未回滚实现；`settle_model` 与 `settle_batch` 可跨签名做语义 `diff` |
| `K1.0` · 状态闭合双算 | `S1.1b` | `vouch-lower` 实现 `inout` 纯状态元组脱糖与 `(adapter_ok, obs)` 闭合目标构造；升级 `check --kernel` 与 `audit --show` | `settle_batch` 三条 DEC 获小核闭合证据；注入丢失 `FramePreserve` 故障时触发退出码 `4` |
| `S1.1c` · `VIR` 与 Rust 后端 | `S1.1a` | 新建 `vouch-rt`、`vouch-vir`、`vouch-codegen-rust`；接入 `vouch codegen --target rust`；编写外调 `rustc` 的编译执行测试 | 生成代码零警告通过 `rustc -D warnings`（含 `#![forbid(unsafe_code)]`），大整数、`u64` 溢出与容器迭代语义一致 |
| `A1` · 三路对拍与状态回归 | `K1.0`、`S1.1c` | 编写 `examples/settlement/fast.vch` 与 `T11`–`T17` 验收矩阵，实跑 97,632 组状态回归并更新演示说明 | 第 6 节矩阵逐项通过，SIR / VCL / 原生 Rust 三路零偏差 |

---

## 5. 命令、报告与退出码约定

### 5.1 新增代码生成命令

```sh
# 输出到指定文件；省略 -o 时写到标准输出（--format json 时封装路径、目标清单、VIR 摘要与执行依赖）
vouch codegen <files...> --target rust [-o <output.rs>]
```

`codegen` 仅转换模块内可执行函数与公开数据结构；若源码存在语法、类型或 `inout` 别名错误，拒绝生成并返回退出码 `2`。

### 5.2 状态候选报告增强

当 `check` 的目标带有 `inout` / `via` 时，文本与 `--format json` 报告在 S0 字段基础上额外给出：

- `raw_return`：候选原始返回值（如 `Status::Rejected`）；
- `inout_after`：各 `inout` 参数调用后的实际终值（如 `{ "ledger": { "1": 0, "2": 1 } }`）；
- `adapter_ok`：布尔结论及命中的自动保持/用户守卫失败条件（如 `auto frame preserve: ledger == old(ledger)`）；
- `projected_output`：仅当 `adapter_ok == true` 时导出的契约观察值（如 `Commit({1: 0, 2: 0, 3: 1})`）。

退出码保持 S0/K0 的五档约定不变：`0`（显式范围内通过 / 成功生成代码）、`1`（具体反例见证，含 `AdapterOkViolated` 或候选 `DifferenceFound`）、`2`（前端/别名/`via` 结构/准入错误）、`3`（截断域无解、空真或预算耗尽）、`4`（SIR、VCL 或编译后原生测试对拍分歧，或证书绑定失配）。

---

## 6. `S1.1 + K1.0` 合并前验收矩阵

| ID | 回归或变异 | 通过标准 |
| --- | --- | --- |
| `T11` | `inout` 无别名与原地操作 | `f(inout l, inout l)` 与 `f(inout l, l)` 静态报错（退出码 `2`）。合法 `set`/`remove`/`push` 与 `for (k, v) in map` 在 SIR、VCL、原生 Rust 三路一致 |
| `T12` | R5 三种守卫写法拦截未回滚 `DEC-003` | 对 `settle_batch_no_rollback`，完整守卫 `if ledger == old(ledger)`、弱守卫 `if nonnegative(ledger)`、无守卫三种 `via` 均报 `AdapterOkViolated`（退出码 `1`） |
| `T13` | 有损或伪造携带的 `via` 静态拒绝 | `via` 右侧写 `Commit(old(ledger))`、有损摘要（如 `ledger.len()`）或顶层 `_` 通配吞状态码时，前端报明确诊断（退出码 `2`） |
| `T14` | 正确回滚 `settle_batch` 三条 DEC 双算与跨签名 `diff` | `settle_batch` 通过三条 DEC 与跨输入采样并取得 3 份 `K1.0` 闭合证书；与 `settle_model` 做 `diff --semantic` 在三条 DEC 上报告 `NoDifferenceInDomain`（退出码 `0`） |
| `T15` | `B1` 状态降级故障注入 | 在 `vouch-lower` 中故意丢弃自动 `s == old(s)` 或错绑 `inout` 终值元组时，`DEC-003` 触发 SIR 与 VCL 双算分歧（退出码 `4`），阻断签发证书 |
| `T16` | `VIR → Rust` 原生编译三路对拍 | `vouch codegen --target rust` 产物经 `rustc` 编译执行：覆盖 `> 128-bit` `BigInt`、`u64` 算术溢出失败、三条 DEC 及采样批次，`SIR == VCL == Compiled Rust`；未回滚候选在原生 Rust 中同样保留脏账本 |
| `T17` | 97,632 组扩展状态回归（R4 / R5 实证复现） | 在 97,632 组清结算输入上运行 Vouch 状态检查器：`settle_batch` 全部与 `settle_model` 对齐（`14,265` 提交，`0` 违规）；`settle_batch_no_rollback` 精确检出 **62,874** 组脏账本，其中 **10,962** 组余额非负的样本在无守卫与弱守卫下同样被 `AdapterOk` 捕获 |

---

## 7. 留待 `S1.2 / K1.1` 与 `S2 / K2` 的边界

1. **`S1.2 / K1.1`（下一批实施）**：
   - 反例自动缩减（按批次长度、账户集、金额有序最小化）；
   - 将有界域上的跨输入行为表 $T[x]$ 与大输出结构（如 `@nondet contract plan`）编码进 SAT/SMT 求解器；
   - 契约版本间 `S_old \ S_new` 语义精化检查；
   - K1 `.vpf` 证明格式与小核规则（结构归纳、受保护定义展开、上下文等式重写、线性算术证书），完成结算总额守恒的全称证明。
2. **`S2 / K2`**：
   - 运行时 `@verify(witness = ..., fallback = ...)` 包装壳织入；
   - 大账本持久化结构共享（CoW）或事务增量覆盖层（Delta Overlay）的 $O(1)$ 快照与发布事件隔离验收；
   - `AdapterOk` 与专用 Checker 可靠性全称证明、外部求解器 Alethe 证明重建。
