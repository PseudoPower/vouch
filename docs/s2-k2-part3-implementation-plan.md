# S2.3 / K2.2 实施计划 · 跨函数值级 Witness `Checked<T, P>` 与清结算全法则证明

依据 [架构 v5](mvp-architecture.md) §§1.4、2.3、5.1–5.3、6.2、7.1–7.3、8，衔接已落地的 [S2.1/K2.0 增量隔离与 Witness 包装壳](s2-k2-part1-implementation-plan.md) 与 [S2.2/K2.1 Alethe 2.0 外部证明重建](s2-k2-part2-implementation-plan.md)（基线 `d15db47`，T63–T83 全绿，268 项测试通过）。

本计划是 **S2 / K2 三阶段路线**的收官阶段 **Stage 3（`S2.3 + K2.2`）**：

- **目标 A · 跨函数一等值级 Witness `Checked<T, P>`**：把 Stage 1 的函数内路径事实（L1 `PathFacts`）升级为跨函数、不可伪造的精化载体类型 `Checked<T, P>`。运行期经由 `Checked::check(x) -> Option<Checked<T, P>>` 一次检验即可在下游免重检直接消费；静态路径经由 `Checked::from_proved(x) -> Checked<T, P>` 零开销构造，分别由 `PathFacts` 自动消解、`.vpf` 手写归纳证明或 `.alethe` 外部证明重建消解，并经过 `vouch-kernel` 拓扑防环核验。
- **目标 B · 清结算四条 Law 全量全称证明**：新增 `examples/settlement/proofs/all_laws.vpf`，从第一性原理出发同时完成 `examples/settlement/v1.vch` 中 `settle_model` 的全部 4 条契约 Law（`conservation`、`empty_batch`、`split_two`、`swap_neighbors`），使 `audit --no-cache` 中 `settle_model` 的 `unproved_obligations` 清零；同时原样保留 `examples/settlement/proofs/conservation.vpf` 作为局部覆盖对比基线。
- **目标 C · 版本明确递进与严格防伪**：同步升级 `SIR_VERSION = "sir-s2-v1"`、`VIR_VERSION = "vir-s2-v1"`、`VCL_VERSION = "vcl-k2-v2"`，清结算与 `Checked<T, P>` 旧版本证书（`vcl-k1-*`、`vcl-k2-v1`）在 `audit --no-cache --cert` 中一律以退出码 `4` 明确拒绝；未完成静态证明的 `Checked::from_proved` 严禁通过小核准入与 `vouch codegen` 安全 Rust 生成。

---

## 1. 阶段目标与核心演示场景

### 1.1 跨函数 `Checked<T, P>` 四条消解路径（`examples/checked/v1.vch`）

```rust
pub type SortedInts = Checked<List<Int>, is_sorted>
pub type NonNegInt  = Checked<Int, is_nonneg>
pub type NonZeroInt = Checked<Int, is_nonzero>

pub total fn is_sorted(xs: List<Int>) -> bool { ... }
pub total fn is_nonneg(x: Int) -> bool { x >= 0 }
pub total fn is_nonzero(x: Int) -> bool { x != 0 }

// 1. 运行期一次性检查：下游消费 SortedInts 无需重跑 is_sorted，小核读取 P(s.value())
pub total fn head_if_sorted(xs: List<Int>) -> Option<Int> {
    match SortedInts::check(xs) {
        Some(s) => s.value().get(0),
        None => None,
    }
}

// 2. 函数内 PathFacts 自动消解 Checked::from_proved（不变量直通内置算术域）
pub total fn nonzero_reciprocal_bound(x: Int) -> Option<NonZeroInt> {
    if x == 0 {
        None
    } else {
        Some(Checked::<Int, is_nonzero>::from_proved(x))
    }
}

//    下游拿到 NonZeroInt 后，PathFacts 自动把 is_nonzero(nz.value()) 展开为 nz.value() != 0，
//    直接放行内置整数除法定义域检查：
pub total fn safe_div(a: Int, nz: NonZeroInt) -> Int {
    a / nz.value()
}

// 3. 跨步骤语义证成：由 .vpf 证明 CheckedConstruct 义务并借助 checked_pred 推导后置条件
pub total fn pair_sorted(a: Int, b: Int) -> SortedInts {
    SortedInts::from_proved(if a <= b { [a, b] } else { [b, a] })
}

// 4. 由 .alethe 外部证明重建消解 CheckedConstruct 义务
pub total fn clamp_nonneg(x: Int) -> NonNegInt {
    NonNegInt::from_proved(if x >= 0 { x } else { 0 })
}
```

典型 CLI 工作流：

```sh
# 1. 用 .vpf 证明 pair_sorted::checked::checked_0 与后置条件并无缓存审计
vouch prove examples/checked/v1.vch \
  --proof examples/checked/proofs/checked_sorted.vpf \
  --cert-out target/certs/checked_sorted.vcert

vouch audit --no-cache --show pair_sorted \
  --proof examples/checked/proofs/checked_sorted.vpf \
  --cert target/certs/checked_sorted.vcert \
  examples/checked/v1.vch

# 2. 用 .alethe 证明 clamp_nonneg 的 CheckedConstruct 义务并无缓存审计
vouch prove examples/checked/v1.vch \
  --alethe examples/checked/proofs/clamp_nonneg.alethe \
  --target clamp_nonneg \
  --obligation checked:clamp_nonneg/checked_0@clamp_nonneg \
  --cert-out target/certs/clamp_nonneg.vcert

vouch audit --no-cache --show clamp_nonneg \
  --alethe examples/checked/proofs/clamp_nonneg.alethe \
  --obligation checked:clamp_nonneg/checked_0@clamp_nonneg \
  --cert target/certs/clamp_nonneg.vcert \
  examples/checked/v1.vch

# 3. 安全 Rust 代码生成：未提供必需证明的 from_proved 必须被 fail-closed 拒绝，
#    同时提供 v1.vch 中 pair_sorted (.vpf) 与 clamp_nonneg (.alethe) 证明后可通过门禁
vouch codegen examples/checked/v1.vch --target rust \
  --proof examples/checked/proofs/checked_sorted.vpf \
  --alethe examples/checked/proofs/clamp_nonneg.alethe \
  --proof-target clamp_nonneg \
  --obligation checked:clamp_nonneg/checked_0@clamp_nonneg \
  -o target/gen/checked_verified.rs
```

### 1.2 清结算四条 Law 全量证明（`examples/settlement/proofs/all_laws.vpf`）

```sh
vouch prove examples/settlement/v1.vch \
  --proof examples/settlement/proofs/all_laws.vpf \
  --cert-out target/certs/settlement_all_laws.vcert

vouch audit --no-cache --show settle_model \
  --proof examples/settlement/proofs/all_laws.vpf \
  --cert target/certs/settlement_all_laws.vcert \
  examples/settlement/v1.vch
```

| 场景 | 必须观察到的结果 |
| --- | --- |
| 非法谓词类型 `Checked<T, P>`（含 `requires`、`plain`/`pure`、`inout`、签名不匹配、`@verify`、环状类型谓词） | 前端在 `sema` 直接拒绝，报 `DiagCode::E0217InvalidCheckedType`（`E0217`）与精准 `Span` |
| `Checked::check` 运行期包装壳 | `SortedInts::check(xs)` 在 `vouch-explore` 与生成 Rust 中返回 `Option`；`NonZeroInt` 解包 `.value()` 时自动消解 `a / nz.value()` 的除零义务 |
| 未证的 `Checked::from_proved` | `vouch-kernel` 报 `UnresolvedCheckedConstruct`，`audit` 显式列出未决 `CheckedConstruct` 义务，`vouch codegen` 拒绝生成代码（退出码 `2`） |
| 伪造 `from_proved` / 自展开绕过 / 篡改谓词 | SIR 运行时求值 `check`/`falsify` 与小核 `eval_closed` 均复检 `P(v)` 捕获伪造值；两阶段拓扑准入禁止在 `def` 自己的 `CheckedConstruct` 证明中展开 `def`；修改谓词 `P` 本体后旧 `.vcert` 退出码 `4` |
| Rust 私有字段封装 | 生成代码中的 `__vouch_checked::Checked<T, P>` 内值字段私有、无公开构造器，外部 crate 试图构造 `Checked { value: ... }` 或调用 `__from_proved` 必致 `rustc` 编译失败 |
| `examples/settlement/proofs/all_laws.vpf` | `conservation`、`empty_batch`、`split_two`、`swap_neighbors` 4 条定理一次全证，签发 4 张 `vcl-k2-v2` 证书，`audit` 中 `settle_model` 的 `unproved_obligations` 数量为 `0` |
| 旧版 `vcl-k2-v1` / `vcl-k1-*` 证书复用 | `audit --no-cache --cert` 明确以退出码 `4` 拒绝，要求按 `vcl-k2-v2` 重签 |

---

## 2. 工程边界、版本升级与 12-Crate 拓扑

维持现有 **12-crate** 工作区结构与 `#![forbid(unsafe_code)]`，不新增外部依赖：

| 常量 | 本阶段值 | 语义说明 |
| --- | --- | --- |
| `SIR_VERSION` | `"sir-s2-v1"` | 新增 `ValType::Checked`、`TypedExprKind::{CheckedCheck, CheckedFromProved, CheckedValue}` 与谓词依赖哈希 |
| `VIR_VERSION` | `"vir-s2-v1"` | 新增 `VirType::Checked` 与 `VirExpr::{CheckedCheck, CheckedFromProved, CheckedValue}` |
| `VCL_VERSION` | `"vcl-k2-v2"` | 清晰区分 K2.0/K2.1（`vcl-k2-v1`）与 K2.2（`Checked<T, P>` + `CheckedConstruct` + `CheckedPred`）小核证书 |

```text
crates/
  vouch-front/         新增 E0217、ValType::Checked、Turbofish 语法 `Checked::<T, P>::...`、
                       先声明收集 FnId Pass、Checked 谓词可准入性检查与禁止直接可变方法调用
  vouch-sir/           升级 sir-s2-v1；semantic_digest 覆盖 ValType::Checked 传递谓词依赖
  vouch-kernel/        升级 vcl-k2-v2；VclType::Checked / VclValue::Checked / VclTerm::Checked*、
                       PropertyKind::CheckedConstruct、ReduceRule::CheckedValueFromProved、ProofStep::CheckedPred、
                       checked_site_vc_prop + admit_env_with_proof_module（零向上依赖不变）
  vouch-lower/         预序编号 CheckedFromProved 构造点并独立生成 CheckedConstruct 义务；谓词纳入可达集
  vouch-explore/       新增 SirValue::Checked；check/falsify 对 CheckedFromProved 运行期双重检查并缩减合法值
  vouch-proof/         支持 Checked<T, P>、.value()、checked_pred 策略与两阶段证明准入
  vouch-alethe/        支持 Checked sort / checked_value 投影与 CheckedPred（拒绝偷带任意谓词假设）
  vouch-vir/           升级 vir-s2-v1；降级 Checked 类型与构造/解包表达式（保留 CheckedCheck 谓词函数）
  vouch-codegen-rust/  发射私有字段 __vouch_checked::Checked<T, __VouchPred_P>；from_proved 零开销透传
  vouch-cli/           升级 check / prove / audit（vcl-k2-v2 + CheckedConstruct）与 codegen fail-closed 门禁
```

### 四条不可突破的工程红线

1. **`vouch-kernel` 零向上依赖**：仅依赖 `num-bigint`、`num-traits`、`serde`、`sha2`，绝不引入 `vouch-front`、`vouch-sir`、`vouch-lower`、`vouch-proof` 或 `vouch-alethe`。
2. **禁止自举循环展开（No Circular Self-Unfolding）**：若定义 `def` 含需要人工/外部证明的 `CheckedFromProved` 位点 `site_id`，`admit_env_with_proof_module` **必须**在严格先于 `def` 的 `partial_admitted: AdmittedEnv` 下核验该位点的 `CheckedConstruct` 证明——因此证明脚本在证成 `def` 自己的 `CheckedFromProved` 义务时**绝不可能展开 `def` 自身**；且同一函数内多个静态位点按升序核验。
3. **禁止未证静态跳过**：一旦 `from_proved` 无法由 `PathFacts`、闭合求值或独立小核证明消解，不仅 `admit_env` 拒绝将其作为全函数准入，而且 `vouch codegen` 在未提供有效通过证明时**必须 fail-closed（退出码 `2`）且不写入目标 Rust 文件**。
4. **`VclValue::Checked` 良构性自闭**：`TypeRegistry::check_value`（传入 `AdmittedEnv` 时）对任何出现的 `VclValue::Checked { pred, value, .. }` 额外用 `eval_closed` 复算 `pred(value) == true`，封死在证明字面量、模式或常量表中夹带非法 `Checked` 值的漏洞。

---

## 3. 核心机制的机械规则

### 3.1 前端与类型规则（`vouch-front` / `vouch-sir`）

1. **`Checked<T, P>` 类型形成（`E0217InvalidCheckedType`）**：
   - `T` 必须为良构 `ValType`；
   - `P` 必须解析为同一程序内的函数 `FnId`（非抽象 `contract` / 结构体 / 枚举）；
   - `P` 必须满足全部 6 项前提：
     1. 声明为 `total fn`（或 `spec` 生成体）；
     2. 恰好 1 个参数，且参数模式为 `ParamMode::In`（禁止 `inout`），类型与 `T` 完全相等；
     3. 返回类型精确为 `bool`；
     4. 自身及所实现的 `contract` 均无 `requires` 子句（即全类型域上总）；
     5. 未挂载 `@verify(...)` 策略（防止包装壳替换谓词原始语义）；
     6. 类型-谓词依赖图无环：`P` 的参数类型及体内不再循环依赖 `Checked<_, P>`。
2. **表面语法与读写规则**：
   - 解析器支持 `Ident::<Type1, Type2, ...>::method(args)` Turbofish 语法，兼容 `Checked::<List<Int>, is_sorted>::check(xs)` 与 `Checked::<List<Int>, is_sorted>::from_proved(xs)`；同时保留已有 `Enum::Variant(args)` 与类型别名形式 `SortedInts::check(xs)` / `SortedInts::from_proved(xs)` 以及上下文目标类型推导形式 `Checked::check(xs)` / `Checked::from_proved(xs)`。
   - 对类型为 `Checked<T, P>` 的值：只允许 `.value()` 无参只读访问（返回 `T`）；直接在 `Checked<T, P>` 上调用 `.push()`、`.set()`、`.insert()`、`.remove()` 等任何其他方法统一报错 `E0217InvalidCheckedType`。
   - 对 `Ast::Fn` 的签名预收集 pass 保证即使 `type SortedInts = Checked<List<Int>, is_sorted>` 写在 `total fn is_sorted(...)` 之前，也能稳定绑定 `pred_id`。
3. **不作为 `Map` 键**：`VclType::Checked` 不纳入有序标量 `is_valid_map_key`（只允许 `u64 | Int | Bool`）。

### 3.2 小核 `VCL` 表示、事实注入与拓扑核验（`vouch-kernel`）

1. **VCL 项与值语义**：
   - `VclType::Checked { inner: Box<VclType>, pred: DefId }`
   - `VclValue::Checked { inner_ty: VclType, pred: DefId, value: Box<VclValue> }`
   - `VclTerm::CheckedCheck { inner_ty, pred, expr, origin }`：求值 `expr -> v`，再求值 `Call(pred, [v])`；`true => Some(Checked(v))`，`false => None`。
   - `VclTerm::CheckedFromProved { site_id, inner_ty, pred, expr, origin }`：带有函数内唯一预序编号 `site_id`；求值时依然动态检查 `Call(pred, [v]) == Bool(true)`，否则 `StuckDomainError("checked_from_proved")`。
   - `VclTerm::CheckedValue { expr, origin }`：解包 `VclValue::Checked { value, .. }` 返回内部值。
2. **`PathFacts` 事实注入与算术域联动**：
   - 在函数入口（对直接 `Checked`-typed 参数）及每次 `check_domain` 检查 `VclTerm::CheckedValue { expr, .. }` 时，将：
     1. `Call(pred, [CheckedValue(expr)]) == true` 注入当前 `PathFacts`；
     2. 若 `try_subst_term(&pred_def.body, pred_def.params[0].0, &CheckedValue(expr))` 无捕获成功，则对该展开体进一步执行 `extract_facts(&subst_body, true, &mut facts)`。
   - 结果：例如 `total fn is_nonzero(x: Int) -> bool { x != 0 }`，在 `safe_div(a, nz)` 中 `nz.value()` 自动把 `nz.value() != 0` 写入 `facts.nonzero`，无需额外手写 `if nz.value() == 0` 即可消解 `a / nz.value()`。
3. **路径精确的 `checked_site_vc_prop(def, site_id)`**：
   - 给定函数定义 `def` 与其体内的 `CheckedFromProved { site_id: k, pred, expr }`，按精确控制流路径构造闭命题：
     $$\forall \text{params}.\; (\text{def.requires} \Rightarrow)\; \mathrm{BoolTrue}\big(\mathrm{vc\_term}(\text{def.body}, k)\big)$$
   - 其中 $\mathrm{vc\_term}(t, k)$ 在不包含位点 `k` 的无关 `if`/`match` 分支收缩为常量 `true`，在含 `k` 的分支保留沿途 `Let` 绑定、`if` 条件与 `match` 模式/守卫，并在位点 `k` 处替换成目标断言 `Call(pred, [expr])`。同一位点若在 `CheckedFromProved` 前已经可由 `PathFacts`（条件分支/断言/`can_discharge_callee_req`）或闭合常量求值直接消解，则不生成外部义务；仅未自动消解的位点生成 `PropertyKind::CheckedConstruct` 义务（`checked:<fn_name>/checked_<site_id>@<fn_name>`）。
4. **两阶段拓扑核验（`admit_env_with_proof_module`）**：
   - `unproved_checked_sites_in_env(&env)` 与 `admit_prefix_for_obligations(&env)` 先按拓扑序（将 `VclType::Checked.pred` 与 `CheckedCheck`/`CheckedFromProved.pred` 纳入依赖边）准入所有无需外部 `CheckedConstruct` 证明的前置定义，同时立即暴露任何除 `UnresolvedCheckedConstruct` 外的域错误或循环定义。
   - `admit_env_with_proof_module(env, obligations, proof_module, max_eval_steps, proof_source)` 对含未自动消解位点的定义 `d`，严格在仅包含**拓扑严格先于 `d` 的定义**之 `partial_admitted` 上逐个核验对应的 `CheckedConstruct` 定理（对照 `checked_site_vc_prop(d, site_id)` 做 α-等价校验），将通过核验的 `(d.id, site_id)` 记入 `verified_sites` 后放行 `d` 进入 `AdmittedEnv`；最终全环境均获准入后，再在完整 `AdmittedEnv` 上统一核验 `proof_module` 全部定理并签发绑定终版 `env_digest` 的 `UniversalCertificate`。
5. **新推理原语**：
   - `ReduceRule::CheckedValueFromProved`：`checked_value(checked_from_proved(e)) -> e`。
   - `ProofStep::CheckedPred(term)`：核验 `term` 具有良构 `VclType::Checked { pred, .. }` 且当前 `scope` / `hyps` 下 `term` 的定义域成立，直接推出 `BoolTrue(Call(pred, [CheckedValue(term)]))`。

### 3.3 Alethe 与 VPF 协作、Rust 封装及 CLI 门禁

- **`.vpf` 支持（`vouch-proof`）**：新增 `checked_pred <term> [as <hyp>];`、`Checked::<T, P>::from_proved(...)` / `Checked::<T, P>::check(...)` / `<Alias>::...` 与 `.value()` 项解析、`reduce` 内支持 `CheckedValueFromProved`，以及 `theorem ... for <fn>::checked::checked_<k>` 头部绑定。
- **Alethe 支持（`vouch-alethe`）**：`emit_obligation_smt2` 为每个 `VclType::Checked { inner, pred }` 声明未解释 sort 及投影函数 `|checked_value$<sort>|`，并在顶层声明全称断言 `(assert (<P> (|checked_value$<sort>| x)))`；重建器对 `(assume id (<P> (checked_value t)))`（仅当 `t` 的 VCL 类型为 `Checked<_, P>` 且名字符合当前 `pred`）重建为 `ProofStep::CheckedPred(t)`，非目标谓词仍以 `UntrustedAssume` 拒绝（退出码 `2`）。
- **安全 Rust 封装（`vouch-vir` / `vouch-codegen-rust`）**：生成私有字段包装体 `pub mod __vouch_checked { pub struct Checked<T, P> { value: T, _pred: PhantomData<P> } }` 与 `pub(super) fn __from_proved(value: T) -> Self`，每个谓词生成零大小标记枚举 `__VouchPred_<fn>` 及 `check(value: T) -> Option<Self>`；`from_proved` 降级后不产生任何运行期谓词检查开销；外部模块企图直接构造结构字面量或调用 `pub(super)` `__from_proved` 无法通过 `rustc` 编译。
- **CLI（`vouch-cli`）**：`vouch codegen` 新增可选 `--proof`、`--alethe`、`--target`、`--obligation`、`--fuel`；若待生成代码中任意可执行函数含 `CheckedFromProved`，必先在 `vouch-kernel` 验证全部静态构造点已消解，否则报 `E0301`（退出码 `2`）且不写文件。

### 3.4 `examples/settlement/proofs/all_laws.vpf` 证明蓝图

沿用 `conservation.vpf` 的零公理第一性原理方法，在全新文件 `examples/settlement/proofs/all_laws.vpf` 中为 `settle_model` 补齐全部 4 条 Law：

| 定理 | 证明结构与关键引理 |
| --- | --- |
| `settle_model::conservation` | 沿用 `map_sum_linearity`、`map_kronecker_absent/present`、`fold_until_only_rejects` 与 `fold_until_in_eq_out` |
| `settle_model::empty_batch` | `map_induct m` + `MapMapValuesEmpty` + `MapMapValuesInsert` 证明 `map_map_values(l, @lifted(map_values, 0), [[]]) == l`；展开 `settle_model(l, [])` 与 `FoldUntilNil`，引用契约前件 `nonnegative(l) == true` 直接得 `Outcome::Commit(l)` |
| `settle_model::split_two` | 引理证明 `for_step` 与 `fold_until` 对单笔 `(a,b,2)` 及双笔 `(a,b,1), (a,b,1)` 在 `a != b && map_contains(l, a) && map_contains(l, b)` 下均返回 `Continue(())`；再通过 `map_induct l` + `case_split (a == k)` / `(b == k)` + `lia` 证得 `map_map_values` 逐点相等，最终得两端 `settle_model` 全等 |
| `settle_model::swap_neighbors` | 对 `prefix` 做列表归纳（`list_induct prefix`）分别证明两阶段不等序对 `[a, b]` 与 `[b, a]` 在 `fold_until(..., prefix ++ ...)` 上与相邻二步条件严格等价，以及逐账户净额与总和在 `list_concat` 与 `map_induct` 下保持一致，最终分 `Return` / `Continue` 支与 `nonnegative` 分支收口 |

---

## 4. 模块拆解与并行波次（Workers `Model = Orchestrator (Carbon)`）

```mermaid
flowchart TD
    W1a["W1a · vouch-front + vouch-sir<br/>E0217 + ValType::Checked + Turbofish<br/>+ sir-s2-v1 + 谓词拓扑与依赖采集"]
    W1b["W1b · vouch-kernel (vcl-k2-v2)<br/>Checked 类型/值/项 + check_value 复核<br/>+ PathFacts 1步展开 + CheckedConstruct + 两阶段准入"]
    W2a["W2a · vouch-explore + vouch-vir (vir-s2-v1) + vouch-codegen-rust<br/>SirValue::Checked + 双检 + 私有字段 Checked 封装"]
    W2b["W2b · vouch-lower + vouch-proof + vouch-alethe<br/>位点编号/CheckedConstruct 义务 + checked_pred<br/>+ Alethe Checked sort 与 CheckedPred"]
    W3a["W3a · examples/settlement/proofs/all_laws.vpf<br/>4 条 Law 第一性原理完备证明"]
    W3b["W3b · vouch-cli + examples/checked + README/docs + T84–T95<br/>codegen 门禁 + Alethe/VPF 端到端示例与矩阵"]

    W1a --> W2a
    W1a --> W2b
    W1b --> W2b
    W2a --> W3b
    W2b --> W3a
    W2b --> W3b
```

- **第 1 波（并行）**：`W1a`（`vouch-front`, `vouch-sir`）与 `W1b`（`vouch-kernel`）。
- **第 2 波（并行）**：`W2a`（`vouch-explore`, `vouch-vir`, `vouch-codegen-rust`）与 `W2b`（`vouch-lower`, `vouch-proof`, `vouch-alethe`）。
- **第 3 波（并行）**：`W3a`（全新文件 `examples/settlement/proofs/all_laws.vpf`）与 `W3b`（`vouch-cli`, `examples/checked/`, `README.md`, 文档同步与 `T84`–`T95`）。

---

## 5. 验收测试矩阵（`T84`–`T95`）

在既有全部工作区测试（含所有历史审校测试，不篡改既有断言与 `conservation.vpf`）全绿基础上，新增 `crates/vouch-cli/tests/s2_k2_part3_checked_matrix.rs` 及各 crate 单元测试覆盖以下 12 组验收项：

| 编号 | 验证目标 | 必须断言的关键条件 |
| --- | --- | --- |
| **T84** | `Checked<T, P>` 非法定义静态拦截 | 非 `total`、带 `requires`、带 `inout`、参数/返回类型不匹配、挂载 `@verify`、循环 `Checked<_, P>` 谓词、直接对 `Checked` 调用 `.push()` 等，一律报 `E0217` 与精准 `Span` |
| **T85** | 运行期 `Checked::check` 与下游 `PathFacts` 联动 | `head_if_sorted` 与 `safe_div` 通过 `check --kernel` 及 `admit_env`；生成 Rust 与 SIR 行为一致；证明 `check(bad)` 返回 `None` 且不可伪造 |
| **T86** | `PathFacts` 自动消解 `Checked::from_proved` | `nonzero_reciprocal_bound` 与前置条件守卫调用无需额外 `.vpf`/`.alethe` 即通过 `admit_env`、CLI `check --kernel` 与 `codegen`；去掉 guard 时必被 `UnresolvedCheckedConstruct` + `codegen` 拒绝 |
| **T87** | `.vpf` 消解 `CheckedConstruct` 与 `checked_pred` | `examples/checked/proofs/checked_sorted.vpf` 证明 `pair_sorted::checked::checked_0` 与 `add_nonneg_impl`；`audit --no-cache` 展示 `CheckedConstruct` 为 `UniversalProved` |
| **T88** | `.alethe` 消解 `CheckedConstruct` 与防假设偷渡 | `examples/checked/proofs/clamp_nonneg.alethe` 证明 `clamp_nonneg::checked::checked_0` 且 `trusted_dependencies` 不含 `vouch-alethe`；把 `(assume ... (other_pred (checked_value x)))` 偷渡进 `.alethe` 必被退出码 `2` 拒绝 |
| **T89** | 禁止自举循环展开与伪造 `VclValue::Checked` | 对同一函数内的 `CheckedFromProved`，证明中企图 `unfold` 目标函数自身必被两阶段 `admit_env_with_proof_module` 拒绝；证明字面量/模式携带违背 `P` 的 `VclValue::Checked` 被 `TypeRegistry::check_value` 拒绝 |
| **T90** | `vouch codegen` 静态 `from_proved` fail-closed 门禁 | 对含未证 `from_proved` 的模块直接 `vouch codegen` 必返回退出码 `2` 且不写出 `.rs`；传入有效 `--proof` / `--alethe` 后成功生成安全 Rust |
| **T91** | Rust 私有字段封装防伪造 | 对 `codegen` 产出的 Rust 编译外部测试，`rustc` 必须拒绝直接构造 `__vouch_checked::Checked { value: ... }` 或调用 `pub(super) __from_proved(...)`；正常途径编译运行结果与 SIR 完全一致 |
| **T92** | `from_proved` 缺陷捕获与 `sir::Checked` 缩减 | 对绕过小核的错误实现调用 `check` / `falsify`，SIR 运行期双重求值必抓出无效 `from_proved`；`shrink` 对含 `Checked` 类型的输入始终保留谓词不变式 |
| **T93** | 版本迁移与谓词/来源篡改拒绝 | 传入 `vcl-k2-v1` / `vcl-k1-v2` 旧证书一律退出码 `4`；修改谓词 `P` 本体实现或互换 `.vpf`/`.alethe` 证书后 `audit --no-cache --cert` 一律退出码 `4` |
| **T94** | 清结算四条 Law 全量证明 | `prove` 与 `audit --no-cache --cert` 验证 `examples/settlement/proofs/all_laws.vpf`，一次性覆盖 `conservation`、`empty_batch`、`split_two`、`swap_neighbors`，`settle_model` 未证义务清零（`0`） |
| **T95** | 既有 `conservation.vpf` 局部覆盖回归不变 | `conservation.vpf` 仅覆盖 `conservation`，其余 3 条 Law 在 `audit` 中仍显式报告 `UnprovedUniversalObligation`，绝不虚标全证 |

### 整体验收命令

```sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
cargo run --locked -p vouch-cli -- prove examples/checked/v1.vch \
  --proof examples/checked/proofs/checked_sorted.vpf --cert-out target/k22_checked.vcert
cargo run --locked -p vouch-cli -- audit --no-cache --show pair_sorted \
  --proof examples/checked/proofs/checked_sorted.vpf --cert target/k22_checked.vcert examples/checked/v1.vch
cargo run --locked -p vouch-cli -- prove examples/checked/v1.vch \
  --alethe examples/checked/proofs/clamp_nonneg.alethe \
  --target clamp_nonneg --obligation checked:clamp_nonneg/checked_0@clamp_nonneg \
  --cert-out target/k22_clamp.vcert
cargo run --locked -p vouch-cli -- audit --no-cache --show clamp_nonneg \
  --alethe examples/checked/proofs/clamp_nonneg.alethe \
  --obligation checked:clamp_nonneg/checked_0@clamp_nonneg \
  --cert target/k22_clamp.vcert examples/checked/v1.vch
cargo run --locked -p vouch-cli -- prove examples/settlement/v1.vch \
  --proof examples/settlement/proofs/all_laws.vpf --cert-out target/k22_settle_all.vcert
cargo run --locked -p vouch-cli -- audit --no-cache --show settle_model \
  --proof examples/settlement/proofs/all_laws.vpf --cert target/k22_settle_all.vcert examples/settlement/v1.vch
```
