# S2.2 / K2.1 实施计划 · Alethe 2.0 外部证明重建与防伪验收

依据 [架构 v5](mvp-architecture.md) §§5.3、6.4、7.3、8，衔接已落地的 [S2.1/K2.0 增量隔离与 Witness 包装壳](s2-k2-part1-implementation-plan.md) 及 [S2.1/K2.0 评审修复](s2-k2-part1-review.md)（基线 `18b5ddc`，T63–T73 全绿）。

本计划是 **S2 / K2 三阶段路线**的 **Stage 2**：

- **目标**：在不把外部 SMT 求解器或文本解析器纳入小核可信基（TCB）的前提下，新增独立的不受信重建 crate **`crates/vouch-alethe`**，将 Alethe 2.0 证明（Core 命题/归结 + QF_UF + QF_LIA）逐条翻译为类型化的 `vouch_kernel::ProofStep`，交由 `vouch-kernel`（`vcl-k2-v1`）独立复核并签发绑定源码义务与策略摘要的证书（`proof_source = "alethe-reconstructed"`）。
- **核心红线**：
  1. 第三方求解器（如 `cvc5`）与 `vouch-alethe` **绝不进入 `trusted_dependencies`**；
  2. 遇到 `trust`、`hole`、`all_simplify` 或任何未支持 `:rule` 时**严格 fail-closed 返回 `Unknown`（退出码 `3`）**，绝不签发证书；
  3. 任何篡改结论、删前提、改 Farkas 系数、偷带 `(assume ...)` 公理、跨义务复用或更改策略/源码后的旧证书，一律被重建器或 `vouch-kernel` 拒绝；
  4. 干净检出零外部二进制依赖全绿（内置标准 `cvc5` 格式离线 `.alethe` 证明与 8 类篡改负向套件；`--solver cvc5` 作为可选实时外调通道）。

---

## 1. 阶段目标与核心演示命令

### 1.1 离线 Alethe 外部证明重建与无缓存审计

```sh
# 1. 重建 abs_ok 非负性 Alethe 证明（DefUnfold + ite + la_generic Farkas + resolution）
vouch prove examples/abs/strict.vch \
  --alethe examples/abs/proofs/abs_nonneg.alethe \
  --target abs_ok --obligation ensures:abs/ensures_0@abs_ok \
  --cert-out target/certs/abs_alethe.vcert

vouch audit --no-cache --show abs_ok \
  --alethe examples/abs/proofs/abs_nonneg.alethe \
  --obligation ensures:abs/ensures_0@abs_ok \
  --cert target/certs/abs_alethe.vcert \
  examples/abs/strict.vch

# 2. 用 Alethe 证明 plan_buggy_overdraft 的 CheckerSoundness，
#    并在 audit 中将 RuntimeChecked (UnprovedChecker) 升级为 RuntimeChecked (ProvedChecker)
vouch prove examples/plan/v1.vch examples/plan/candidates.vch \
  --alethe examples/plan/proofs/checker_soundness.alethe \
  --target plan_buggy_overdraft \
  --obligation checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft \
  --cert-out target/certs/plan_alethe.vcert

vouch audit --no-cache --show plan_buggy_overdraft \
  --alethe examples/plan/proofs/checker_soundness.alethe \
  --obligation checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft \
  --cert target/certs/plan_alethe.vcert \
  examples/plan/v1.vch examples/plan/candidates.vch
```

### 1.2 可选实时 SMT-LIB2 导出与 `cvc5` 外调

```sh
# 导出义务对应的 SMT-LIB2 查询（离线可用）
vouch prove examples/abs/strict.vch \
  --target abs_ok --obligation ensures:abs/ensures_0@abs_ok \
  --emit-smt2 target/smt/abs_nonneg.smt2 --alethe examples/abs/proofs/abs_nonneg.alethe

# 可选：本机安装 cvc5 时，实时调用 cvc5 --dump-proofs --proof-format-mode=alethe -> 重建 -> 小核复核
vouch prove examples/abs/strict.vch \
  --target abs_ok --obligation ensures:abs/ensures_0@abs_ok \
  --solver cvc5 --emit-alethe target/smt/abs_nonneg.alethe \
  --cert-out target/certs/abs_cvc5.vcert
```

| 场景 | 必须观察到的结果 |
| --- | --- |
| `abs_nonneg.alethe` 端到端证明与无缓存审计 | `vouch-kernel` 复核全部重建步骤，签发 `vcl-k2-v1` 证书，`proof_source = "alethe-reconstructed"`；`audit` 的 `trusted_dependencies` 不含 `vouch-alethe` 或 `cvc5`（退出码 `0`） |
| `plan` `checker_soundness.alethe` | 签发 `PropertyKind::CheckerSoundness` 证书，`audit --no-cache` 升级为 `RuntimeChecked (ProvedChecker)`（退出码 `0`） |
| 含 `trust` / `hole` / 未知 `:rule` 的 Alethe | 即使结论为真，仍返回 `Unknown`（退出码 `3`），不签发证书 |
| 篡改结论、删前提、篡改 Farkas 系数、偷带 `(assume ...)` | 被重建器或 `vouch-kernel` 拒绝（退出码 `2`），不签发证书 |
| 跨义务复用 / 修改源码或 `fallback` 策略后复用旧 `.vcert` / `.vpf` 与 `.alethe` 混用证书 | `audit --no-cache --cert` 明确拒绝（退出码 `4`） |
| 未安装 `cvc5` 时运行 `--solver cvc5` | 优雅返回 `Unknown`（退出码 `3`），不崩溃、不降级签发证书 |

---

## 2. 工程边界与 Crate 拓扑

在现有 11-crate 工作区基础上新增 1 个位于小核可信基之外的 crate `crates/vouch-alethe`（总计 12 个 crate，全工作区维持 `edition = "2024"` 与 `#![forbid(unsafe_code)]`）：

```text
crates/
  vouch-kernel/        K2.1 极简古典规则补全（NotIntro / ByContradiction / IntAntisym）
                       + check_proof_against_obligations_with_source(..., proof_source)
                       保持 VCL_VERSION = "vcl-k2-v1" 与零向上依赖
  vouch-alethe/        新增（不受信侧）：Alethe 2.0 词法/语法解析、VCL 项翻译、分片段重建为 ProofStep、
                       SMT-LIB2 义务导出与可选 cvc5 驱动
  vouch-proof/         verify_universal_cert_binding 增加可选 expected_proof_source 核验，防止 .vpf/.alethe 混用
  vouch-cli/           prove / audit 支持 --alethe / --target / --obligation / --solver cvc5 / --emit-smt2 / --emit-alethe
```

### 三条不可突破的隔离红线

1. **`vouch-kernel` 绝不解析 Alethe 且零外部求解器依赖**：小核只接受类型化 `ProofModule`，Alethe S-expression 解析、子句编码与 Farkas 分母通分全部在 `vouch-alethe` 完成；`vouch-kernel` 逐条复核重建后的 `ProofStep` 并检查与源码 `ProofObligation` 的 α-等价性。
2. **严禁偷渡公理（No Axiom Smuggling）**：`vouch-kernel` 不存在无约束的全局 `Assume`；在 `vouch-alethe` 中，Alethe `(assume id P)` 只允许匹配：(a) 目标义务自身的前件；(b) 反证法下的目标否定结论 `¬Q`；(c) 局部 `anchor` 子证明引入的假设；(d) 已准入无前提 `VclDef` 的定义展开（实际翻译为 `ProofStep::DefUnfold` 交小核复核）。其余任意 `(assume ...)` 一律报 `AletheError::UntrustedAssume` 拒绝。
3. **不破坏既有 `vcl-k2-v1` 证书与 S2.1 策略绑定**：Stage 1 已预留 `VCL_VERSION = "vcl-k2-v1"` 与 `UniversalCertificate.proof_source`；本阶段沿用 `vcl-k2-v1`（并继续以退出码 `4` 拒绝 `vcl-k1-v1`/`vcl-k1-v2`），且 `source_policy_digest` 经由 `AdmittedEnv.env_digest` 自动绑定到 Alethe 证书上（延续 T69）。

### 固定跨 Crate 契约

| 接口 / 类型 | 语义契约 |
| --- | --- |
| `vouch_kernel::ProofStep::{NotIntro, ByContradiction, IntAntisym}` | 三条最小古典/整数推理原语，均检查类型、作用域与良定义性，零特设公理 |
| `vouch_kernel::check_proof_against_obligations_with_source` | 与 `check_proof_against_obligations` 完全相同的核验逻辑，允许显式标记 `proof_source`（`"vpf"` 或 `"alethe-reconstructed"`） |
| `vouch_alethe::parse_alethe(src: &str) -> Result<AletheProof, AletheError>` | 完整解析 Alethe 2.0 命令流（含 `assume`/`step`/`anchor`/`define-fun`/`(! t :named @pN)`/可选首行 `unsat`） |
| `vouch_alethe::reconstruct_for_obligation(src, module, lowered, admitted, ob) -> Result<ReconstructedAlethe, AletheError>` | 不受信重建器：输出类型化 `ProofModule` 与重建统计（步骤数、规则清单），不支持规则返回 `AletheError::UnsupportedRule` |
| `vouch_alethe::prove_alethe_obligation(...) -> Result<AletheProveOutput, AletheError>` | 先调用 `reconstruct_for_obligation`，再提交 `vouch_kernel::check_proof_against_obligations_with_source(..., "alethe-reconstructed")` 签发证书 |
| `vouch_alethe::emit_obligation_smt2(admitted, ob) -> Result<String, AletheError>` | 导出受支持 QF_UF + QF_LIA 义务的标准 SMT-LIB2 反驳脚本 |
| `vouch_alethe::run_cvc5_alethe(smt2, cmd, timeout_ms) -> Result<String, AletheError>` | 可选外调 `cvc5 --dump-proofs --proof-format-mode=alethe --proof-alethe-res-pivots`，缺失二进制时报 `SolverUnavailable` |

---

## 3. 核心机制的机械规则

### 3.1 `vouch-kernel` 最小古典原语补全（`K2.1a`）

在 `crates/vouch-kernel/src/proof.rs` 仅新增 3 个小而自包含的 `ProofStep` 变体（同步更新 `collect_all_vars_step` 与 `encode_step_canon`）：

1. **`NotIntro { hyp_name: String, prop: VclProp, proof_of_false: Box<ProofStep> }`**：
   - 检查 `tc_prop(prop, scope)` 与 `check_prop_defined_in_hyps(prop, scope, hyps)`；
   - 在 `hyps ∪ { hyp_name => prop }` 下验证 `proof_of_false`，要求其推导结论满足 `is_absurd_prop(&derived)`（如 `BoolTrue(false)`）；
   - 产出 `VclProp::Not(Box::new(prop.clone()))`。
2. **`ByContradiction { hyp_name: String, target: VclProp, proof_of_false: Box<ProofStep> }`**：
   - 检查 `tc_prop(target, scope)` 与 `check_prop_defined_in_hyps(target, scope, hyps)`；
   - 在 `hyps ∪ { hyp_name => VclProp::Not(Box::new(target.clone())) }` 下验证 `proof_of_false`，要求其推导结论满足 `is_absurd_prop(&derived)`；
   - 产出 `target.clone()`。
3. **`IntAntisym { le_proof: Box<ProofStep>, ge_proof: Box<ProofStep> }`**：
   - 分别验证 `le_proof` 推出 `a <= b`（`BoolTrue(a <= b)` / `Eq(a <= b, true)` / `Not(a > b)` 等价形式）且 `ge_proof` 推出 `b <= a`（或 `a >= b`），且 `a, b` 均为 `VclType::Int` 且 α-等价匹配；
   - 产出 `VclProp::Eq(a, b)`（直接支撑 Alethe `la_disequality`）。

### 3.2 子句的负蕴含链编码（零 `VclProp` 改动）

为避免改动 `VclProp` 结构并使任意长度、任意字面序的 Alethe 子句 `(cl L_1 ... L_k)` 与归结规则（`resolution` / `th_resolution`）在多项式大小内重建，统一将子句编码为：

$$\mathrm{enc}([L_1, \dots, L_k]) \;\triangleq\; \neg L_1 \Rightarrow \neg L_2 \Rightarrow \dots \Rightarrow \neg L_k \Rightarrow \bot \qquad (\bot \equiv \texttt{BoolTrue(false)})$$

- **空子句 `(cl)`**：直接就是 $\bot$。
- **任意命题 `P` ↔ 单元子句 `(cl P)`**：
  - `P` → `¬P ⇒ ⊥`：`ImplIntro(h, ¬P, Contradiction(P, Assume(h), ⊥))`；
  - `¬P ⇒ ⊥` → `P`：`ByContradiction(h, P, ModusPonens(cl, Assume(h)))`。
- **多前提归结 `resolution` / `th_resolution`（支持显式 `:args` 消元主元与自动互补字面搜索）**：
  - 目标子句 `[R_1, ..., R_m]` 通过 $m$ 层 `ImplIntro` 引入 `h_i: ¬R_i`；
  - 对前提链 `C_1, C_2, ..., C_r` 按二元归结顺序逐步消去主元 `P_j`：用 `Cut`（或局部 `ByContradiction`）逐层导出中间子句，最终向最后一条子句喂入所有假设推出 `⊥`，AST 规模严格为 $O(\sum |C_j|)$，无指数爆炸。
- **外层目标包装（反证法闭环）**：
  - 对义务 `∀ x_1...x_n. A_1 ⇒ ... ⇒ A_m ⇒ Q`：
  - 外层使用 `ForallIntro` 剥离量词参数，`ImplIntro` 引入各前件 `A_i`，再用 `ByContradiction` 引入否定结论 `¬Q`；
  - 将 Alethe 的每条 `step` 按依赖拓扑序依次 `Cut` 到当前假设上下文中，最终空子句 `(cl)` 直接给出 `⊥`，完成对 `Q` 的证明！

### 3.3 `crates/vouch-alethe` 支持的 Alethe 2.0 规则全表

| 片段 | 支持的 `:rule` | 重建到的 `vouch-kernel` 规则 |
| --- | --- | --- |
| **结构与假设** | `assume`（仅限前件 / `¬Q` / `anchor` 局部假设 / 已准入定义展开）、`anchor` + `subproof`、`reordering`、`contraction`、`weakening` | `Assume`、`DefUnfold`、`ImplIntro`、`ForallIntro`、`Cut` |
| **Core 命题与归结** | `true`、`false`、`not_not`、`and`、`and_pos`、`and_neg`、`not_and`、`or`、`or_pos`、`or_neg`、`not_or`、`implies`、`implies_pos`、`implies_neg`、`not_implies1`、`not_implies2`、`equiv_pos1/2`、`equiv_neg1/2`、`equiv1/2`、`not_equiv1/2`、`ite_intro`、`ite1`、`ite2`、`not_ite1`、`not_ite2`、`resolution`、`th_resolution` | `ImplIntro`、`ModusPonens`、`AndIntro`、`AndElimLeft/Right`、`NotIntro`、`ByContradiction`、`Contradiction`、`CaseSplit`、`StepReduce::{IfTrue, IfFalse}` |
| **QF_UF 与定义展开** | `refl`、`symm`、`trans`、`cong`、`eq_reflexive`、`eq_transitive`、`eq_congruent`、`eq_congruent_pred`、`eq_simplify`、`def_unfold`、`beta` | `Refl`、`Sym`、`Trans`、`Cong`、`Rewrite`、`DefUnfold`、`StepReduce::LetBeta` |
| **QF_LIA** | `la_generic`（整数或有理数 Farkas 系数 `:args (c_1 ... c_k)`，按最小公倍数去分母转为精确 `BigInt` 乘子）、`la_disequality`、`la_totality`、`la_tautology`、`lia_generic`、`sum_simplify`、`prod_simplify`、`comp_simplify` | `LinearArith`、`IntAntisym`、`CaseSplit`、`ByContradiction` |
| **明确拒绝（Fail-Closed）** | `trust`、`hole`、`all_simplify`、位向量/数组规则或任何未知 `:rule` | 返回 `AletheError::UnsupportedRule` → CLI 报告 `Unknown`（退出码 `3`），**绝不签发证书** |

### 3.4 Alethe 项翻译与安全防线

1. **符号解析**：
   - 将目标 `ProofObligation` 剥离顶层 `Forall` 后，建立变量名（支持源码参数名及 `v$<id>` 规范名）到 `(VarId, VclType)` 的绑定表，并检查词法作用域内 `let` / `anchor` 的新鲜变量分配（绝不与外层 `VarId` 冲突）。
   - 解析 `Int` 字面量、`(- n)`、`true`/`false`、`+`/`-`/`*`/`=`/`distinct`/`<`/`<=`/`>`/`>=`/`and`/`or`/`not`/`=>`/`ite`、已准入 `VclDef` 调用（按函数名精确查找 `AdmittedEnv`）、容器操作（`map_keys`、`map_values_list`、`list_sum`、`list_len`、`map_contains` 等）以及 `define-fun` 宏与 `(! term :named @pN)` 共享项。
   - 对非法的 `Int`/`Bool` 类型混用、未声明符号、参数个数不匹配、循环步骤引用、未闭合括号、空/越界共享名，均返回清晰 `AletheError`（零 panic）。
2. **`la_generic` 严格系数校验**：
   - `:args` 个数必须与子句中字面量个数严格一致（或对缺失系数显式拒绝，不猜测/搜索补系数——保证外部求解器提供的 Farkas 证书本身被如实校验，篡改系数必败！）。
   - 每个系数解析为有理数 $p_i / q_i$（$q_i > 0$），取 $L = \mathrm{lcm}(q_1, \dots, q_k)$，得到精确整数权重 $w_i = p_i \cdot (L / q_i)$，校验不等式权重非负并直接交给 `ProofStep::LinearArith` 复核。

---

## 4. 模块拆解与并行任务 DAG

```mermaid
flowchart TD
    A1["A1 · vouch-kernel (K2.1a)<br/>NotIntro / ByContradiction / IntAntisym<br/>+ check_proof_against_obligations_with_source"]
    A2["A2 · crates/vouch-alethe (新增)<br/>Alethe 2.0 解析器 + 项翻译 + 分片段重建<br/>+ SMT-LIB2 导出与可选 cvc5 驱动"]
    A3["A3 · vouch-proof<br/>verify_universal_cert_binding 增加 proof_source 核验"]
    A4["A4 · vouch-cli + 示例 + T74–T83<br/>prove/audit --alethe/--obligation/--solver cvc5<br/>+ abs/plan .alethe 样例 + 8 类防伪矩阵 + README"]

    A1 --> A2
    A1 --> A3
    A2 --> A4
    A3 --> A4
```

- **第 1 波**：`A1`（`vouch-kernel` 最小古典规则与 `proof_source` 透传）。
- **第 2 波（并行）**：`A2`（全新 `crates/vouch-alethe`）与 `A3`（`vouch-proof` 证书绑定检查 `proof_source`）文件完全不相交，并行开发验证。
- **第 3 波**：`A4`（`vouch-cli` 命令接入、`examples/abs/proofs/abs_nonneg.alethe`、`examples/plan/proofs/checker_soundness.alethe`、`crates/vouch-cli/tests/s2_k2_part2_alethe_matrix.rs` `T74`–`T83`、`README.md` 与全工作区验证）。

---

## 5. 验收测试矩阵（`T74`–`T83`）

在保留既有全部工作区测试（含 `s2_k2_part1_review` T63–T73）零修改全绿的前提下，新增 `crates/vouch-cli/tests/s2_k2_part2_alethe_matrix.rs` 及 `vouch-kernel`/`vouch-alethe` 单元测试覆盖以下 10 组验收项：

| 编号 | 验证目标 | 必须断言的关键条件 |
| --- | --- | --- |
| **T74** | `abs_ok` Alethe 端到端证明与审计 | `prove --alethe` 签发 `vcl-k2-v1` 证书（`proof_source = "alethe-reconstructed"`）；`audit --no-cache --alethe --cert` 通过且 `trusted_dependencies` 不包含 `vouch-alethe` 或 `cvc5` |
| **T75** | `plan` `CheckerSoundness` Alethe 证明 | 用 `checker_soundness.alethe` 证明 `plan_buggy_overdraft::checker_soundness::ensures_0`；`audit --no-cache --alethe --cert` 将状态从 `RuntimeChecked (UnprovedChecker)` 升级为 `RuntimeChecked (ProvedChecker)` |
| **T76** | Core / QF_UF / QF_LIA 片段完备覆盖 | 单测与端到端覆盖 `refl`/`symm`/`trans`/`cong`/`eq_congruent`、有理数 Farkas `la_generic`（含 `(/ 1 2)` 通分）、`la_disequality`（`IntAntisym`）、`la_totality`、`anchor` 子证明与 `@pN` 共享项 |
| **T77** | `trust` / `hole` / 未知规则 fail-closed | 含 `trust`、`hole`、`all_simplify`、未知 `:rule` 的 Alethe 文件即使结论成立也必返 `Unknown`（退出码 `3`）且零证书 |
| **T78** | 篡改结论与删除前提拒绝 | 修改某步子句结论或删除必要 `:premises` 必被拒绝（退出码 `2`）且零证书 |
| **T79** | 篡改 Farkas 系数拒绝 | 翻转 `la_generic` 系数符号或篡改乘子必被 `vouch-kernel::LinearArith` 拒绝（退出码 `2`）且零证书 |
| **T80** | 偷渡 `(assume ...)` 公理拒绝 | `(assume a_fake (= 0 1))`、伪造定义体 `(assume a_bad (= (abs_ok x) 7))` 或任意未证命题一律拒绝（退出码 `2`）且零证书 |
| **T81** | 跨义务、策略变更与 `.vpf`/`.alethe` 证书混用拒绝 | 对错误 `--obligation` 重放有效 Alethe 被拒；改源码或换 `fallback` 后复用旧 Alethe `.vcert` 退出码 `4`；拿 `.vpf` 证书配 `--alethe`（或反之）退出码 `4` |
| **T82** | 格式破坏与变量捕获边界拒绝 | 非法 S-expression、未闭合括号、重复/前向/循环步骤 ID、悬空 `@pN` 引用、变量名碰撞全部返回结构化错误（退出码 `2`），零 panic |
| **T83** | `--emit-smt2` 导出与可选 `cvc5` 缺失降级 | `--emit-smt2` 产出括号平衡的标准 SMT-LIB2；`--solver cvc5 --solver-cmd /nonexistent/cvc5` 返回 `Unknown`（退出码 `3`）、零证书、零 panic |

### 整体验收命令

```sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
cargo run --locked -p vouch-cli -- prove examples/abs/strict.vch \
  --alethe examples/abs/proofs/abs_nonneg.alethe \
  --target abs_ok --obligation ensures:abs/ensures_0@abs_ok \
  --cert-out target/k21_abs_alethe.vcert
cargo run --locked -p vouch-cli -- audit --no-cache --show abs_ok \
  --alethe examples/abs/proofs/abs_nonneg.alethe \
  --obligation ensures:abs/ensures_0@abs_ok \
  --cert target/k21_abs_alethe.vcert examples/abs/strict.vch
cargo run --locked -p vouch-cli -- prove examples/plan/v1.vch examples/plan/candidates.vch \
  --alethe examples/plan/proofs/checker_soundness.alethe \
  --target plan_buggy_overdraft \
  --obligation checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft \
  --cert-out target/k21_plan_alethe.vcert
cargo run --locked -p vouch-cli -- audit --no-cache --show plan_buggy_overdraft \
  --alethe examples/plan/proofs/checker_soundness.alethe \
  --obligation checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft \
  --cert target/k21_plan_alethe.vcert examples/plan/v1.vch examples/plan/candidates.vch
```
