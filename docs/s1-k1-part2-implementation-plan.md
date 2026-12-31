# S1.2 / K1.1 实施计划 · 反例缩减、有限行为表求解与 `.vpf` 证明小核

依据 [架构 v5](mvp-architecture.md) §§3.2–3.3、5.2–5.3、6.1、6.4、8，衔接已落地的 [S0/K0 原型](s0-k0-implementation-plan.md) 与 [S1.1/K1.0 状态与代码生成闭环](s1-k1-implementation-plan.md)。

本阶段沿两条架构正交的主线并行推进，完成整个 S1/K1 里程碑：

- **`S1.2`（探索与求解线）**：实现确定性有序反例缩减（`vouch falsify`）与语料库重放（`verify/corpus/*.vcases.json`）；内置纯 Rust `#![forbid(unsafe_code)]` CDCL SAT 求解器（并支持 `--solver smtlib` 导出/外调 `z3`/`cvc5`）用于跨输入有限行为表探索（`vouch probe --solve-cross-laws`）；实现契约级语义对比与精化判定（`vouch diff --semantic --contracts`）。
- **`K1.1`（全称证明小核线）**：在不把文本解析器或外部求解器引入可信基的前提下，将 `vouch-kernel` 升级至 `vcl-k1-v1`，新增 8 条通用可核验推理规则（含 `ListInduct`、`MapInduct` 与 `LinearArith`）；通过小核外解析器 `vouch-proof` 编译可读 `.vpf` 证明脚本，端到端从第一性原理证明 `abs_ok` 非负性、`spec sum` 拼接可加性及 **`settle_model::conservation` 全称总额守恒**，签发 `.vcert` 证书并支持 `vouch audit --no-cache` 全量重验。

---

## 1. 阶段目标与四条核心演示命令

### 1.1 反例缩减与语料库重放（`S1.2a`）

当探索器在一个较大输入上捕获失败（例如多账户 + 多笔转账批次触发 `settle_batch_no_rollback` 的 `AdapterOkViolated`，或触发限额变异的 `split_two` 违例），`vouch falsify` 按显式声明的字典序逐步缩减输入，保留触发同一失败条件的更小反例并持久化到语料库：

```sh
vouch falsify examples/settlement/v1.vch examples/settlement/fast.vch \
  --target settle_batch_no_rollback --corpus target/corpus/settlement.vcases.json

vouch check examples/settlement/v1.vch examples/settlement/fast.vch \
  --target settle_batch_no_rollback --corpus target/corpus/settlement.vcases.json
```

### 1.2 跨输入有限行为表 SAT 求解与契约级精化对比（`S1.2b`）

S0 `probe` 在遇到跨输入 Law（如 `even_sym`、`swap_neighbors`、`split_two`）时只能跳过并报告 `LocalCandidate`（退出码 `3`）。本阶段启用内置 CDCL SAT 求解器直接在有限域 $X \times Y$ 上联合求解行为表 $T: X \to Y$：

```sh
# 在显式有限域上联合单点规则与跨输入 Law 求解全局可行性与歧义（零外部二进制依赖）
vouch probe examples/settlement/v1.vch --target settle \
  --domain examples/settlement/small_cross.toml --solve-cross-laws

# 对比两版契约的前置条件与允许行为集合（精化 vs 不兼容变更）
vouch diff --semantic --contracts examples/abs/loose.vch examples/abs/strict.vch \
  --target abs --input 'x=-2..=2' --output '-2..=2'
```

### 1.3 `.vpf` 全称证明与无缓存审计（`K1.1`）

```sh
# 小核独立核验 settle_model 全称守恒证明并签发 UniversalProved 证书
vouch prove examples/settlement/v1.vch \
  --proof examples/settlement/proofs/conservation.vpf \
  --cert-out target/certs/settlement_conservation.vcert

# 跳过任何缓存，从源码与 .vpf 重新在小核复核，并核对 .vcert 目标摘要绑定
vouch audit --no-cache \
  --proof examples/settlement/proofs/conservation.vpf \
  --cert target/certs/settlement_conservation.vcert \
  examples/settlement/v1.vch
```

| 命令 | 必须观察到的结果 |
| --- | --- |
| `vouch falsify ... --corpus ...` | 输出原始失败输入、缩减后输入、`shrink_steps`、`shrink_order` 与 `minimality`（未穷尽排除更小输入时标 `LocalMinimum`，不得冒充全局最小），写出 `.vcases.json`（退出码 `1`） |
| `vouch probe ... --solve-cross-laws` | 区分跨输入全局矛盾 `GlobalInfeasible`（退出码 `1`）、全局双表歧义 `GlobalAmbiguous`（退出码 `1`，附两张行为表及分歧点）与域内全局唯一 `BoundedGlobalUnique`（退出码 `0`），诚实列出未完全落入输入域的 `partially_grounded_laws` |
| `vouch diff --semantic --contracts` | `abs/loose.vch` → `abs/strict.vch` 判定 `RefinementInDomain` 并列出被排除的旧行为 `(x=-1, y=0)`；`settle@v1` → `settle@v2` 判定 `IncompatibleChange`（退出码 `1`） |
| `vouch prove` / `vouch audit --no-cache` | `settle_model::conservation` 通过 `vouch-kernel` 全部 8 条规则检查，签发 `scope = UniversalProved` 的 `.vcert`（退出码 `0`）；篡改证明步骤报退出码 `2`，篡改源码后复用旧 `.vcert` 报退出码 `4` |

---

## 2. 工程边界与 Crate 拓扑

全工作区保持 `edition = "2024"` 与 `#![forbid(unsafe_code)]`。在 S1.1 的 9 个 crate 基础上新增 2 个职责单一的 crate：

```text
crates/
  vouch-smt/           新增：纯 Rust CDCL SAT 求解器 + 有限行为表 CNF 编码 + SMT-LIB2 导出/外调
  vouch-proof/         新增：.vpf 可读证明脚本解析与编译为 VCL ProofTerm（位于小核 TCB 之外）
  vouch-kernel/        升级 vcl-k1-v1：类型化 ProofTerm 核验器、LinearArith、ListInduct、MapInduct
  vouch-explore/       新增 shrink.rs（有序缩减）、corpus 读写、接入 vouch-smt 行为表与契约级 diff
  vouch-lower/         复用既有 SIR → VCL 降级并导出符号表供 vouch-proof 绑定目标定义与摘要
  vouch-cli/           新增 falsify、prove；升级 probe --solve-cross-laws、diff --contracts、audit --no-cache
```

**三条不可突破的隔离红线：**

1. **`vouch-kernel` 零向上依赖**：`.vpf` 文本词法/语法解析全部放在 `vouch-proof`，外部 SAT/SMT 全部放在 `vouch-smt`，两者均不进入 `vouch-kernel`。小核只接受类型化 `ProofModule` 与 `AdmittedEnv`，独立重建每一步推导。
2. **`vouch-smt` 零外部二进制硬依赖**：默认后端为内置纯 Rust CDCL 求解器（不依赖 `z3`/`cvc5`），确保干净检出离线执行 `cargo test --workspace` 全绿；`--solver smtlib` 仅作为可选导出/外调通道，且求解器产出的结果**永不直接签发 `Proved` 证书**。
3. **证据范围诚实分层**：有限域 SAT 求解的 `BoundedGlobalUnique` 与单点 `EvalEq` 的 `ClosedInputEvalEq` 均不得冒充 `UniversalProved`；只有通过 `vouch-kernel::check_proof` 的全称定理才允许标记 `UniversalProved`，且同时披露 `SIR → VCL` 翻译信任假设。

| 接口 | 固定的数据与语义契约 |
| --- | --- |
| `vouch_smt::solve_cnf(formula, budget) -> SatResult` | 确定性纯 Rust CDCL（watched literals + 1-UIP + 冲突预算），返回 `Sat(model)`、`Unsat` 或 `BudgetExhausted` |
| `vouch_smt::solve_behavior_table(problem, backend, budget)` | 编码 $T: X \to Y$ 的精确唯一输出约束、单点剪枝与跨输入 Law 子句，支持一次求解可行性、加 blocking clause 求解全局歧义，及导出标准 `.smt2` |
| `vouch_explore::shrink_counterexample(module, target, fail, budget)` | 按固定字典序缩减反例，每步验证 `requires` 与同类失败复现，输出 `ShrinkReport`（含 `minimality` 诚实标签） |
| `vouch_explore::diff_contracts(old_mod, old_c, new_mod, new_c, doms, budget)` | 分别检验前提方向与 $S_{\text{old}} \setminus S_{\text{new}}$、$S_{\text{new}} \setminus S_{\text{old}}$，返回 `ContractDiffReport` |
| `vouch_proof::compile_vpf(vpf_src, sir_mod, lowered) -> ProofModule` | 解析 `.vpf` 文本并绑定目标函数/契约/符号到 `VclEnv` 中的 `DefId` 与 `VarId`（同时支持 `ProofModule` JSON 读写） |
| `vouch_kernel::check_proof(admitted, proof_mod) -> Result<Vec<UniversalCertificate>, KernelError>` | 独立核验每条引理与定理的每步推导、作用域、归纳假设、前提与最终目标，签发绑定 `target_digest` 与 `env_digest` 的 `.vcert` |

---

## 3. 核心机制的机械规则

### 3.1 有序反例缩减与语料库（`S1.2a`）

1. **严格定义的缩减序（`ShrinkOrder`）**：
   - 顶层输入参数按声明顺序组合；
   - `List<T>`：优先删减元素（先二分块删、再逐项单删，严格减小长度），再从左到右缩减各元素；
   - `Map<K, V>`：优先删除键（减小键数），再按键升序将各值向 `0` 二分收缩（如 $v \to 0, \lfloor v/2 \rfloor, v - \text{sign}(v)$）；
   - `Int` / `u64`：向 `0` 二分收缩；`Struct` / `Tuple` / `Enum`：递归缩减字段或 payload；`Bool`：`true -> false`。
2. **保真断言**：任一候选缩减输入 $x'$ 仅在同时满足以下两条时接受：
   - 对目标契约前置条件 $P_C(x')$ 求值为 `true`；
   - 运行候选仍产生**相同失败类型（`FailureDetail.kind`）与相同失败条件（`FailureDetail.condition`）**（防止缩减过程从一个业务 Bug 滑到另一个无关失败）。
3. **最小性标签**：
   - 仅当某个固定小阶域内穷尽验证了所有更小输入均不复现该失败，才标注 `ExhaustiveMinimalInOrder`；
   - 常规贪心缩减收敛到无单步可缩邻域时标注 `LocalMinimum`；预算耗尽标注 `ShrinkBudgetExhausted`。
4. **语料库格式（`verify/corpus/*.vcases.json`）**：JSON 列表保存 `target`、`contract_digest`、`failure_kind`、`condition`、`input`（规范 JSON 值）与 `shrink_order`。`vouch check --corpus` 在常规枚举和抽样之前优先重放语料库中的历史反例。

### 3.2 有限行为表 SAT/SMT 编码与契约精化 `diff`（`S1.2b`）

#### 有限行为表求解
给定确定性契约 $C$、显式有限输入域 $X = \{x_0, \dots, x_{n-1}\}$（经 $P_C(x_i)$ 过滤后的合法输入集）与候选输出域 $Y = \{y_0, \dots, y_{m-1}\}$：

1. **变量与精确唯一性编码**：为每个合法输入 $x_i$ 与该输入下满足全部单点约束 $R_C(x_i, y_j)$ 的合法输出 $y_j \in S_C(x_i)$ 分配布尔变量 $b_{i, j}$：
   - 若某合法输入 $S_C(x_i) = \emptyset$：当输出域穷尽类型时直接报 `Infeasible`，否则报 `NoResultInDomain`（沿用 S0 截断域诚实规则，不误报矛盾）。
   - 对每个 $x_i$ 加入至少一个子句 $\bigvee_{y_j \in S_C(x_i)} b_{i,j}$ 与至多一个子句（$|S_C(x_i)| \le 8$ 用两两互斥，更大时用顺序计数器 Sinz encoding，子句数 $O(|S_C(x_i)|)$）。
2. **跨输入 `SirLaw` 接地编码**：
   - 在有限参数实例域上展开每条跨输入 Law（如 `even_sym(x)`、`swap_neighbors(...)`、`split_two(...)`）；
   - 若某实例的任意契约调用实参落出 $X$，记录该 Law 进入 `partially_grounded_laws`（不丢弃其他落入 $X$ 的合法实例，但报告中必须显式披露仅检查了域内实例）；
   - 对调用点全部落入 $X$（索引为 $i_1, \dots, i_k$）的实例：
     - **常见二元等式快路径** `C(x_a) == C(x_b)`：对每个 $y \in S_C(x_a) \cup S_C(x_b)$ 生成紧凑双条件子句 $(b_{a, y} \to b_{b, y}) \land (b_{b, y} \to b_{a, y})$（某侧不在 $S_C$ 则直接单位子句 $\neg b$）；
     - **一般 $k$ 元跨输入谓词**：对允许值组合笛卡尔积求值，将不满足 Law 体的组合加入冲突子句 $\bigvee_{r=1}^k \neg b_{i_r, y_r}$。
3. **两步求解判定**：
   - **第 1 次求解**：若 `UNSAT` 且 `output_exhausts_type == true` 报 `GlobalInfeasible`（退出码 `1`）；若 `UNSAT` 但输出域为截断域报 `NoGlobalSolutionInDomain`（退出码 `3`，绝不把输出域截断升级为规约矛盾）；若预算耗尽报 `BudgetExhausted`（退出码 `3`）。
   - **第 2 次求解**：获得第一张行为表 $T_1$ 后，追加单条 blocking clause $\bigvee_{i} \neg b_{i, T_1[x_i]}$：
     - 若仍 `SAT`，得到第二张合规行为表 $T_2$ 与首个分歧点 $x^*$（$T_1[x^*] \neq T_2[x^*]$），报告 **`GlobalAmbiguous`**（退出码 `1`）；
     - 若 `UNSAT`，报告 **`BoundedGlobalUnique`**（退出码 `0`，同时报告 $X$、$Y$ 边界与 `partially_grounded_laws`）。
4. **SMT-LIB2 导出与外调（`--solver smtlib [--solver-cmd z3|cvc5]`）**：
   - 将相同问题导出为标准 `(set-logic QF_UF)` / `(set-logic QF_LIA)` SMT-LIB2 文本；未指定 `--solver-cmd` 时可仅导出/校验脚本文本（`--emit-smt2 <path>`），指定命令且本机存在对应求解器时通过子进程执行并解析 `sat`/`unsat`/`(get-value ...)`。

#### 契约级语义对比与精化判定（`diff --semantic --contracts`）
给定同一域 $X \times Y$ 上的两版契约 $C_{\text{old}}$ 与 $C_{\text{new}}$：

1. **前置条件对比**：搜索 `precondition_strengthened` 见证（$P_{\text{old}}(x) \land \neg P_{\text{new}}(x)$）与 `precondition_weakened` 见证（$\neg P_{\text{old}}(x) \land P_{\text{new}}(x)$）。
2. **共同域行为集合对比**：对满足 $P_{\text{old}}(x) \land P_{\text{new}}(x)$ 的每个输入 $x$，枚举 $y \in Y$，分别采集：
   - `removed_behaviors`：$y \in S_{\text{old}}(x) \setminus S_{\text{new}}(x)$；
   - `added_behaviors`：$y \in S_{\text{new}}(x) \setminus S_{\text{old}}(x)$。
3. **结论分级**：
   - `EquivalentInDomain`（退出码 `0`）：前置条件一致且 `removed` 与 `added` 均为空（仍标注有限域与省略的跨输入规则）；
   - `RefinementInDomain`（退出码 `1`，供人工审批收紧方向）：无 `precondition_strengthened`、无 `added_behaviors`、存在 `removed_behaviors`（例如 `abs/loose.vch` → `abs/strict.vch`）；
   - `IncompatibleChange`（退出码 `1`）：存在 `precondition_strengthened` 或存在 `added_behaviors`（例如 `settle@v1` → `settle@v2` 在 `DEC-001/002` 上新增原本不允许的 `Reject`）。

### 3.3 `K1.1` 证明内核规则（`vcl-k1-v1`）

为在不引入特设业务公理的前提下严格核验全称定理，在 `vouch-kernel` 中新增 `VclTerm::ListCons { head, tail, origin }`（全函数列表构造子，用于符号归纳步 `cons(h, t)`），并新增纯类型化命题 `VclProp` 与 8 类可机械核验的证明规则 `ProofStep`：

```text
VclProp ::= Eq(VclTerm, VclTerm)
          | BoolTrue(VclTerm)
          | Not(VclProp)
          | And(VclProp, VclProp)
          | Implies(VclProp, VclProp)
          | Forall { var: VarId, ty: VclType, body: Box<VclProp> }
```

| 规则族 | 核心形式 | 小核独立检查项 |
| --- | --- | --- |
| 1. 等式与符号归约 | `Refl` / `Sym` / `Trans` / `Cong` / `EvalEq` / `StepReduce` | 检查类型一致、构造子对齐与单步受限归约规则（`let`、`if true/false`、元组投影、`match`、`list_*` 在 `[]`/`cons(h, t)` 上的定义归约，以及下方规范 `Map` 代数归约 M1–M3） |
| 2. 上下文与命题 | `Assume(h)` / `ImplIntro` / `ModusPonens` / `AndIntro` / `AndElim` / `ForallIntro` / `ForallElim` / `Cut` / `UseLemma` | 严格检查假设在当前词法作用域内、无自由变量捕获、引理已先通过检查且无循环依赖 |
| 3. 分支分类 | `CaseSplit(cond, p_true, p_false)` / `MatchSplit(scrut, arms)` | 检查 `cond: Bool`；`MatchSplit` 检查覆盖目标枚举/`Option`/`Step` 的全部构造子，在各分支自动向 $\Gamma$ 加入等式事实 |
| 4. 受保护定义展开 | `DefUnfold { callee, args, precond_proofs }` | 仅允许展开已准入 `AdmittedEnv` 中的定义，且必须逐条用 `precond_proofs` 消解被调定义的 `requires` |
| 5. 上下文重写 | `Rewrite { eq_proof, dir, target_prop }` | 从已证等式 `a == b` 核验 `target_prop` 与原命题仅在合法子项位置发生 `a ↔ b` 替换 |
| 6. 线性整数算术证书 | `LinearArith { hyp_weights }` | 小核内纯 `BigInt` 仿射正规化：将非算术原子子项视为不透明符号变量，核验给定权重（不等式要求权重 $\ge 0$）线性组合精确抵消为目标等式或非负常数，零外部求解器信任 |
| 7. 列表结构归纳 | `ListInduct { var, elem_ty, base, head_var, tail_var, ih_name, step }` | 基例核验 `P([])`；步例引入新鲜 `h: T, t: List<T>` 与归纳假设 `ih: P(t)` 核验 `P(cons(h, t))` |
| 8. 有限 Map 结构归纳 | `MapInduct { var, key_ty, val_ty, base, rest_var, key_var, val_var, fresh_name, ih_name, step }` | 基例核验 `P(Map{})`；步例引入新鲜 `rest: Map<K, V>, k: K, v: V`、唯一键前提 `fresh: map_contains(rest, k) == false` 与归纳假设 `ih: P(rest)` 核验 `P(map_set(rest, k, v))` |

**规范有限 `Map` 的三条通用代数归约（M1–M3）**：由于 `BTreeMap` 按升序而非插入序保存键，`StepReduce` 在有限 `Map` 上提供三条与具体业务完全无关、在有限映射模型下严格成立的通用代数规则：

- **M1（新键求和可加性）**：当上下文 $\Gamma$ 中已有 `map_contains(rest, k) == false` 时，`list_sum(map_values(map_set(rest, k, v))) == v + list_sum(map_values(rest))`（由整数加法交换结合律保证）；
- **M2（`map_values` 插入分配律）**：`map_map_values(map_set(rest, k, v), f, env) == map_set(map_map_values(rest, f, env), k, f(env, k, v))`；
- **M3（`map_values` 键集不变性）**：`map_contains(map_map_values(m, f, env), q) == map_contains(m, q)`。

### 3.4 `.vpf` 证明脚本语法与 `settle_model::conservation` 证明链

`.vpf` 文件由 `vouch-proof` 解析为 `vouch_kernel::ProofModule`（同时支持 `vouch-kernel` 的 JSON 序列化形式），示例如下：

```text
proof_module settlement_conservation for settle_model {
    lemma map_sum_linearity(m: Map<u64, Int>, txs: List<Transfer>):
        list_sum(map_values(map_map_values(m, settle_model$delta, [txs])))
        == list_sum(map_values(m))
           + list_sum(map_values(map_map_values(m, settle_model$in_sum, [txs])))
           - list_sum(map_values(map_map_values(m, settle_model$out_sum, [txs])))
    by {
        map_induct m {
            base => { reduce; lia; }
            step (rest, k, v, fresh, ih) => {
                rewrite M2;
                rewrite M1 using fresh;
                rewrite ih;
                lia;
            }
        }
    }

    lemma map_kronecker_sum(m: Map<u64, Int>, target: u64, amt: Int):
        map_contains(m, target) == true
        ==> list_sum(map_values(map_map_values(m, indicator_fn, [target, amt]))) == amt
    by {
        map_induct m { ... }
    }

    theorem conservation for settle_model::conservation (before: Ledger, txs: List<Transfer>):
        match settle_model(before, txs) {
            Commit(after) => after.values().sum() == before.values().sum(),
            Reject => true,
        }
    by {
        unfold settle_model(before, txs);
        match_split fold_until(txs, (), ...) {
            Return(r) => {
                // 由 fold_until 步例不变量引理得 r == Reject
                use_lemma fold_until_only_rejects(before, txs);
                reduce;
            }
            Continue(_) => {
                // 由同一引理得 all_accounts_present(before, txs) == true
                case_split nonnegative(after) {
                    true => {
                        use_lemma map_sum_linearity(before, txs);
                        use_lemma txs_in_equals_out(before, txs);
                        lia;
                    }
                    false => { reduce; }
                }
            }
        }
    }
}
```

**关键特性**：`map_sum_linearity`、`map_kronecker_sum`、`fold_until_only_rejects` 与 `txs_in_equals_out` **全部是 `.vpf` 内的普通引理**，由 `vouch-kernel` 逐条检查其 `ListInduct`/`MapInduct`/`CaseSplit`/`LinearArith` 证明；小核内不写死任何清结算专用公理。

---

## 4. 实施顺序与交付单元

`S1.2` 与 `K1.1` 文件归属正交，可拆成两波并行 workers 实施：

| 单元 | 依赖 | 主要工作 | 完成标志 |
| --- | --- | --- | --- |
| `S1.2a` · 反例缩减与语料库 | S1.1 | 在 `vouch-explore` 新增 `shrink.rs` 与 `.vcases.json` 语料库读写；支持 `vouch falsify` 与 `vouch check --corpus` | 大反例稳定缩减到更小反例，输出诚实最小性标签并可从语料库重放命中 |
| `S1.2b` · `vouch-smt` 与契约级 `diff` | S1.1 | 新建 `crates/vouch-smt`（纯 Rust CDCL + 行为表编码 + SMT-LIB2 导出/外调）；升级 `vouch probe --solve-cross-laws` 与 `vouch diff --semantic --contracts` | 无 `z3`/`cvc5` 环境下精确判定 `GlobalInfeasible` / `GlobalAmbiguous` / `BoundedGlobalUnique` 与 `RefinementInDomain` / `IncompatibleChange` |
| `K1.1a` · 证明内核（`vcl-k1-v1`） | K1.0 | 在 `vouch-kernel` 新增 `ListCons`、`VclProp`、`ProofStep`（8 条规则）、`LinearArith` 校验器、`check_proof` 与 `UniversalCertificate`（`.vcert`） | 纯 Rust 单元测试验证正例通过、缺基例/缺 `fresh`/错系数/循环引理均被拒绝 |
| `K1.1b` · `vouch-proof` 与三条全称 `.vpf` | `K1.1a` | 新建 `crates/vouch-proof` 解析 `.vpf` 并绑定 `LoweredEnv`；编写 `abs_nonneg.vpf`、`sum_concat.vpf` 与 `examples/settlement/proofs/conservation.vpf` | 三份 `.vpf` 全部由 `vouch-kernel` 独立核验签发 `UniversalProved` `.vcert` |
| `A1.2` · CLI 集成与 `T18`–`T25` 验收 | 全部前置 | 接入 `vouch falsify`、`vouch prove`、`vouch audit --no-cache`、`probe --solve-cross-laws`、`diff --contracts`；编写 `T18`–`T25` 回归套件并更新文档 | 全工作区零警告、第 6 节 `T18`–`T25` 逐项通过、干净检出离线可复现 |

---

## 5. CLI 命令与退出码约定

### 5.1 新增与升级命令

```sh
# 反例搜索、有序缩减与语料落盘
vouch falsify <files...> --target <fn> [--input <dom>] [--domain <toml>] [--decisions <path>] [--corpus <out.vcases.json>] [--max-shrink-steps <N>]

# 跨输入有限行为表求解（默认内置纯 Rust CDCL；可选 smtlib 导出或外调）
vouch probe <files...> --target <contract> --domain <toml> --solve-cross-laws [--solver cdcl|smtlib] [--solver-cmd <bin>] [--emit-smt2 <path>]

# 契约级语义对比与精化判定
vouch diff --semantic --contracts <old.vch> <new.vch> --target <contract> [--new-target <contract>] [--shared <file>] [--input <dom>] [--output <dom>] [--domain <toml>]

# 全称证明核验与 .vcert 证书签发
vouch prove <files...> --proof <file.vpf> [--cert-out <file.vcert>]

# 无缓存全量重验（重新降级 .vch、重查 .vpf，并校验已有 .vcert 摘要绑定）
vouch audit --no-cache --proof <file.vpf> [--cert <file.vcert>] <files...>
```

### 5.2 退出码一致性

继续严守 `0 / 1 / 2 / 3 / 4` 五档退出码契约：

- `0`：`prove` / `audit --no-cache` 核验通过、`probe --solve-cross-laws` 得 `BoundedGlobalUnique`、`diff --contracts` 得 `EquivalentInDomain`、`falsify` 在显式范围内未发现反例；
- `1`：`falsify` 找到并缩减出具体反例、`probe --solve-cross-laws` 得 `GlobalInfeasible` 或 `GlobalAmbiguous`、`diff --contracts` 得 `RefinementInDomain` 或 `IncompatibleChange`；
- `2`：`.vpf` 语法/绑定错误、`vouch-kernel::check_proof` 拒绝无效证明步或循环引理、CLI/类型/准入错误；
- `3`：SAT/SMT 冲突预算耗尽、`NoGlobalSolutionInDomain`（截断输出域）、`ShrinkBudgetExhausted` 或外部 `--solver-cmd` 缺失/超时；
- `4`：`audit --no-cache --cert` 检测到 `.vcert` 目标摘要/环境摘要/VCL 版本与重算结果不匹配，或双算分歧。

---

## 6. `S1.2 + K1.1` 合并前验收矩阵（`T18`–`T25`）

| ID | 回归或变异 | 通过标准 |
| --- | --- | --- |
| `T18` | 反例缩减与语料库（`vouch falsify`） | 在含无关账户、大金额与冗余前缀交易的反例上，`falsify` 稳定缩减至更小反例，保持 `requires` 与同一失败条件，报告 `original_input` / `shrunk_input` / `shrink_steps` / `shrink_order` / `minimality`；写入 `.vcases.json` 后 `check --corpus` 首个用例即复现（退出码 `1`） |
| `T19` | 内置 CDCL 有限行为表求解 | 离线零外部二进制下：① 局部有解但三点循环跨输入矛盾（`f(0) < f(1) < f(2) < f(0)`）在穷尽输出域上判定 `GlobalInfeasible`（退出码 `1`）；② 欠约束跨输入规约判定 `GlobalAmbiguous` 并给出两张合规行为表及分歧点（退出码 `1`）；③ 跨输入约束钉死唯一解时判定 `BoundedGlobalUnique`（退出码 `0`），对域外调用诚实披露 `partially_grounded_laws` |
| `T20` | SMT-LIB2 导出与求解预算 | `--emit-smt2` 产出语法规整的 `.smt2` 文本；极小冲突预算触发 `BudgetExhausted`（退出码 `3`），不误判 `UNSAT` 或通过 |
| `T21` | 契约级语义 `diff` 与精化检查 | `abs/loose.vch` vs `abs/strict.vch` 报 `RefinementInDomain` 并展示被排除见证 `(x=-1, y=0)`；`settle@v1` vs `settle@v2` 报 `IncompatibleChange`；加强前置条件 `requires x > 0` 相对 `x >= 0` 报 `precondition_strengthened` 与 `IncompatibleChange` |
| `T22` | K1.1 轻量全称证明（`abs_ok` + `spec sum`） | `abs_nonneg.vpf`（`DefUnfold` + `CaseSplit` + `LinearArith`）与 `sum_concat.vpf`（`ListInduct` + `LinearArith`）均通过 `vouch prove` 签发 `UniversalProved` `.vcert`（退出码 `0`） |
| `T23` | K1.1 里程碑定理：`settle_model::conservation` | `examples/settlement/proofs/conservation.vpf` 仅用通用规则（`DefUnfold` / `MatchSplit` / `CaseSplit` / `ListInduct` / `MapInduct` / `Rewrite` / `LinearArith`）无特设公理证明 `settle_model` 全称总额守恒，`vouch prove` 签发 `UniversalProved` `.vcert`（退出码 `0`） |
| `T24` | 破坏性证明负例与证书防伪 | ① 删掉 `ListInduct`/`MapInduct` 基例；② 省去 `MapInduct` 唯一键前提 `fresh`；③ 改错 `LinearArith` 权重；④ 循环引用引理——全部被 `vouch-kernel` 精确拒绝（退出码 `2`）；⑤ 改动 `settle_model` 后复用旧 `.vcert` 经 `audit --no-cache --cert` 拦截（退出码 `4`） |
| `T25` | 无缓存重验与端到端确定性 | `vouch audit --no-cache --proof ... --cert ...` 从源码与 `.vpf` 重验通过（退出码 `0`）；重复运行 `falsify`、`probe --solve-cross-laws`、`prove` 在文本与 JSON 模式下输出字节级一致 |
