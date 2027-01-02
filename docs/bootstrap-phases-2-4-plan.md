# Vouch 自举后续阶段落地计划 · Phase 2 – Phase 4

> 本文档是 [Vouch 自举 Roadmap](bootstrap-roadmap.md) 的工程级细化实施计划，给出 **Phase 2（语言增量与工程化）**、**Phase 3（内核瘦身、证明自动化与 `vcl-core` 自举）** 与 **Phase 4（翻译验证闭环与嵌入式全能力）** 的里程碑拆解、涉及文件、核心约束、版本升级节奏与验收矩阵。
>
> 关联基线：[自举 Roadmap](bootstrap-roadmap.md) · [MVP 架构设计 v5](mvp-architecture.md) · [Route B v0 / v1 C11 工程设计](route-b-c11-codegen-design.md) · [S2.3/K2.2 计划](s2-k2-part3-implementation-plan.md)

---

## 1. 总览、基线校准与依赖拓扑

### 1.1 基线校准

1. **C11 后端基线更新（`2164bd0`）**：Route B v1 已合入 `main`（见 [route-b-c11-codegen-design.md](route-b-c11-codegen-design.md) §7），在零堆 ISO C11 中已支持 Checked `Int`/`i64`（防溢出/除零/`INT64_MIN` 陷阱）、只读 `List<T>` 切片视图、有界 `ForList`/`Break`/`Continue`（含 `forall`/`exists` 量词降级）以及固定值 `InOutMut` 传参。因此，后续 C11 演进的剩余工作聚焦于 **v2（固定容量有界容器与零堆 `@verify` 运行期隔离壳）** 及配合 Phase 2 语言增量的 `u32`/`u8`/`Bytes` 对齐。
2. **入口前置条件（Phase 1 完成态）**：Phase 2 启动前要求 Phase 1（[bootstrap-roadmap.md](bootstrap-roadmap.md) §5 AC-1 至 AC-6）全部验收通过，即工作区已具备 `--rust-mode module`、`self-verify/` 门禁与证书锁、`crates/vouch-self-core` 4 个自举微核及 `vouch export-rust` 定点闭环。

### 1.2 里程碑依赖拓扑

```mermaid
flowchart TD
    P1["Phase 1 完成态 (vouch-self-core + self-verify gate)"] --> M21["M2.1 模块化 (mod/use) 与 Result/?"]
    P1 --> M22["M2.2 定宽数值 (i64/u32/u8) 与 Bytes"]
    M21 --> M23["M2.3 编译期单态化泛型"]
    M22 --> M23
    M21 --> M24["M2.4 显式 decreases 良基递归与 Arena/归纳 ADT"]
    M23 --> M24
    M23 --> M25["M2.5 强化 Checked 精化与 Rust 库模式打磨"]
    M24 --> M25

    M24 --> M31["M3.1 内核两层拆解 (vouch-vcl-core <= 3k LOC)"]
    M24 --> M32["M3.2 不受信层自动化 (Alethe 扩展 + Proof Tactics)"]
    M31 --> M33["M3.3 用 .vch 自举 vcl-core 与 Rust/C11 双后端互验"]
    M32 --> M33
    M33 --> M34["M3.4 反假不动点变异门禁"]

    M33 --> M41["M4.1 SIR <-> VCL 独立自举 Translation Validator"]
    M25 --> M42["M4.2 SIR <-> VIR Validator 与前端 Strict Core 三道防线"]
    M33 --> M42
    M22 --> M43["M4.3 Route B-C11 v2 (有界容器 + 零堆 @verify)"]
    M25 --> M44["M4.4 VIR 借用/就地复用与已证范围检查消除"]
    M41 --> M44
```

### 1.3 版本升级与证书失效红线

沿用 S2/K2 冻结的“旧证书永不静默升级”原则，语义变更分三步切换协议版本号（不同版本证书在 `audit --no-cache` 与 `vouch gate` 中显式拒绝并要求重签）：

| 阶段 | `SIR` 版本 | `VCL` 内核版本 | `VIR` 版本 | 语义变化触发点 |
| --- | --- | --- | --- | --- |
| **Phase 1（当前）** | `sir-s2-v1` | `vcl-k2-v2` | `vir-s2-v1` | 零语言改动 |
| **Phase 2** | `sir-s3-v0` | `vcl-k3-v0` | `vir-s3-v0` | 定宽类型、`Bytes`、单态化、`decreases` 终止义务、Struct `invariant` |
| **Phase 3** | `sir-s3-v0` | `vcl-k3-v1` | `vir-s3-v0` | 拆核为 `vouch-vcl-core`（Arena 编码 + `WellFoundedInduct` + 精简规则集） |
| **Phase 4** | `sir-s4-v0` | `vcl-k4-v0` | `vir-s4-v0` | 挂接 `LoweringTrace` / `VirTrace` 与范围消除证明依赖绑定 |

---

## 2. Phase 2 实施计划：最小高杠杆语言增量与工程化（M2.1 – M2.5）

> **核心设计红线**：不引入 Lean 式全依赖类型（Calculus of Inductive Constructions）。全依赖类型会将值归约混入类型检查（Universe hierarchy、definitional vs propositional equality、transport 负担），急剧膨胀 TCB 并削弱 `Spec Explorer` 与一阶 SMT 自动证明。Vouch 坚持 **单态化参数多态 + 扁平 Arena / 严格正性归纳枚举 + 显式 `decreases` + 强化 `Checked<T, P>`** 路线。

### M2.1 模块化（`mod` / `use`）与错误传播（`Result<T, E>` + `?`）

- **目标**：打破当前多 `.vch` 文件扁平合并的命名冲突上限，让 `vouch.toml` `[layout]` 单向依赖落入语言语法与静态检查，同时消除编译器微核中深层嵌套的错误匹配样板代码。
- **涉及文件**：
  - `crates/vouch-front/src/{lexer.rs, ast.rs, parser.rs, sema.rs, span.rs}`
  - `crates/vouch-cli/src/gate.rs`
- **关键设计**：
  1. **静态模块树（`mod` / `use`）**：
     - 显式声明模块命名空间与 `pub` 导出可见性；禁止模块导入环（`sema` 拓扑排序检查，fail-closed 报错带 `Span`）；
     - 将 `vouch-cli/src/gate.rs` 中 `[layout]` 的单向层级规则（`specs` 不可导入 `src`/`witnesses`，`witnesses` 不可导入 `src`）与 `use` 路径解析对齐，在前端即可早期拦截跨层反向引用。
  2. **`Result<T, E>` 与 `?` 纯前端脱糖**：
     - 在 `sema` 阶段把 `expr?`（要求外层函数返回兼容 `Result<_, E>`）精确脱糖为：
       ```rust
       match expr {
           Result::Ok(__vouch_ok) => __vouch_ok,
           Result::Err(__vouch_err) => return Result::Err(__vouch_err),
       }
       ```
     - **安全边界（fail-closed）**：延续 K1.2.2 守卫/闭包早返回禁令，严禁在 `match` 守卫、闭包体与量词体内部使用 `?`，避免控制流越界导致 `SIR`/`VCL` 语义分叉；`SIR`/`VCL` 无需任何新 AST 节点。

### M2.2 完整定宽数值（`i64` / `u32` / `u8`）与只读字节切片（`Bytes`）

- **目标**：打通词法分析器、字节流编码器、标识符消毒器以及嵌入式寄存器/网络协议报文解析微核所需的基础数据表达。
- **涉及文件**：
  - `crates/vouch-front/src/{lexer.rs, ast.rs, sema.rs}`
  - `crates/vouch-sir/src/lib.rs`、`crates/vouch-lower/src/lib.rs`、`crates/vouch-explore/src/lib.rs`
  - `crates/vouch-kernel/src/{types.rs, admit.rs, eval.rs, proof.rs}`
  - `crates/vouch-vir/src/{ir.rs, lower.rs}`、`crates/vouch-rt/src/lib.rs`
  - `crates/vouch-codegen-rust/src/lib.rs`、`crates/vouch-codegen-c/src/{layout.rs, codegen.rs, oracle.rs, vectors.rs}`
- **关键设计**：
  1. **显式类型与字面量后缀**：开放 `i64`、`u32`、`u8`（字面量支持 `1i64`、`1u32`、`1u8`）与只读 `Bytes`（含只读字节切片操作 `len`、`get(idx) -> Option<u8>`、`slice(start, end) -> Option<Bytes>`、`eq`、`to_list`）。
  2. **禁止隐式整数提升/截断**：跨宽度转换必须显式调用 `u8::to_u32`、`u32::to_u64`、`u64::to_int`（全函数无损）或 `int::try_to_i64`、`u64::try_to_u32`、`u32::try_to_u8`（返回 `Option` 的显式窄化），绝不静默截断。
  3. **小核与多后端一致性**：
     - `VCL` 中将定宽整数作为带精确范围约束的有序域，所有算术运算符与窄化操作保留显式 `DomainCheck` 义务（未证溢出风险时不得无条件准入为全函数）；
     - Rust 后端走 `vouch_rt` 检查算术（`i64_checked_*` 已在 `vouch-rt/src/lib.rs` 就位，补齐 `u32`/`u8` 检查辅助与 `&[u8]`/`Vec<u8>` 映射）；
     - C11 后端直接复用 `2164bd0` 已落地的 `<p>_i64_checked_*`，按相同零 UB 模式补齐 `u32`/`u8` 检查算术与 `{ const uint8_t *data; size_t len; }` 字节切片。

### M2.3 编译期单态化参数多态泛型（Monomorphized Generics）

- **目标**：支持通用容器封装（如 `DeltaMap` 模型、通用 Arena 包装、通用 `Result<T, E>` 与排序/查找），同时保证后端、SMT 编码与 `VCL` 核零类型系统复杂度膨胀。
- **涉及文件**：
  - 新增 `crates/vouch-front/src/mono.rs`
  - 修改 `crates/vouch-front/src/{ast.rs, parser.rs, sema.rs, verify.rs}`
- **关键设计**：
  1. **支持范围**：一阶参数多态 `struct Name<T, ...>`、`enum Name<T, ...>`、`fn foo<T, ...>` 与 `contract bar<T, ...>`；**明确不做**高阶类型（HKT）或动态 Trait 派发。
  2. **前端单态化管线**：在 `sema` 类型推导/检查通过之后、`SIR` 降级之前执行全程序单态化展开：
     - 从所有非泛型入口（`pub fn`、`contract`、`law`、`decision`）出发收集可达泛型实例；
     - 生成带确定性哈希/类型名缀的规范特化符号（如 `BoxedPair__u64__Bool`）；
     - 设定严格递归实例化深度上限（防止多态递归无限膨胀，超限 fail-closed 报错）。
  3. **零内核渗透**：`SIR`、`VCL`、`VIR` 与各代码生成后端接收到的仍是完全单态化的具体声明，不改变一阶多类逻辑内核基础。

### M2.4 显式 `decreases` 良基递归与数据结构双轨（Arena + 严格正性归纳枚举）

- **目标**：解除当前 `admit.rs` 对一切调用环的禁令，使树遍历、项替换、求值、合一与核心类型检查能够用 `.vch` 自然编写并被小核准入。
- **涉及文件**：
  - `crates/vouch-front/src/{lexer.rs, ast.rs, parser.rs, sema.rs}`
  - `crates/vouch-sir/src/lib.rs`、`crates/vouch-lower/src/lib.rs`
  - `crates/vouch-kernel/src/{admit.rs, proof.rs}`
  - `crates/vouch-vir/src/{ir.rs, lower.rs}`、`crates/vouch-codegen-rust/src/lib.rs`
- **关键设计**：
  1. **显式 `decreases` 终止证明义务**：
     - `total fn` 允许声明 `decreases <expr>`（支持非负 `Int`、`u64`、以及有限长度词典序元组 `decreases (m1, m2)`）；
     - 对自递归或互递归强连通分量（SCC）中的每一条递归调用边，前端与 `SIR → VCL` 在当前路径前提 `Γ` 下自动生成 `TerminationMeasure` 证明义务：`(0 <= callee_m) ∧ (callee_m < caller_m)`（或词典序严格下降）；
     - `admit.rs` 仅在 SCC 内所有递归边均存在已证 `TerminationMeasure`（无条件成立或已由 `.vpf`/Alethe 证书消解）时准入递归方程定义；否则拒绝展开（保留 `CyclicDefinitionWithoutMeasure`）。
  2. **数据结构双轨策略**：
     - **轨道一（首选 · 零堆 & C11 兼容）：扁平 Arena 索引惯用法**。以 `List<TermNode>` + `u64` 节点下标表达 AST / Term / ProofStep；按“子节点索引严格小于父节点索引”的拓扑不变式做 `decreases idx`，天然兼容 C11/WASM 且零堆指针；
     - **轨道二（Rust/WASM 高层表达）：严格正性归纳 `enum`**。允许直接（或经由单态化 ADT）声明严格正性递归 `enum`（禁止负出现如函数参数中出现 `Self`）；`vouch-codegen-rust` 对形成类型引用环的构造子字段自动包裹 `alloc::boxed::Box<T>`；`vouch-codegen-c` 与 `vouch-c11-abi-v1` 的零堆边界维持 fail-closed，继续拒绝无界按值递归。

### M2.5 强化 `Checked<T, P>` 精化与 Rust 库模式打磨

- **涉及文件**：`crates/vouch-front/src/{ast.rs, sema.rs}`、`crates/vouch-vir/src/ir.rs`、`crates/vouch-codegen-rust/src/lib.rs`、`crates/vouch-cli/src/lib.rs`
- **关键设计**：
  1. **结构体级 `invariant`**：支持 `struct Foo { ... } invariant |self| <pred>`，编译期自动展开为受 `Checked<FooRaw, Foo$invariant>` 保护的构造函数与私有字段封装，省去手工写独立谓词与别名类型的样板代码。
  2. **带参精化谓词**：允许 `Checked` 引用带静态配置常参的纯谓词，覆盖“索引小于固定表长”“对齐边界”等高频系统不变式。
  3. **Rust 后端库集成选项**：在 `--rust-mode module` 基础上补齐 `--rust-derive <Debug,Clone,PartialEq,Eq,...>` 与只读容器 `&[T]` 借用入口选项，方便自举模块直接嵌入 `vouch-kernel`/`vouch-cli` 热路径。

### Phase 2 验收矩阵（P2-01 至 P2-08）

| 编号 | 验收场景 | 必过断言 |
| --- | --- | --- |
| **P2-01** | `mod`/`use` 单向依赖与环检测 | 跨层反向 `use` 与循环模块导入在 `sema` 阶段带 `Span` fail-closed 拒绝；通过校验后与 `vouch gate` `[layout]` 一致。 |
| **P2-02** | `?` 在受控与禁止上下文中的脱糖 | 函数体正常路径 `?` 等价于 `match` + 早 `return`；`match` 守卫、闭包与量词内的 `?` 100% 在降级前拒绝。 |
| **P2-03** | 定宽算术与 `Bytes` 双后端对拍 | `i64`/`u32`/`u8` 溢出与 `Bytes` 越界在 `admit`/VIR/Rust/C11 行为一致；禁止隐式转换。 |
| **P2-04** | 单态化泛型递归深度保护 | 合法泛型容器/函数正确单态化生成并可证；故意构造多态无限递归触发深度上限 fail-closed 拒绝。 |
| **P2-05** | `decreases` 良基递归（正反例） | 正确递归（列表/Arena 索引/词典序）在提供 `.vpf`/Alethe 度量证明后准入；伪造不下降或负度量被 `admit` 拒绝。 |
| **P2-06** | 严格正性归纳 `enum` 边界 | Rust/WASM 正确生成 `Box<T>` 归纳结构并通过测试；C11 后端对递归 `enum` fail-closed 拒绝；负出现递归在前端拒绝。 |
| **P2-07** | 结构体 `invariant` 封装 | 含 `invariant` 的结构体无法绕过 `check`/`from_proved` 构造；未证 `from_proved` 阻断 `codegen`。 |
| **P2-08** | 真实自举前哨：用 `.vch` 写一个小型单态 Arena 项求值器 | 使用 `mod`/`Result/?`/Arena/`decreases` 编写并证明“求值保持类型”，Rust/C11 双后端跑通全部测试向量。 |

---

## 3. Phase 3 实施计划：内核瘦身、证明自动化与 `vcl-core` 自举（M3.1 – M3.4）

> **核心策略**：**内核做减法，自动化在不受信层做加法**。当前 `vouch-kernel` 生产代码达 ~19,926 行（`proof.rs` 9.3k + `admit.rs` 6.7k），不能也不应该把 2 万行直接翻译成 `.vch`；必须先拆出极简 TCB，再以 `.vch` 自举并双后端互验。

### M3.1 内核两层拆解——提炼极简 `crates/vouch-vcl-core`（≤ 3,000 行 prod）

- **现状痛点**：[proof.rs](file:///Users/han/projects/vouch/crates/vouch-kernel/src/proof.rs) 中直接内置了近 30 条高层组合子归约规则（如 `ListMapCons`、`ListFilterCons`、`MapSumInsertFresh`、`MapMapValuesInsert`、`MapContainsMapValues` 等）及复杂 `PathFacts` 推导，使 TCB 体量远超必要边界。
- **涉及文件**：
  - 新建工作区成员 `crates/vouch-vcl-core`（仅依赖核心整数/哈希序列化，严格限制生产代码 ≤ 3,000 行）
  - 重构 `crates/vouch-kernel`（保留对外兼容封装或作为调度层）与 `crates/vouch-proof`
- **极简 `vouch-vcl-core` 边界冻结**：
  1. **数据表示（扁平 Arena 优先）**：`TermPool`、`PropPool`、`StepPool` 采用 `Vec<Node>` + `u32`/`u64` 索引，支持内容寻址（hash-consing）或显式位置遍历，方便 Phase 3 用 `.vch` 一一对应替换。
  2. **最小可信核规则集**（目标 ≤ 12 条正交核心规则）：
     - 多类类型检查与作用域检查；
     - 无环与 `decreases` 度量准入检查；
     - 等式自反/对称/传递/Congruence（`Refl`/`Sym`/`Trans`/`Cong`）；
     - 最小原始计算展开（`DefUnfold`、`LetBeta`、`IfBranch`、`TupleFieldProj`、`MatchCtor`）；
     - 命题逻辑与一阶量词（`Assume`/`ImplIntro`/`ModusPonens`/`And`/`Not`/`ByContradiction`/`ForallIntro`/`ForallElim`/`CaseSplit`）；
     - 代数极简核：**`LinearArith`（Farkas 校验核，直接复用 Phase 1 成果）**；
     - 通用归纳规则：**`WellFoundedInduct`**（取代特化的 `ListInduct`/`MapInduct`，统一支撑列表、有限 Map、Arena 索引强归纳与 `decreases` 递归推理）。
  3. **下沉外迁**：原 `vouch-kernel` 中所有高层 `List`/`Map` 组合子特化归约与 `PathFacts` 传播，全部下沉为不受信 `vouch-proof` 维护的**标准库引理包**（经 `vcl-core` 一次性检查证明后缓存引理结论）及自动展开器。

### M3.2 不受信层证明自动化加强（`vouch-alethe` + `vouch-proof` Tactics）

- **目标**：避免自举 `vcl-core` 与后续系统微核陷入“500 行代码配 3,000 行手写 `.vpf` 汇编”的维护泥潭。
- **涉及文件**：
  - `crates/vouch-alethe/src/{parser.rs, terms.rs, reconstruct.rs, smt_driver.rs}`
  - `crates/vouch-proof/src/{ast.rs, parser.rs, compiler.rs, lia.rs}`
- **关键增量**：
  1. **`vouch-alethe` 扩展**（继续保持完全不受信，任何错误必被 `vcl-core` 拒收）：
     - **ADT 理论重建**：构造子单射、互斥与字段投影消除，消除结构体/枚举模式匹配的大量人工引理；
     - **定宽整数有界 LIA 编码**：将 `u8`/`u32`/`u64`/`i64` 算术及不溢出前提映射为带上下界的 QF_LIA 证明步骤；
     - **有限量化实例化**：支持对单点/全称引理展开步（Skolemization / `forall_inst`）的 Alethe 重建。
  2. **`vouch-proof` 声明式 Tactic 层**：
     - 在 `.vpf` 中新增不受信战术块（`by auto_simp`、`by auto_cases`、`by auto_lia`、`by smt_discharge`）；
     - 战术编译器在编译阶段把战术展开为纯正的 `vcl-core` 原始证明步（并调用 `lia.rs` 或 `cvc5` + `vouch-alethe`），`vcl-core` 对战术概念完全无感知。

### M3.3 用 `.vch` 自举 `vcl-core` 与双后端互验（Diverse Double-Check）

- **涉及文件**：
  - `self-verify/vcl_core/`（`.vch` 源码、`.vpf` 证明、独立 `vouch.toml`）
  - `crates/vouch-vcl-core/src/generated_core.rs`（提交受控的 Rust 生成产物）
  - `crates/vouch-cli/tests/self_bootstrap_phase3.rs`
- **实施步骤**：
  1. 用 `.vch`（基于 M2.2/M2.4 提供的定宽类型、Arena 与 `decreases`）编写 `vcl-core` 的完整检查器：`check_term`、`check_admit`、`check_proof_step`、`verify_certificate`。
  2. **分批证明核心元性质**（全部经旧 Rust 版 `vouch-vcl-core` 签发 `.vcert`）：
     - 类型保持：`check_proof_step` 返回 `Ok(prop)` 必满足 `well_typed(prop)`；
     - 准入健全性：缺失下降度量证明的递归定义必返回 `Err(CyclicWithoutMeasure)`；
     - Fail-closed 完备性：任意一步前提缺失、环境摘要不匹配或目标不符均返回 `Err`，绝不签发证书。
  3. **双后端编译与交叉互验（Diverse Double-Check）**：
     - 同一份 `self-verify/vcl_core/*.vch` 同时通过 `vouch codegen --target rust --rust-mode module` 与 `vouch codegen --target c` 编译出 **Rust 版 `vcl-core`** 与 **C11/WASM 版独立 `vcl-core`**；
     - 用编出的 Rust 版 `vcl-core` 与 C11 版 `vcl-core` 重验仓库全部 `.vcert`（包括自举 `vcl-core` 自身元性质的 `.vcert`），并做 Stage1 == Stage2 定点逐字节比对。

### M3.4 反假不动点变异门禁（Anti-False-Fixed-Point Mutation Gate）

- **核心风险**：如果某个中间编译器误把自举版 `vcl-core` 的校验分支编译成恒真，它也会自洽地放行自己的证书（假不动点）。
- **门禁建设**：在 `crates/vouch-cli/tests/self_bootstrap_phase3.rs` 中建立不少于 15 类强制反例变异矩阵，投喂给**自举编译产生的 `vcl-core` 二进制（Rust 与 C11 双份）**，断言 100% 拒绝：
  - 篡改证明结论 / 交换等式左右项符号类型；
  - 删除 `Assume` 作用域绑定的前提或逃逸作用域引用假设；
  - 负权重用于不等式 `LinearArith` 推导；
  - `WellFoundedInduct` 诱导步骤未证明度量严格下降或非负；
  - 伪造 `env_digest` / `obligation_digest` / 引入未声明 `Axiom`。

### Phase 3 验收矩阵（P3-01 至 P3-06）

| 编号 | 验收场景 | 必过断言 |
| --- | --- | --- |
| **P3-01** | TCB 体量硬指标 | `crates/vouch-vcl-core` 生产代码行数 **≤ 3,000 行**；所有高层组合子引理迁出至 `vouch-proof` 且全仓库既有 `.vpf`/Alethe 证明保持通过。 |
| **P3-02** | `vouch-alethe` 与 Tactic 覆盖率 | 原须手写 50+ 步的典型结构体/定宽算术/归纳引理可通过 `auto_*` / `cvc5` 自动消解并由 `vcl-core` 无缓存复核。 |
| **P3-03** | `vcl-core` 自举定点（Stage1 == Stage2） | `.vch` 版 `vcl-core` 经自身重生成后与仓库提交产物逐字节一致。 |
| **P3-04** | Rust / C11 双后端互验 | 两份独立后端编译出的 `vcl-core` 对仓库全部合法 `.vcert` 一致返回 Pass，对自身元性质证书相互交叉重验通过。 |
| **P3-05** | 反假不动点变异测试 | 15+ 项恶意证书/模块变异在自举 Rust 与 C11 `vcl-core` 上 100% fail-closed 拒绝（零误放行）。 |
| **P3-06** | 全工作区性能基线 | 拆核 + 自举替换后 `cargo test --locked --workspace` 与 `vouch gate --no-cache` 全绿，单证校验耗时不高于基线的 2x。 |

---

## 4. Phase 4 实施计划：翻译验证闭环、Route B v2 与 VIR 性能演进（M4.1 – M4.4）

### M4.1 独立、自举的 `SIR ↔ VCL` Translation Validator（闭合 `vouch-lower` 断层）

- **目标**：消除“上方证明链 `SIR → VCL` 与源码意图失真”这一历史上最易出漏洞的环节（如 K1.2.1/K1.2.2 发现的守卫副作用、早返回传播与回调前提问题）。`vouch-lower` 仅 ~1,385 行生产代码，最适合率先实现翻译校验闭环。
- **涉及文件**：
  - `crates/vouch-lower/src/lib.rs`（仅增加轻量 `LoweringTrace` 映射表发射，不引入校验逻辑）
  - `self-verify/validators/sir_vcl_validator.vch`（用 `.vch` 编写完全独立的检验器）
  - `crates/vouch-self-core`、`crates/vouch-cli/src/gate.rs`、`crates/vouch-cli/src/lib.rs`
- **关键约束（绝不共享代码，构成真自举不动点）**：
  1. **严格算法隔离**：`sir_vcl_validator.vch` **严禁**重跑 `vouch-lower` 的 SSA/闭包提升/循环改写函数；它以 `(SirArena, VclArena, LoweringTrace)` 为输入，按完全独立的逆向结构规则逐节点检查：
     - `fold_until` 状态枚举 `Step<R, S>` 的构造与早返回短路分支对应原 `for` 循环路径；
     - 每个 `&&`/`||` 短路右分支与 `if`/`match` 分支的 `PathFacts` 守卫一一匹配；
     - `match` 守卫中绝无外层变量写操作或跨边界提前 `return`；
     - 所有源码义务（`ContractLaw`/`ContractEnsures`/`AdapterOk`/`CheckerSoundness`/`CheckedConstruct`）100% 映射为 `VCL` 目标，无静默遗漏。
  2. **自举不动点 + 变异门禁**：
     - 对 `sir_vcl_validator.vch` 自身的核心可靠性性质（“若 `validate_lowering` 返回 `Valid`，则无缺失义务且控制流节点一一对齐”）做 `.vpf` 证明；
     - 编译生成后，用自举出的 Validator 检验编译其自身时的 `SIR → VCL` 降级过程（Fixed Point），并在 CI 注入“丢失早返回”“丢弃守卫检查”“漏发 `AdapterOk` 义务”等变异，确保自举二进制 100% 拦截。

### M4.2 `SIR ↔ VIR` Translation Validator 与前端边界三道防线

- **Part A · `SIR ↔ VIR` Validator（`sir_vir_validator.vch`）**：
  - 与 M4.1 对称，独立复核 `vouch-vir` 降级出的 `VIR`：所有可达分支控制流完整、定宽整数检查陷阱无静默回绕、`@verify` 的 `DeltaMap`/`CowStage` 隔离与 `AdapterOk` 失败回滚分支未被剥离。
- **Part B · 闭合“文本 → `SIR`”边界的三道工程防线**：
  - 后端 Validator 无法独立消除最顶层解析/名称绑定歧义（任何全链路文本校验器本质上都等价于重写第二套前端，而非轻量检验器）。为此部署三道不可绕过的纵深防御：
    1. **无损显式反打印检查**：前端提供 `--emit-canonical-vch` 模式，将解析并绑定作用域后的 `SIR` 以**全括号、显式类型注解、全限定枚举路径**（无任何语法糖）反打印，并校验再次解析后的 `SIR` 语义摘要完全同构（幂等闭环）；
    2. **面向 TCB 的 `Strict Core` 语法子集 Lint**：在 `self-verify/` 强制开启严格语法检查——禁止依赖隐式运算符优先级、禁止局部遮蔽外层绑定或枚举变体名、强制枚举使用 `Enum::Variant` 限定符，彻底压扁词法/作用域歧义面；
    3. **`audit --show` + `probe`/`DEC` 人类语义锚定**：核心模块继续保留 `audit --show` 审查小核实际检验的最终一阶逻辑公式，配合具体 `DEC` 用例锚定业务与规范意图。

### M4.3 Route B-C11 v2（固定容量有界容器与零堆 `@verify` 运行期隔离壳）

- **目标**：接续 `2164bd0` 已落地的 Route B v1，攻克嵌入式零堆生产的最后一公里（如 CartOS `cart_mem` 槽位表与关键路径运行期防御壳）。
- **涉及文件**：`crates/vouch-vir/src/{ir.rs, lower.rs}`、`crates/vouch-codegen-c/src/{layout.rs, codegen.rs}`、`crates/vouch-cli/src/lib.rs`
- **关键设计**：
  1. **静态有界容器原语**：引入 `BoundedList<T, const N: usize>` 与 `BoundedMap<K, V, const N: usize>` 零堆定长栈/静态缓冲区布局（复用 `vouch-c11-abi-v1` 确定性升序映射视图与显式容量溢出陷阱 `VOUCH_C11_TRAP()`），支持受控的 `ListPush`/`MapSet`/`MapRemove`/`ForMap` 与可变 `inout` 容器传递。
  2. **零堆 `@verify(witness = ..., fallback = ...)` 隔离壳**：在 C11 侧使用调用方栈槽或静态/显式传入的 `scratch` 暂存副本执行候选函数，先检验 `AdapterOk` 与 `witness` 再决定原子拷回或丢弃暂存并运行 `fallback`，满足 `-Wframe-larger-than` 栈帧监控与 `clang`/`gcc -Wall -Wextra -Werror -Wshadow -Wconversion -Wpedantic` 零告警。

### M4.4 VIR 借用/就地复用分析与已证范围检查消除

- **涉及文件**：`crates/vouch-vir/src/{ir.rs, lower.rs}`、`crates/vouch-codegen-rust/src/lib.rs`、`crates/vouch-codegen-c/src/codegen.rs`
- **关键设计**：
  1. **静态末次使用与借用分析**：在 `VIR` 层为只读参数及最后一次使用的容器（`List`/`Map`）标注 `Borrow` / `MoveInPlace` 语义（类似 FBIP/Perceus 思路），消除自举 `vcl-core` 热路径上机械 `.clone()` 带来的分配与拷贝开销。
  2. **证明驱动的范围消除（证后降级）**：当小核证书已证明某变量满足严格边界（例如 `0 <= idx < xs.len()` 或不溢出上界），允许 `VIR` 在显式记录证书摘要依赖的前提下生成无冗余检查算术/索引；并在 `vouch audit` 中将该证明证书列为生成代码的强可信依赖（证书失效立即使优化降级失效）。

### Phase 4 验收矩阵（P4-01 至 P4-06）

| 编号 | 验收场景 | 必过断言 |
| --- | --- | --- |
| **P4-01** | `SIR ↔ VCL` Validator 自举不动点 | 自举版 `sir_vcl_validator` 检验编译自身与 `vcl-core` 的全部降级过程 100% 通过；故意破坏 `vouch-lower` 产物的 10+ 类变异全部被拒绝。 |
| **P4-02** | `SIR ↔ VIR` Validator 覆盖 | 对仓库全部 `self-verify/` 与 `examples/` 通过 `SIR ↔ VIR` 验证；注入算术陷阱丢失或剥离 `AdapterOk` 变异 100% 拒绝。 |
| **P4-03** | `Strict Core` Lint 与反打印幂等 | `self-verify/` 下所有代码 100% 通过 `Strict Core` Lint 且规范反打印再解析 `SIR` 摘要零变化。 |
| **P4-04** | Route B-C11 v2 真实场景闭环 | `cart_mem` 等带固定容量槽位表与 `@verify` 回滚保护的模块以 `--target c` 零告警编译并在 C11 下捕获篡改与回滚。 |
| **P4-05** | VIR 借用与范围消除审计闭环 | 开启优化后热点函数堆分配/克隆数显著下降；移除对应 `.vcert` 立即导致 `gate` 或 `codegen` fail-closed 拒绝优化。 |
| **P4-06** | 全仓库自举终态 CI | 每次 CI 均以“Stage1 编译 → `vcl-core` 双后端复核 `.vcert` → Validator 校验 `SIR↔VCL/VIR` → Stage2 逐字节一致”全链通过。 |

---

## 5. 长期反目标（Scope Boundary）

为确保 Vouch 始终保持小巧、高信度、可审计，以下模块在 Phase 1–4 均**明确不纳入 `.vch` 自举重写范围**：
- **命令行与系统胶水**：`vouch-cli` 的 `clap` 参数解析、TOML/JSON 序列化、进程调用（`rustc`/`clang`/`cvc5`）与文件缓存锁管理；
- **启发式探索与证明搜索**：`vouch-explore` 的采样/缩减启发式算法、`vouch-smt` 的 CDCL 冲突学习搜索主循环、`vouch-proof` 的自动 tactic 启发式与 `vouch-alethe` 重建器（它们天生处于 TCB 之外，由已自举的 `smt_verify` / `vcl-core` 校验其结果即可）；
- **完整词法/语法解析器**：`vouch-front` 的词法与带复杂错误恢复的解析器保留在 Rust 中，通过 Strict Core Lint、规范反打印幂等检查及 `audit --show` 守护最高层前端边界。
