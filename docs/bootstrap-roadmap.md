# Vouch 自举与长期演进 Roadmap · Verified-Core Bootstrap

> 本文档定义 **Vouch 自举（Bootstrap）** 的核心定位、现状基线、关键技术 Gap、语言与内核设计选型，以及从 **Phase 1（零语言改动自举 0.5）** 到 **Phase 4（翻译校验闭环）** 的分阶段实施路线与 Phase 1 验收标准。
>
> 关联基线：[MVP 架构设计 v5](mvp-architecture.md) · [Phases 2–4 详细实施计划](bootstrap-phases-2-4-plan.md) · [Route B v0 / v1 C11 工程设计](route-b-c11-codegen-design.md) · [S2.3/K2.2 `Checked<T, P>` 计划](s2-k2-part3-implementation-plan.md)

---

## 1. 定位与自举原则（Verified-Core Bootstrap）

Vouch 是一门面向**高保证核心业务模块与系统微核**的 Contract-first 语言，而非通用系统编程替代品。因此，Vouch 的自举目标**不是**用 `.vch` 重写 `clap` 命令行解析、TOML/JSON 编解码或文件系统调度，而是走类似 CompCert（Coq 证明核 + OCaml 外壳）的 **Verified-Core Bootstrap（验证核自举）** 路线：

1. **优先自举可信计算基（TCB）与安全关键裁决核**：让 Vouch 自己来规约、反例探索、形式化证明并生成自身最关键的判决与校验微核；外围 CLI、文件 I/O、进程拉起与启发式搜索器保留在 Rust 外壳中。
2. **宿主语言匹配与零 `unsafe` 红线**：Vouch 工具链本身是 `#![forbid(unsafe_code)]` 的 Rust 工作区。反哺 Vouch 自身生产代码走 **`vouch codegen --target rust`**（而非经 FFI 链接 `--target c` 生成的 C11），避免引入 `unsafe` FFI 边界和构建期 C 工具链耦合；纯值子集同时跨后端对拍 C11 Route B v0，保证双后端语义一致。
3. **无环构建与定点校验（Stage1 == Stage2）**：严禁在 `build.rs` 中调用正在编译的 `vouch` 实时生成自身源码（防止循环构建依赖）。自举产物（`crates/vouch-self-core/src/*.rs` 与测试向量）直接受版本控制，并在 CI 中由新编译出的 `vouch` 执行 `vouch gate --no-cache` 与**定点逐字节重生成比对**（Stage1 == Stage2），确保源码、证明与生成产物绝不漂移。

---

## 2. 仓库现状基线（13-Crate 工作区实测）

当前工作区已完整落地 **S0/K0 + S1/K1 + S2.1–S2.3 / K2.0–K2.2 + MVP 联合验收**（`vcl-k2-v2`、`sir-s2-v1`、`vir-s2-v1`、`vouch-c11-abi-v1`），具备以下实测能力与代码规模：

### 2.1 各 Crate 生产代码体量（不含单元测试与集成测试）

| 分层 | Crate | 生产代码行数 | 核心职责与关键模块 |
| --- | --- | ---: | --- |
| **证明核与前端 TCB** | `vouch-kernel` | ~19,926 | 独立检查核：`proof.rs` (~9.3k)、`admit.rs` (~6.7k)、`types.rs` (~2.1k)、`eval.rs` (~1.3k)、`pretty.rs` (~0.6k) |
| | `vouch-front` | ~9,537 | 词法/语法解析、类型检查、单调性/效果/`via` 检查 |
| | `vouch-sir` | ~2,360 | 规约中间表示 `SIR`（保留量词、`SirLaw`、裁决与义务） |
| | `vouch-lower` | ~1,385 | `SIR → VCL` 一阶脱糖（`fold_until`、闭包提升、短路路径义务） |
| **求解、探索与证明生态** | `vouch-proof` | ~12,111 | `.vpf` 证明脚本解析、线性算术/引理编译与证明合成 |
| | `vouch-alethe` | ~11,040 | 不受信 Alethe 2.0 重建器（Core + QF_UF + QF_LIA → `vouch-kernel`） |
| | `vouch-explore` | ~8,921 | `probe` / `falsify` / `shrink` / 契约语义 `diff` |
| | `vouch-smt` | ~1,706 | 纯 Rust CDCL 求解器、有限行为表求解与解校验 |
| **执行 IR、后端与运行时** | `vouch-codegen-c` | ~7,542 | `vouch-c11-abi-v1`、Route A `export-c`、Route B v0 `--target c` |
| | `vouch-vir` | ~5,331 | 可执行降级 IR `VIR` 与多后端边界检查 |
| | `vouch-codegen-rust` | ~4,209 | `#![no_std]` + `#![forbid(unsafe_code)]` Rust 后端与 WASM 胶水 |
| | `vouch-rt` | ~645 | `#![no_std] + alloc` 运行时（`BigInt`、`Checked*`、`DeltaMap`、`Witness`） |
| **CLI 与发布门禁** | `vouch-cli` | ~17,150 | 命令调度、`gate`（`vouch.toml` + `vouch.certs.lock`）、`clarify`、局部诊断 |

### 2.2 已就绪基础设施

- **证明与证据链**：支持 `.vpf` 归纳证明与外部 `cvc5` Alethe 2.0 重建；支持 `ContractLaw`、`ContractEnsures`、`AdapterOk`、`CheckerSoundness` 与跨函数一等值级 `Checked<T, P>`（`CheckedConstruct`）；`vouch gate --no-cache` 支持按性质放行门槛与单向目录依赖校验（`specs/` / `witnesses/` / `src/` / `proofs/`）。
- **多后端与 Route A / B**：`vouch codegen --target rust` 已覆盖全量可执行 `VIR`（含 `Int`/`u64`/`List`/`Map`/`inout`/`@verify`）；`--target wasm` 已覆盖纯值标量边界；Route A（`vouch export-c`）与 Route B v0 / **v1（`2164bd0` 已落地：Checked `Int`/`i64`、只读 `List<T>` 切片、有界 `ForList` 循环、固定值 `inout`）** 共享零堆 ISO C11 ABI。

---

## 3. 离真正“自举”的四大核心 Gap 与设计选型

### Gap A：语言表达能力（决定能用 `.vch` 写多复杂的内核组件）

当前前端（`vouch-front`）与小核（`vouch-kernel`）在表达力上存在 4 项硬边界：
1. **无通用递归与显式下降度量**：`parser.rs` 拒绝 `while`/`loop`，`admit.rs` 拒绝一切调用环（`CyclicDefinition`），仅支持有限集合上的 `for`/`fold`。无法表达项替换、类型检查、求值器或合一算法。
2. **无递归代数数据类型（Recursive ADT）**：`ValType` 不支持递归结构体/枚举（无 `Box<T>`），无法直接定义树形 `ExprAst`、`VclTerm` 或 `ProofStep`。
3. **缺少字节/文本与完整定宽数值类型**：当前仅开放 `Bool`、`Int`、`u64`（`CheckedI64`/`CheckedI128` 仅在底层 IR 占位），缺少 `u8`、`u32`、`i64`、`Bytes` 与 `String`；lexer/parser/源代码 emitter 均无法用 `.vch` 编写。
4. **缺少模块化、泛型与错误传播语法**：多 `.vch` 文件扁平合并，无 `mod`/`use` 边界；无参数多态泛型（导致 `DeltaMap<K, V>`、通用拓扑排序等不可复用）；无 `Result<T, E>` 与 `?` 糖。

> **关键设计选型：不引入 Lean 式全依赖类型（CIC），走“单态化泛型 + 良基归纳 + 精化类型”路线**
> - **为何拒绝全依赖类型**：全依赖类型将值计算混入类型检查（Universe hierarchy、类型级归约、definitional vs propositional equality 与 transport），会显著膨胀并复杂化 TCB，破坏 Vouch 最核心的差异化优势——`Spec Explorer`（有界探针/反例搜索）与一阶 SMT 自动证明，且难以配合零堆 AOT C11 代码生成。
> - **替代方案**：采用类似 **Verus / Dafny / Why3** 的分层方案：
>   1. **编译期单态化泛型**：面向 `SIR`/`VIR`/C11 零运行时与零逻辑负担，解决 `DeltaMap<K, V>` 与通用算法复用；
>   2. **扁平 Arena 索引 + 严格正性归纳 ADT + 显式 `decreases` 度量**：写编译期/内核项结构优先采用扁平 `List<Node>` + `u64` 索引（天然拓扑递减、零堆指针、兼容 C11/WASM），再辅以严格正性归纳 ADT；
>   3. **强化 `Checked<T, P>` 精化类型**与补充 `mod`/`use`、`Result<T, E>` + `?` 语法糖。

### Gap B：证明小核（TCB）自身过胖 + 自动化证明缺口

1. **TCB 过胖**：`vouch-kernel` 生产代码已达 ~19.9k 行（仅 `proof.rs` + `admit.rs` 即 ~16k 行），内部耦合了大量针对 `List`/`Map` 组合子的特化 `ReduceRule` 与复杂 `PathFacts` 推导。若直接以 `.vch` 重写 ~20k 行代码，不仅证明维护成本极高，也违背“小核极简”原则。必须先**做减法**：拆出 **2k–3k 行的极简核心核 `vcl-core`**，把高层组合子引理与上下文传播下沉为不受信 `vouch-proof` 生成的标准库定理和显式证明步。
2. **证明规则与自动化缺口**：当前 `ProofStep` 仅有 `ListInduct` 与 `MapInduct`，缺乏面向 Arena 索引与递归函数证明的通用**良基归纳（Well-founded Induction）**；`vouch-alethe` 仅覆盖 `Core + QF_UF + QF_LIA`，尚未覆盖量化实例化、ADT 理论与定宽算术，需与 `vouch-proof` 轻量 tactic（自动 `simp`/分类讨论）配合，降低手写 `.vpf` 成本。

### Gap C：翻译链信任断层（比“重写编译器”更关键的真问题）

当前工具链存在一个根本性的架构分叉：

```text
.vch ─► vouch-front ─► SIR ─┬─► vouch-lower ─► VCL ─► vouch-kernel (签发 .vcert 证书)
                             └─► vouch-vir   ─► vouch-codegen-{rust,c} (生产运行代码)
```

`vouch-kernel` 验证的是上方路径送达的 VCL 命题，而线上执行的是下方路径生成的 Rust/C11 代码。解析、名称解析、`SIR` 构建、`vouch-lower`（1.4k 行）、`vouch-vir`（5.3k 行）与代码生成器合计 ~30k 行未形式化验证的翻译链（历史上的 K1.2.1/K1.2.2 缺陷正是发生在 `lower` 层）。

因此，自举的核心价值之一是引入**独立极简的 Translation Validator（翻译校验器）**——无需一次性形式化证明整个编译器对所有输入正确，只需在每次编译后用**不共享降级辅助函数**的独立校验器核对本次产出的 `VCL`/`VIR` 与 `SIR` 语义等价（尤其是仅 ~1.4k 行的 `vouch-lower`），再结合多后端差分对拍与 `audit --show` 人工审计闭合整条信任链。

### Gap D：代码生成面向工程集成与零拷贝的演进

- **Rust 后端**：除独立 crate 输出外，需要模块级嵌入模式（`--rust-mode module`）、按需 `#[derive(...)]` 与面向热路径的借用/零拷贝优化（减少高频调用下的 `Clone` 与 `BigInt` 分配）。
- **C11 后端**：Route B v0 与 **v1（已在 `2164bd0` 落地）** 已覆盖纯值微核、Checked `Int`/`i64`、只读 `List<T>` 切片、有界 `for` 循环与固定值 `inout`；嵌入式全场景剩余工作聚焦 **v2**（固定容量 `BoundedList`/`BoundedMap`、零堆 `@verify` 运行期隔离包装壳）。

---

## 4. 分阶段 Roadmap（Phase 1 – Phase 4）

### Phase 1（当前执行 · 零语言改动）：自举 0.5 — 自检闭环 + 首批生产微核落地

目标：在不改动 `.vch` 语言语法与 `vcl-k2-v2` 核心语义的前提下，用现有 Vouch 工具链验证并生成 Vouch 自身第一批纯值/有限容器裁决核，同时补齐 Rust 侧 Route A 测试向量导出能力，建立 CI 自举定点门禁。

1. **`vouch-codegen-rust` 模块模式**：新增 `emit_rust_module` 与 CLI `--rust-mode <crate|module>`（仅 `--target rust` 允许，其余后端 fail-closed 拒绝），支持将生成代码直接嵌入 `#![no_std]` Rust crate 子模块。
2. **建立 `self-verify/` 项目与 `crates/vouch-self-core` 工作区成员**：
   - `crates/vouch-self-core` 为 `#![no_std]`、`#![forbid(unsafe_code)]`，仅依赖 `vouch-rt`；
   - 落地 4 个经 `.vch` 规约、闭合 `decision` 与 `.vpf` 全称证明并通过 `vouch codegen --target rust --rust-mode module` 生成接入工作区的生产微核：
     - **`gate_policy`** → 接入 `crates/vouch-cli/src/gate.rs`（`AllowEvidence::matches`、`is_forbidden_dep`、发布门槛 `satisfied` 逻辑）；
     - **`smt_verify`** → 接入 `crates/vouch-smt/src/cdcl.rs` (`verify_model`) 与 `table.rs` (`verify_table_solution`)；
     - **`linear_arith`** → 接入 `crates/vouch-kernel/src/proof.rs` (`verify_linear_arith` Farkas 线性算术校验核)；
     - **`witness_fsm`** → 纯值 `@verify` 仲裁状态机（仅 `bool` + `Struct` + `Enum`，同时兼容 Rust 与 Route B v0 C11 后端，用于跨后端三路对拍）。
3. **落地 Route A-Rust（`vouch export-rust`）与 `DeltaMap` 向量对拍**：
   - 在 `vouch-cli` 新增 `export-rust` 子命令，复用 `vouch-explore` 采集 `DEC`、语料与采样测试向量并输出自包含 `#![forbid(unsafe_code)]` Rust 向量模块；
   - 编写 `self-verify/specs/delta_map_model.vch`，导出确定性向量并接入 `crates/vouch-rt/tests/` 实时对拍 `vouch_rt::DeltaMap`。
4. **CI 定点闭环**：配置 `self-verify/vouch.toml` 与 `self-verify/vouch.certs.lock`，新增 `crates/vouch-cli/tests/self_bootstrap_phase1.rs`（门禁检查、4 微核 + 向量文件 Stage1 == Stage2 逐字节一致校验、`witness_fsm` 三路交叉验证），并在 `.github/workflows/ci.yml` 强制运行 `vouch gate --config self-verify/vouch.toml --no-cache`。

### Phase 2（中期）：最小高杠杆语言增量 + 真实系统微核（CartOS v1 & Vouch 扩展）

1. **语言最小增量**：
   - 定宽类型 `i64` / `u32` / `u8` 与只读字节切片 `Bytes`；
   - 结构递归与显式 `decreases` 下降度量（先支持按 `u64`/列表长度递减的良基递归）；
   - 基础模块边界（`mod` / `use`，与 `vouch.toml` `[layout]` 单向依赖统一）；
   - `Result<T, E>` 与 `?` 错误传播语法糖（纯前端脱糖）；
   - 编译期单态化参数多态泛型（`struct Foo<T>` / `fn bar<T>`）。
2. **代码生成演进**：
   - **Route B-C11 补全与 v2 推进**（在 `2164bd0` 已落地 v1 的基础上）：补充 `u32`/`u8`/`Bytes` 对齐，并按 Phase 4 推进 v2（固定容量容器与零堆 `@verify`），打通 `cart_mem` 等带运行期校验壳的真实嵌入式槽位表生产生成；
   - **Rust 库集成打磨**：支持控制可见性/derive 与切片借用传参，降低热路径克隆成本。

### Phase 3（中长期）：内核瘦身 + `vcl-core` 信任根自举

1. **内核两层拆解**：将现行 ~19.9k 行 `vouch-kernel` 瘦身为 **2k–3k 行扁平 Arena 索引版 `vcl-core`**（极简类型检查、定义无环准入、最小等式/替换/良基归纳规则）+ 上层不受信标准库引理/tactic 合成层（`vouch-proof`）。
2. **自举 `vcl-core`**：使用 Phase 2 的 Arena 索引 + `decreases` 证明 `vcl-core` 的核心元性质（准入无环、证明步良型与 fail-closed），同时生成 **Rust 与 C11/WASM 双份独立 `vcl-core`** 在 CI 中互相交叉核验同一批 `.vcert`。
3. **证明自动化强化**：补齐通用良基归纳规则，扩展 `vouch-alethe` 支持定宽整数、ADT 与量化实例化，增加基础 `simp`/`case_split` 自动 tactic 合成器。

### Phase 4（远期 · 按需演进）：翻译校验闭环 + 嵌入式全能力

1. **独立 Translation Validator**：为 `vouch-lower`（1.4k 行）和 `vouch-vir` 实现用 `.vch` 编写且**不共享降级辅助函数**的独立翻译校验器，确认每次降级后的 `VCL`/`VIR` 与 `SIR` 语义等价，把翻译链从 TCB 中剔除。
2. **Route B-C11 v2**：固定容量 `BoundedList`/`BoundedMap` 与基于调用方暂存槽位的零堆 `@verify(witness = ..., fallback = ...)` 运行期隔离壳（详细实施见 [Phases 2–4 详细实施计划](bootstrap-phases-2-4-plan.md)）。
3. **VIR 零拷贝与范围消除优化**：在 `VIR` 层引入只读借用/就地复用与基于已证边界的溢出检查消除。
4. **明确反目标**：不强行用 `.vch` 重写 `vouch-cli`（`clap`/TOML/JSON/子进程管理）、`vouch-explore` 启发式探索器与完整前端词法/语法分析器。

---

## 5. Phase 1 详细验收标准（AC-1 至 AC-6）

Phase 1 交付须同时满足以下 6 项硬性验收标准方可通过评审：

| 编号 | 验收项 | 必过检查 |
| --- | --- | --- |
| **AC-1** | **`--rust-mode module` 后端支持** | `vouch codegen --target rust --rust-mode module` 不发射 `#![no_std]` 与 `extern crate alloc;`，可在 `#![no_std]` crate 子模块直接编译；传给 `--target wasm` 或 `--target c` 时 fail-closed 退出码 `2` 且不写文件。 |
| **AC-2** | **`self-verify/` 门禁与证书锁** | `cargo run --locked -p vouch-cli -- gate --config self-verify/vouch.toml --no-cache` 返回退出码 `0`、`status == "Pass"`、零 `layout_violations`、零 `disallowed_assumptions`；4 个微核的所有核心 `law` 与闭合 `decision` 均由 `.vpf` 在 `vcl-k2-v2` 下证毕并锁定在 `vouch.certs.lock`。 |
| **AC-3** | **4 微核生成与真实接入** | `crates/vouch-self-core` 编译通过且 `#![forbid(unsafe_code)]` + `#![no_std]`；`vouch-cli/src/gate.rs`、`vouch-smt/src/{cdcl,table}.rs` 与 `vouch-kernel/src/proof.rs` 已真实调用生成的微核函数且全部既有单元测试无回退。 |
| **AC-4** | **`vouch export-rust` 与 `DeltaMap` 对拍** | `vouch export-rust` 完整运行（包含 `DEC`、`corpus` 与采样），生成 `crates/vouch-rt/tests/delta_map_vectors.rs` 并在 `vouch-rt` 测试中实测对拍 `vouch_rt::DeltaMap` 全量通过。 |
| **AC-5** | **定点一致与跨后端交叉验证** | `crates/vouch-cli/tests/self_bootstrap_phase1.rs` 验证 4 个微核 + `delta_map_vectors.rs` 重新生成后与仓库文件**逐字节一致**（Stage1 == Stage2），且 `witness_fsm.vch` 在 SIR、Rust 生成模块与 C11 Route B v0 / Route A 之间三路结果一致。 |
| **AC-6** | **工作区全量构建与 CI 卫生** | `cargo fmt --all -- --check`、`cargo clippy --locked --workspace --all-targets -- -D warnings`、`cargo test --locked --workspace` 全绿；`.github/workflows/ci.yml` 已接入 `self-verify gate`；**未触碰**任何既有非相关未提交修改文件。 |
