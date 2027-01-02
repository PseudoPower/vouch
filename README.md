# Vouch

> A lightweight, Contract-first language for verified core modules.

Vouch 面向需要明确行为保证的业务核心。人类审查允许的结果和关键场景，AI 可以生成候选模型、生产实现和证明。工具按性质说明检查了什么、依赖哪些假设、还缺哪些证据。

**Design v5 · S0/K0 + S1/K1 + S2.1–S2.3 / K2.0–K2.2 + 联合验收（MVP Complete · `vcl-k2-v2`, `sir-s2-v1`, `vir-s2-v1`, `vouch-c11-abi-v1`）** · 当前仓库已包含完整的设计评审文档与可运行的 13-crate Rust 工作区（`vouch-front`、`vouch-sir`、`vouch-smt`、`vouch-explore`、`vouch-lower`、`vouch-kernel`、`vouch-proof`、`vouch-alethe`、`vouch-vir`、`vouch-codegen-rust`、`vouch-codegen-c`、`vouch-rt`、`vouch-cli`）。

> **评审基线与回归状态**　K1.1（基线 `0737fc2`，[评审报告](docs/k1.1-kernel-review.md)）、K1.2.1（基线 `95dee61`，[复审报告](docs/k1.2.1-lowering-review.md)）、K1.2.2（基线 `46dce79`，[复审报告](docs/k1.2.2-review.md)）、K1.2.2 修复复审（基线 `db7fb3e`，[复审报告](docs/k1.2.2-followup-review.md)）与 S2.1/K2.0 评审（基线 `a2f8a35`，[评审报告](docs/s2-k2-part1-review.md)，[T63–T73](crates/vouch-cli/tests/s2_k2_part1_review.rs)）的全部反例均已修复并纳入默认回归套件；S2.2/K2.1（[实施计划](docs/s2-k2-part2-implementation-plan.md)）落地不受信 Alethe 2.0 证明重建 crate `vouch-alethe`（Core + QF_UF + QF_LIA → `vouch-kernel` 独立复核，[T74–T83 防伪回归矩阵](crates/vouch-cli/tests/s2_k2_part2_alethe_matrix.rs)）；S2.3/K2.2（[实施计划](docs/s2-k2-part3-implementation-plan.md)）进一步落地跨函数一等值级 Witness `Checked<T, P>`（运行期 `Checked::check` 与两阶段拓扑防环的静态 `Checked::from_proved`、`vouch codegen` fail-closed 门禁及 Rust 私有字段封装）与清结算四条 Law 全称证明（`examples/settlement/proofs/all_laws.vpf`，[T84–T95 验收矩阵](crates/vouch-cli/tests/s2_k2_part3_checked_matrix.rs)）。

**验证范围与已知受限边界**　把 VCL 结论解释为源码 Contract/Law/Ensures/AdapterOk/CheckerSoundness/CheckedConstruct 仍依赖 `vouch-front`、`vouch-sir`、`vouch-lower` 与 `vouch-kernel`（`vcl-k2-v2`）的正确性；回归套件验证已知反例，但不构成前端与降级器的形式化正确性证明。当前明确受限并采取**默认拒绝（fail-closed）**的边界包括：
- **控制流与守卫副作用**：`match` 守卫内部提前 `return`、修改外层可变变量或通过 `inout` 实参产生写入的 `match` 守卫，以及跨越闭包或量词边界的 `return`，均会在降级阶段拒绝并返回带源码 `Span` 的错误；
- **高阶回调前提**：五类组合子（`ListMap`、`ListFilter`、`ListFold`、`FoldUntil`、`MapMapValues`）支持在调用点利用捕获实参与路径事实消解回调 `requires`，依赖未知动态元素参数的前提一律保留未决并拒绝准入（`UnresolvedCalleePrecondition`）；
- **自动义务、静态 `from_proved` 与运行时校验分层**：源码独立义务已覆盖 `ContractLaw`（含确定性跨输入与 `via`）、`ContractEnsures`、`AdapterOk`、`CheckerSoundness` 与 `CheckedConstruct`；含未消解 `Checked::from_proved` 的模块在 `admit_env` 与 `vouch codegen` 中均 fail-closed 拒绝（退出码 `2`）；未提供 `CheckerSoundness` 证明的 `@verify` 包装壳在 `audit` 中明确标为 `RuntimeChecked (UnprovedChecker)`，绝不冒充已证可靠性。

### 从 `vcl-k1-*` / `vcl-k2-v1` 迁移证书

`vcl-k1-v1`、`vcl-k1-v2` 与 `vcl-k2-v1` 旧证书不能静默升级为 `vcl-k2-v2`，在 `audit --no-cache --cert` 中会被明确拒绝（退出码 `4`）。请按以下命令重新签发并无缓存重验 `vcl-k2-v2` 证书：

```sh
cargo run --locked -p vouch-cli -- prove examples/settlement/v1.vch \
  --proof examples/settlement/proofs/all_laws.vpf --cert-out target/k22_settle_all.vcert
cargo run --locked -p vouch-cli -- audit --no-cache --show settle_model \
  --proof examples/settlement/proofs/all_laws.vpf --cert target/k22_settle_all.vcert \
  examples/settlement/v1.vch
cargo run --locked -p vouch-cli -- prove examples/checked/v1.vch \
  --proof examples/checked/proofs/checked_sorted.vpf --cert-out target/k22_checked.vcert
cargo run --locked -p vouch-cli -- audit --no-cache --show pair_sorted \
  --proof examples/checked/proofs/checked_sorted.vpf --cert target/k22_checked.vcert \
  examples/checked/v1.vch
cargo run --locked -p vouch-cli -- prove examples/plan/v1.vch examples/plan/candidates.vch \
  --proof examples/plan/proofs/checker_soundness.vpf --cert-out target/k22_plan.vcert
cargo run --locked -p vouch-cli -- audit --no-cache --show plan_buggy_overdraft \
  --proof examples/plan/proofs/checker_soundness.vpf --cert target/k22_plan.vcert \
  examples/plan/v1.vch examples/plan/candidates.vch
```

## 快速运行

```sh
cargo test --workspace
cargo run -p vouch-cli -- probe examples/abs/loose.vch --target abs --input 'x=-1' --output '0..=2'
cargo run -p vouch-cli -- probe examples/settlement/v1.vch --target settle --domain examples/settlement/small_cross.toml --solve-cross-laws
cargo run -p vouch-cli -- check examples/settlement/v1.vch examples/settlement/fast.vch --target settle_batch_no_rollback --decisions examples/settlement/decisions
cargo run -p vouch-cli -- falsify examples/settlement/v1.vch examples/settlement/fast.vch --target settle_batch_no_rollback --decisions examples/settlement/decisions --corpus target/corpus/settlement.vcases.json
cargo run -p vouch-cli -- check examples/settlement/v1.vch examples/settlement/fast.vch --target settle_batch --decisions examples/settlement/decisions --kernel
cargo run -p vouch-cli -- codegen examples/settlement/v1.vch examples/settlement/fast.vch --target rust -o target/gen/settlement_fast.rs
cargo run -p vouch-cli -- diff --semantic --contracts examples/abs/loose.vch examples/abs/strict.vch --target abs --input 'x=-2..=2' --output '-2..=2'
cargo run -p vouch-cli -- prove examples/settlement/v1.vch --proof examples/settlement/proofs/conservation.vpf --cert-out target/certs/settlement_conservation.vcert
cargo run -p vouch-cli -- audit --no-cache --proof examples/settlement/proofs/conservation.vpf --cert target/certs/settlement_conservation.vcert examples/settlement/v1.vch
cargo run -p vouch-cli -- prove examples/abs/strict.vch --alethe examples/abs/proofs/abs_nonneg.alethe --target abs_ok --obligation ensures:abs/ensures_0@abs_ok --cert-out target/certs/abs_alethe.vcert
cargo run -p vouch-cli -- audit --no-cache --show abs_ok --alethe examples/abs/proofs/abs_nonneg.alethe --obligation ensures:abs/ensures_0@abs_ok --cert target/certs/abs_alethe.vcert examples/abs/strict.vch
cargo run -p vouch-cli -- prove examples/plan/v1.vch examples/plan/candidates.vch --alethe examples/plan/proofs/checker_soundness.alethe --target plan_buggy_overdraft --obligation checker_soundness:plan@v1/ensures_0@plan_buggy_overdraft --cert-out target/certs/plan_alethe.vcert
cargo run -p vouch-cli -- prove examples/settlement/v1.vch --proof examples/settlement/proofs/all_laws.vpf --cert-out target/certs/settlement_all_laws.vcert
cargo run -p vouch-cli -- prove examples/checked/v1.vch --proof examples/checked/proofs/checked_sorted.vpf --cert-out target/certs/checked_sorted.vcert
cargo run -p vouch-cli -- prove examples/checked/v1.vch --alethe examples/checked/proofs/clamp_nonneg.alethe --target clamp_nonneg --obligation checked:clamp_nonneg/checked_0@clamp_nonneg --cert-out target/certs/clamp_nonneg.vcert
cargo run -p vouch-cli -- codegen examples/checked/v1.vch --target rust --proof examples/checked/proofs/checked_sorted.vpf --alethe examples/checked/proofs/clamp_nonneg.alethe --proof-target clamp_nonneg --obligation checked:clamp_nonneg/checked_0@clamp_nonneg -o target/gen/checked_verified.rs
cargo run -p vouch-cli -- export-c examples/cart_mem/v1.vch --target reserve_ticket --oracle reserve_ticket_impl --prefix cart_mem -o target/gen/cart_mem_reserve_oracle.h
cargo run -p vouch-cli -- gate --config examples/settlement/vouch.toml --no-cache
cargo run -p vouch-cli -- clarify examples/abs/loose.vch --target abs --input 'x=-2..=2' --output '-2..=2'
cargo run -p vouch-cli -- falsify examples/abs/loose.vch --target abs_bad --local-obligations --obligation ensures_0 --input 'x=-3..=3'
cargo run -p vouch-cli -- codegen examples/checked/v1.vch --target wasm --proof examples/checked/proofs/checked_sorted.vpf --alethe examples/checked/proofs/clamp_nonneg.alethe --proof-target clamp_nonneg --obligation checked:clamp_nonneg/checked_0@clamp_nonneg -o target/gen/checked_verified.wasm
cargo run -p vouch-cli -- codegen <module.vch> --target c --prefix <prefix> -o target/gen/<module>.h
```

## 一份契约，两种写法

可以用 `contract` 直接约束结果，无需参考实现。例如整数排序只需约定输出非降且各元素重数不变。也可以用一段可执行的 `spec` 指定唯一结果。

```rust
spec sum(xs: List<Int>) -> Int {
    xs.fold(0, |acc, x| acc + x)
}
```

前端把 `spec` 展开为经过准入检查的函数体 `M` 和契约 `result == M(xs)`。另行声明 `implements`（或状态适配语法 `implements ... via`）的模型和生产代码都是需要验证的候选。替换候选不会自动改写业务规则。

## 开发流程

1. **审查行为。** 从 Contract、业务性质（Laws）和版本化裁决（DEC）起步。`vouch probe` 在没有生产实现时寻找歧义，`vouch diff --semantic` 比较规则或候选的可见差异。
2. **验证候选。** 可直接检查实现满足契约，也可经过已验证的参考模型。对原地修改的实现，`via` 未公开的新状态必须保持入口值。省略回滚守卫也不会取消这项检查。
3. **核对证据。** 验证层 `SIR` 驱动反例搜索与独立小核 `VCL`，执行降级层 `VIR` 织入增量隔离与 Witness 包装壳并生成目标代码。`vouch audit` 分别报告每条性质的目标、范围与可信依赖。

## 文档

- [Vouch 自举与长期演进 Roadmap · Verified-Core Bootstrap](docs/bootstrap-roadmap.md) — 验证核自举定位、13-crate 基线、四大技术 Gap 选型（单态化泛型/归纳 ADT/`decreases`/内核瘦身/Translation Validator）与 Phase 1–4 实施路线
- [Vouch 自举后续阶段落地计划 · Phase 2–4](docs/bootstrap-phases-2-4-plan.md) — 模块化与 `Result/?`、定宽类型与 `Bytes`、单态化泛型、`decreases` 良基递归、`vouch-vcl-core` 瘦身自举、独立 `SIR↔VCL/VIR` Translation Validator 与验收矩阵
- [Route B v0 工程设计 · 零堆分配 ISO C11 生产代码生成 (`vouch codegen --target c`)](docs/route-b-c11-codegen-design.md) — 共享 `vouch-c11-abi-v1` 零堆数据布局、目标驱动语句级降级、可移植 `CheckedU64` 算术陷阱与 [RB-02/04/05](crates/vouch-codegen-c/tests/route_b_c11_codegen.rs) · [RB-03/06/07](crates/vouch-cli/tests/route_b_c11_cli_matrix.rs) 验收矩阵
- [S2.3/K2.2 实施计划 · 跨函数值级 Witness `Checked<T, P>` 与清结算全法则证明](docs/s2-k2-part3-implementation-plan.md) — `Checked<T, P>`（`Checked::check` + 两阶段拓扑防环 `Checked::from_proved`）、`vouch codegen` fail-closed 门禁、`examples/settlement/proofs/all_laws.vpf` 四条 Law 全称证明与 [T84–T95 验收矩阵](crates/vouch-cli/tests/s2_k2_part3_checked_matrix.rs)
- [CartVM RV32IMC 试水示例 (`examples/cartvm_pilot`)](examples/cartvm_pilot/README.md) — `#![no_std] + alloc` 运行时与生成 Rust 代码交叉编译为 RV32IMC `.cart` 镜像，在 `cartvm` 中实测 `u64` / `BigInt` / `@verify + DeltaMap` 指令开销与堆分配，[回归与对拍测试](crates/vouch-cli/tests/cartvm_pilot.rs)
- [CartOS L3 内存配额账本建模与 C11 差分验证 (`examples/cart_mem`)](examples/cart_mem/README.md) — `cart_mem.c` 跨代多池账本形式化建模、`probe` 歧义暴露、`falsify` 最小反例缩减、`.vpf`/Alethe 2.0 `vcl-k2-v2` 证明与 31 步 C11 实时差分校验，[验证套件](crates/vouch-cli/tests/cart_mem_pilot.rs) · [路线 A C11 Oracle 导出 (`vouch export-c`)](crates/vouch-cli/tests/c11_export_oracle_matrix.rs)
- [S2.2/K2.1 实施计划 · Alethe 2.0 外部证明重建与防伪验收](docs/s2-k2-part2-implementation-plan.md) — 不受信 `vouch-alethe`（Core + QF_UF + QF_LIA）、`vouch-kernel` 独立复核、`--alethe`/`--solver cvc5` 与 [T74–T83 防伪回归矩阵](crates/vouch-cli/tests/s2_k2_part2_alethe_matrix.rs)
- [S2.2/K2.1 落地评审](docs/s2-2-k2-1-review.md) — Stage 2 对照计划、信任边界、实时 `cvc5` 路径与后续修复记录
- [S2.1/K2.0 代码评审](docs/s2-k2-part1-review.md) — 包装卫生性、策略依赖、回退一致与 [T63–T73 回归测试](crates/vouch-cli/tests/s2_k2_part1_review.rs)
- [S2.1/K2.0 实施计划 · 增量隔离、Witness 包装壳、多解 `plan` 与 K2 义务扩展](docs/s2-k2-part1-implementation-plan.md) — `DeltaMap`/`CowStage`、`@verify` 包装壳与回退、`expect_where`、`CheckerSoundness`/`AdapterOk`/跨输入义务、L1 路径值级 Witness 与 [T51–T62 回归矩阵](crates/vouch-cli/tests/s2_k2_part1_matrix.rs)
- [K1.2.2 修复复审](docs/k1.2.2-followup-review.md) — T40–T44 验收、闭合 DEC 证据与长列表准入
- [K1.2.2 可靠性复审](docs/k1.2.2-review.md) — 守卫写入、Step 路径事实、列表降级和 DEC 闭包元数据
- [K1.2.1 可靠性复审](docs/k1.2.1-lowering-review.md) — 两条源码反例、回调前提、闭包绑定与 [T35–T39 回归测试](crates/vouch-cli/tests/k121_review.rs)
- [K1.2.2 实施计划](docs/k1.2.2-implementation-plan.md) — 严格求值、提前返回、回调前提消解和稳定的闭包引用
- [K1.1 证明小核可靠性评审](docs/k1.1-kernel-review.md) — 两条错误推导、守恒 Law 变异与 [T26–T34 回归测试](crates/vouch-cli/tests/kernel_soundness_review.rs)
- [K1.2 实施计划](docs/k1.2-implementation-plan.md) — 值与变量检查、定义域一致性、独立生成证明义务和证书迁移
- [MVP 架构设计 v5 · Contract-first](docs/mvp-architecture.md) — 对外语义、观察完整性与证据边界
- [S1.2/K1.1 实施计划 · 反例缩减、有限行为表求解与 `.vpf` 证明小核](docs/s1-k1-part2-implementation-plan.md) — `vouch falsify`、纯 Rust CDCL 行为表、契约级精化 `diff`、`vcl-k1-v1` 归纳证明小核与清结算守恒全称证明
- [S1.1/K1.0 实施计划 · 状态适配、VIR 与安全 Rust 代码生成](docs/s1-k1-implementation-plan.md) — `inout`、`implements ... via`、`AdapterOk` 自动保持、`K1.0` 状态双算与 `VIR → Rust` 三路对拍
- [S0/K0 演示说明与 K0 小核规则](docs/s0-k0-walkthrough-and-k0-rules.md) — 从干净检出开始的复现命令、退出码、小核准入求值规则与未覆盖语义边界
- [S0/K0 原型实施计划](docs/s0-k0-implementation-plan.md) — 从整数绝对值到三条清结算裁决，含任务依赖、命令与验收矩阵
- [第五轮评审 · 验证条件也要经得起修改](docs/design-r5-review.md) — 回应 R4，附弱守卫和丢失提前返回的变异实验
- [第四轮评审 · 打通原型落地的五处接口断层](docs/design-r4-review.md) — `via` 观察桥、K0 一阶脱糖、`SirLaw` 归一化与 `SIR`/`VIR` 双层边界
- [第三轮评审 · 从 Spec-First 到 Contract-first](docs/design-r3-review.md) — 回应 R2，附共享规则变异实验
- [第二轮评审 · 接上 Spec-First 与可信小核的断点](docs/design-r2-review.md) — 抽象契约、逻辑准入与证据分层
- [第一轮评审 · 让 Spec 成为第一等开发产物](docs/mvp-architecture-review.md) — 清结算场景、规约探索与语义差异

当前已完成 **S0/K0 + S1/K1 + S2.1–S2.3 / K2.0–K2.2 + MVP 联合验收 (`vcl-k2-v2`, `sir-s2-v1`, `vir-s2-v1`, `vouch-c11-abi-v1`)** 全部里程碑（含 `DeltaMap`/`CowStage` 增量隔离、`@verify` Witness 包装壳与原子提交/失败回退、`@nondet plan` + `executes_to` + `expect_where` 多解裁决、`ContractEnsures`/`AdapterOk`/`CheckerSoundness`/`CheckedConstruct`/跨输入/`via` 全量源码义务生成、`RuntimeChecked` 账本、不受信 `vouch-alethe` Alethe 2.0 外部证明重建与小核独立复核、跨函数一等值级 Witness `Checked<T, P>` 与 `vouch codegen` 静态门禁、清结算 `settle_model` 四条 Law 全量第一性原理证明，以及联合验收收尾的局部反例诊断 `falsify --local-obligations` / `audit --diagnose-unproved`、按性质发布门槛与证书锁 `vouch gate` (`vouch.toml` + `vouch.certs.lock`)、Agent 澄清工作流 `vouch clarify`、`wasm32-unknown-unknown` WASM 集成与 `VIR`/C11 `-Wshadow -Wconversion` 多后端边界冻结，见 [T96–T100 联合验收矩阵](crates/vouch-cli/tests/mvp_joint_acceptance.rs)）。
