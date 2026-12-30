# Vouch

> A lightweight, Contract-first language for verified core modules.

Vouch 面向需要明确行为保证的业务核心。人类审查允许的结果和关键场景，AI 可以生成候选模型、生产实现和证明。工具按性质说明检查了什么、依赖哪些假设、还缺哪些证据。

**Design v5 · S0/K0 + S1.1/K1.0** · 当前仓库已包含完整的设计评审文档与可运行的 9-crate Rust 工作区（`vouch-front`、`vouch-sir`、`vouch-explore`、`vouch-lower`、`vouch-kernel`、`vouch-vir`、`vouch-codegen-rust`、`vouch-rt`、`vouch-cli`）。

## 快速运行

```sh
cargo test --workspace
cargo run -p vouch-cli -- probe examples/abs/loose.vch --target abs --input 'x=-1' --output '0..=2'
cargo run -p vouch-cli -- check examples/settlement/v1.vch --target settle_model --decisions examples/settlement/decisions --kernel
cargo run -p vouch-cli -- check examples/settlement/v1.vch examples/settlement/fast.vch --target settle_batch_no_rollback --decisions examples/settlement/decisions
cargo run -p vouch-cli -- check examples/settlement/v1.vch examples/settlement/fast.vch --target settle_batch --decisions examples/settlement/decisions --kernel
cargo run -p vouch-cli -- codegen examples/settlement/v1.vch examples/settlement/fast.vch --target rust -o target/gen/settlement_fast.rs
cargo run -p vouch-cli -- diff --semantic examples/settlement/v1.vch examples/settlement/gross.vch --target settle_model --decisions examples/settlement/decisions
cargo run -p vouch-cli -- audit --show settle_batch --decisions examples/settlement/decisions examples/settlement/v1.vch examples/settlement/fast.vch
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

- [MVP 架构设计 v5 · Contract-first](docs/mvp-architecture.md) — 对外语义、观察完整性与证据边界
- [S1/K1 实施计划 · 状态适配、VIR 与安全 Rust 代码生成](docs/s1-k1-implementation-plan.md) — `inout`、`implements ... via`、`AdapterOk` 自动保持、`K1.0` 状态双算与 `VIR → Rust` 三路对拍
- [S0/K0 演示说明与 K0 小核规则](docs/s0-k0-walkthrough-and-k0-rules.md) — 从干净检出开始的复现命令、退出码、小核准入求值规则与未覆盖语义边界
- [S0/K0 原型实施计划](docs/s0-k0-implementation-plan.md) — 从整数绝对值到三条清结算裁决，含任务依赖、命令与验收矩阵
- [第五轮评审 · 验证条件也要经得起修改](docs/design-r5-review.md) — 回应 R4，附弱守卫和丢失提前返回的变异实验
- [第四轮评审 · 打通原型落地的五处接口断层](docs/design-r4-review.md) — `via` 观察桥、K0 一阶脱糖、`SirLaw` 归一化与 `SIR`/`VIR` 双层边界
- [第三轮评审 · 从 Spec-First 到 Contract-first](docs/design-r3-review.md) — 回应 R2，附共享规则变异实验
- [第二轮评审 · 接上 Spec-First 与可信小核的断点](docs/design-r2-review.md) — 抽象契约、逻辑准入与证据分层
- [第一轮评审 · 让 Spec 成为第一等开发产物](docs/mvp-architecture-review.md) — 清结算场景、规约探索与语义差异

当前已完成 S0/K0 与 S1.1/K1.0（含 `inout`、`implements ... via`、`AdapterOk` 自动账本保持、`K1.0` 闭合双算及 `SIR → VIR → 安全 Rust` 三路对拍）。SAT/SMT 跨输入行为表、`.vpf` 全称结构归纳留待 S1.2/K1.1，运行时 Witness 隔离与回退包装壳留待 S2/K2。
