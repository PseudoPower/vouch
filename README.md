# Vouch

> A lightweight, Contract-first language for verified core modules.

Vouch 面向需要明确行为保证的业务核心。人类审查允许的结果和关键场景，AI 可以生成候选模型、生产实现和证明。工具按性质说明检查了什么、依赖哪些假设、还缺哪些证据。

**Design v5 · S0/K0 + S1/K1 + K1.2.2 (`vcl-k1-v2`)** · 当前仓库已包含完整的设计评审文档与可运行的 11-crate Rust 工作区（`vouch-front`、`vouch-sir`、`vouch-smt`、`vouch-explore`、`vouch-lower`、`vouch-kernel`、`vouch-proof`、`vouch-vir`、`vouch-codegen-rust`、`vouch-rt`、`vouch-cli`）。

> **评审基线与回归状态**　K1.1（基线 `0737fc2`，[评审报告](docs/k1.1-kernel-review.md)）、K1.2.1（基线 `95dee61`，[复审报告](docs/k1.2.1-lowering-review.md)）与 K1.2.2（基线 `46dce79`，[复审报告](docs/k1.2.2-review.md)）的原始反例已纳入默认回归套件。[T26–T34](crates/vouch-cli/tests/kernel_soundness_review.rs)、[K1.2.1 定义域回归](crates/vouch-cli/tests/k1_2_1_definedness_review.rs)、[T35–T39](crates/vouch-cli/tests/k121_review.rs) 与 [T40–T44](crates/vouch-cli/tests/k122_review.rs) 均已通过（`k121_review` 与 `k122_review` 均为 `5 passed, 0 failed, 0 ignored`）。

> **[K1.2.2 修复复审](docs/k1.2.2-followup-review.md)**　`db7fb3e` 仍可能把期望值不符或间接调用被测函数的闭合 DEC 标为已证明。部分长列表在 macOS arm64 的 debug 构建中会在准入时栈溢出。[T45–T50](crates/vouch-cli/tests/k122_followup.rs) 中 T45–T48 为待修复用例，T49–T50 默认运行并通过。

**验证范围与已知受限边界**　把 VCL 结论解释为源码 Contract/Law 仍依赖 `vouch-front`、`vouch-sir`、`vouch-lower` 与 `vouch-kernel`（`vcl-k1-v2`）的正确性；回归套件验证已知反例，但不构成前端与降级器的形式化正确性证明。当前明确受限并采取**默认拒绝（fail-closed）**的边界包括：
- **控制流与守卫副作用**：`match` 守卫内部提前 `return`、修改外层可变变量或通过 `inout` 实参产生写入的 `match` 守卫，以及跨越闭包或量词边界的 `return`，均会在降级阶段拒绝并返回带源码 `Span` 的错误；
- **高阶回调前提**：五类组合子（`ListMap`、`ListFilter`、`ListFold`、`FoldUntil`、`MapMapValues`）支持在调用点利用捕获实参与路径事实消解回调 `requires`，依赖未知动态元素参数的前提一律保留未决并拒绝准入（`UnresolvedCalleePrecondition`）；
- **自动义务范围**：首批源码自动义务支持确定性、同签名、单点、无 `via`/`inout` 的 Law，已覆盖 `settle_model::conservation`；跨输入、`@nondet`、`via`、`inout` 与 `ensures` 仍保留待证并在 `audit` 中显式列明原因。

### 从 `vcl-k1-v1` 迁移证书

`vcl-k1-v1` 旧证书缺少义务绑定字段，不能静默升级，在 `audit --no-cache --cert` 中会被明确拒绝（退出码 `4`）。请按以下命令重新签发并无缓存重验 `vcl-k1-v2` 证书：

```sh
cargo run --locked -p vouch-cli -- prove examples/settlement/v1.vch \
  --proof examples/settlement/proofs/conservation.vpf --cert-out target/k12.vcert
cargo run --locked -p vouch-cli -- audit --no-cache examples/settlement/v1.vch \
  --proof examples/settlement/proofs/conservation.vpf --cert target/k12.vcert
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

当前已完成完整的 **S0/K0 + S1/K1 + K1.2.2 (`vcl-k1-v2`)** 里程碑（含 `inout`、`implements ... via`、`AdapterOk` 自动账本保持、`VIR → 安全 Rust` 三路对拍、有序反例缩减与语料库、内置纯 Rust CDCL 有限行为表求解、契约级精化 `diff`、以及零特设公理且绑定独立源码 `ProofObligation` 的 `vcl-k1-v2` `.vpf` 全称证明小核与 `settle_model::conservation` 证书）。运行时 Witness 隔离（CoW/Delta Overlay）、原子提交/回退包装壳、跨输入/`via`/`inout` 通用义务与 Alethe 外部证明重建留待 S2/K2。
