# Vouch

> A lightweight, Contract-first language for verified core modules.

Vouch 面向需要明确行为保证的业务核心。人类审查允许的结果和关键场景，AI 可以生成候选模型、生产实现和证明。工具按性质说明检查了什么、依赖哪些假设、还缺哪些证据。

**Design v4 / Pre-MVP** · 当前仓库提供设计文档。下列语法和命令是原型目标。

## 一份契约，两种写法

可以用 `contract` 直接约束结果，无需参考实现。例如整数排序只需要求输出非降且各元素重数不变。也可以用一段可执行的 `spec` 指定唯一结果。

```rust
spec sum(xs: List<Int>) -> Int {
    xs.fold(0, |acc, x| acc + x)
}
```

前端把 `spec` 展开为经过准入检查的函数体 `M` 和契约 `result == M(xs)`。另行声明 `implements`（或带守卫观察桥 `implements ... via`）的模型和生产代码都是需要验证的候选。替换候选不会自动改写业务规则。

## 开发流程

1. **审查行为。** 从 Contract、业务性质（Laws）和版本化裁决（DEC）起步。`vouch probe` 在没有生产实现时寻找歧义，`vouch diff --semantic` 比较规则或候选的可见差异。
2. **验证候选。** 可直接检查实现满足契约，也可经过已验证的参考模型。可变值语义（MVS）与 `via` 观察子句把原地状态变更与失败回滚纳入统一契约检查。
3. **核对证据。** 验证层 `SIR` 驱动反例搜索与独立小核 `VCL`，执行降级层 `VIR` 织入增量隔离与 Witness 包装壳并生成目标代码。`vouch audit` 分别报告每条性质的目标、范围与可信依赖。

## 文档

- [MVP 架构设计 v4 · Contract-first](docs/mvp-architecture.md) — 当前设计与原型验收条件
- [第四轮评审 · 打通原型落地的五处接口断层](docs/design-r4-review.md) — `via` 观察桥、K0 一阶脱糖、`SirLaw` 归一化与 `SIR`/`VIR` 双层边界
- [第三轮评审 · 从 Spec-First 到 Contract-first](docs/design-r3-review.md) — 回应 R2，附共享规则变异实验
- [第二轮评审 · 接上 Spec-First 与可信小核的断点](docs/design-r2-review.md) — 抽象契约、逻辑准入与证据分层
- [第一轮评审 · 让 Spec 成为第一等开发产物](docs/mvp-architecture-review.md) — 清结算场景、规约探索与语义差异

首轮原型以清结算为例。只有契约时，工具要能找出业务歧义。给定模型后，小核要能对脱糖后的一阶定义独立确认零余额循环债务的裁决。
