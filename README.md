# Vouch

> **A lightweight, Spec-First verified core language (`.vch`) with Mutable Value Semantics, a Spec-Annotated IR narrow waist, and three synergistic correctness engines.**

Vouch 是一门面向工程落地的轻量化高保证核心模块语言。它的第一性原则是**先钉死规约，再按性质分级背书（Spec-First & Graded Assurance）**：在 AI 写出第一行生产实现之前，先帮助人类暴露需求歧义并固化业务裁决；在实现落地之后，按具体业务性质组合静态证明、运行时 Witness 校验与有界/随机证伪，生成诚实透明的信任账本。

## 核心设计理念

- **Spec 作为第一等开发产物（`.vch`）**：源码与 Spec 共用同一门语言（Spec 为其 `pure` 子集），支持渐进维护三类规约资产——**人类业务裁决（`specs/decisions/DEC-*`）**、**独立业务性质（`*_laws.vch`）**与**可执行参考模型（`specs/*.vch`）**。
- **无实现阶段的规约探索与语义变更审查**：通过确定性原语 `vouch probe`（单规约歧义与无解探针）与 `vouch diff --semantic`（双版本行为差异搜索与翻转裁决追踪），在写代码和改需求前先对齐业务语义。
- **程序逻辑与证明物理分离**：采用 **可变值语义（Mutable Value Semantics, MVS）** 替代复杂借用检查与分离逻辑；源码在 `src/`、规约在 `specs/`、全分支 Witness Checker 与静态证明答卷（`.vpf`）隔离在 `verify/`。
- **窄腰 IR 驱动三引擎联动（`.vsir`）**：
  - **矛（Falsifier）**：基于同一份 SIR 运行裁决重放、有界枚举、覆盖引导 Fuzz、有界符号执行与结构化 Shrinking，并支撑“盾喂矛”局部反例定向诊断。
  - **护甲（Certifying Witness Runtime）**：用极简且已静态证明的**全分支 Checker**（覆盖成功与拒绝分支）零信任校验复杂实现，严格遵循“未验不提交”与安全 `fallback`。
  - **盾（Minimal-Kernel Static Prover）**：生产者（SMT / AI Agent）与裁判（独立极小 Kernel）彻底分离，支持 `--no-cache` 全量重验与脱糖命题打印。
- **按性质组织的诚实信任账本**：按 `(目标, 性质)` 独立报告 `Proved` / `RuntimeChecked` / `BoundedVerified` / `Tested` / `Falsified` / `Unknown` 六种正交证据与边界假设，不把多项性质粗暴压缩为单一评级。

## 目录结构

```text
vouch/
├── README.md
└── docs/
    ├── mvp-architecture.md          # Vouch MVP 架构设计文档（v2，已吸收 Spec-First 评审）
    ├── mvp-architecture-review.md   # 以清结算为例的 Spec 优先设计评审
    └── design-r2-review.md          # 第二轮评审：Spec-First 与可信小核的断点
```

## 文档

- [MVP 架构设计文档（v2）](docs/mvp-architecture.md)
- [MVP 架构评审 · 让 Spec 成为第一等开发产物](docs/mvp-architecture-review.md)
- [设计第二轮评审 · 接上 Spec-First 与可信小核的断点](docs/design-r2-review.md)

## 当前状态

**Design v2 / Pre-MVP** — 已完成架构设计 v2 修订，下一步将进入 **Milestone 0（Spec Explorer 垂直打穿）**，优先跑通清结算 5 步端到端规约探索与语义 Diff 演示。
