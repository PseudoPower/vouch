# Vouch

> **A lightweight, engineering-oriented verified core language (`.vch`) with Mutable Value Semantics, a Spec-Annotated IR narrow waist, and three synergistic correctness engines.**

Vouch 是一门面向工程落地的轻量化高保证核心模块语言。它的第一性原则是**分级背书（Graded Assurance）**：静态数学证明只是保证正确性的手段之一，最小反例搜索（证伪）和运行时 Witness 校验同样是语言的一等公民。

## 核心设计理念

- **同源可执行规约（`.vch`）**：源码与 Spec 共用同一门语言（Spec 为其 `pure` 子集），人类 Reviewer 零额外语法门槛，且 Spec 天生可执行。
- **程序逻辑与证明物理分离**：采用 **可变值语义（Mutable Value Semantics, MVS）** 替代复杂的借用检查与分离逻辑；源码在 `src/`、规约在 `specs/`、静态证明答卷（`.vpf`）和反例回归集隔离在 `verify/`。
- **窄腰 IR 驱动三引擎联动（`.vsir`）**：
  - **矛（Falsifier）**：基于同一套 Spec 自动运行 Corpus 回归、类型引导 Fuzz、有界符号执行与结构化 Shrinking，秒级输出最小反例。
  - **护甲（Certifying Witness Runtime）**：用极简已静态证明的 Checker 在运行期零信任校验复杂高性能实现吐出的 Witness，验不过自动切入声明好的安全 `fallback`。
  - **盾（Minimal-Kernel Static Prover）**：生产者（SMT / AI Agent）与裁判（独立极小 Kernel）彻底分离，支持 `--no-cache` 独立重验与脱糖命题打印。
- **引擎协同闭环**：支持“矛喂盾（先证伪再证真）”、“盾喂矛（卡住的证明子目标自动定向搜索最小局部反例并诊断分流）”以及“Spec 体检（空真检测与契约过松探针）”。

## 目录结构

```text
vouch/
├── README.md
└── docs/
    ├── mvp-architecture.md          # Vouch MVP 完整架构设计文档
    └── mvp-architecture-review.md   # 以清结算为例的 Spec 优先设计评审
```

## 文档

- [MVP 架构设计文档](docs/mvp-architecture.md)
- [MVP 架构评审 · 让 Spec 成为第一等开发产物](docs/mvp-architecture-review.md)

## 当前状态

**Design / Pre-MVP** — 当前仓库包含 MVP 架构设计与演进路线，下一步将进入 Phase 1（语言前端与 `Vouch SIR` 原型实现）。
