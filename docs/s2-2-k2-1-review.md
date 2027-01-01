# S2.2 / K2.1 落地评审（Alethe 2.0 重建）

评审时间：2026-12-31 21:22 PT 起。原始评审只读核对 `dc03f4c`；随后按发现做了修复，修复记录见文末第 9 节。

对照基线：上次进度评审时 `main` 为 `18b5ddc`，当时 S2.2/K2.1 尚未开始。本次先 `git fetch origin main`，再在 `dc03f4c` 上核对。

## 1. 结论

**Stage 2（S2.2 + K2.1）已经落到 `main`。** HEAD 为 `dc03f4c2c83bdf55db094503385d8945f2a416ad`（2026-12-31 21:17 PT），提交说明为 `feat(k2.1/s2.2): add Alethe 2.0 proof reconstruction crate and CLI integration`。父提交就是上次评审的 `18b5ddc`。GitHub 上仍只有 `main` 这一条分支，没有 open PR。

对照 `docs/s2-k2-part2-implementation-plan.md`、更新后的 `README.md`，以及架构 v5 里“逐片段支持 Alethe 重建、破坏证书必须被拒绝”的 S2 要求：计划中的 crate、内核原语、CLI、离线样例和 T74–T83 都在。本次复跑 fmt / clippy / 全工作区测试，以及计划中的 prove/audit 命令，均通过。未发现可签发伪证书的 P0，也未发现必须先修才能承认本阶段落地的 P1。

仍未完成的是 Stage 3（`Checked<T, P>`）、联合验收，以及清结算守恒以外的全称证明。Alethe 路径目前只覆盖 QF 片段；含 `Match` / `fold_until` 的守恒义务会 fail-closed 记为 `Unknown`。

## 2. 自 `18b5ddc` 以来实际落地的内容

`18b5ddc..dc03f4c` 只有 1 个提交，21 个文件，`+14081 / -250`。

| 类别 | 落地内容 |
| --- | --- |
| 新 crate | `crates/vouch-alethe`：解析、项翻译、Core + QF_UF + QF_LIA 重建、SMT-LIB2 导出、可选 `cvc5` 驱动 |
| 小核 | `vouch-kernel` 新增 `NotIntro` / `ByContradiction` / `IntAntisym`；`check_proof_against_obligations_with_source`；`Cut` 链改为迭代剥离。`VCL_VERSION` 仍为 `vcl-k2-v1` |
| 证书绑定 | `vouch-proof::verify_universal_cert_binding_with_source`，按 `proof_source` 区分 `.vpf` 与 `.alethe` |
| CLI | `prove` / `audit` 支持 `--alethe` `--target` `--obligation` `--solver cvc5` `--emit-smt2` `--emit-alethe` |
| 文档 | 新增 `docs/s2-k2-part2-implementation-plan.md`；README 改为 12-crate，并写明 S2.2/K2.1 已完成 |
| 样例 | `examples/abs/proofs/abs_nonneg.alethe`、`examples/plan/proofs/checker_soundness.alethe` |
| 测试 | `crates/vouch-alethe/tests/alethe_reconstructor.rs`（19）、`crates/vouch-cli/tests/s2_k2_part2_alethe_matrix.rs`（T74–T83，10）、kernel 单测 `k2_1_classical_nd_and_int_antisym_rules`（1） |

既有测试文件未被改写。`sir-s2-v0`、`vir-s2-v0` 未变。工作区从 11 crate 变为 12 crate。`vouch-kernel` 仍只依赖 `num-bigint` / `num-traits` / `serde` / `sha2`，没有向上依赖 `vouch-alethe` 或外部求解器。

`docs/mvp-architecture.md` 与 `docs/s2-k2-part1-implementation-plan.md` 本提交未改。前者仍把 Alethe 写成 S2 目标能力，开头仍写“命令、证书与示例账本尚未实现”；后者仍把 Stage 2 标成后续。这是文档滞后，不是功能缺失。

## 3. 与计划、README、架构的对照

### 3.1 计划红线

| 红线 | 实测 |
| --- | --- |
| `vouch-alethe` 与 `cvc5` 不进入 `trusted_dependencies` | `prove` / `audit` 的 JSON 与文本账本只列 `vouch-kernel (vcl-k2-v1)`、frontend/SIR、`vouch-lower` |
| `trust` / `hole` / `all_simplify` / 未知规则 → `Unknown`（退出码 3），不签发证书 | T77 通过；死代码里的 `trust` 也会在重建前被预扫描拒绝 |
| 篡改结论、删前提、改 Farkas 系数、偷带 `(assume ...)` → 退出码 2 | T78–T80 通过 |
| 跨义务复用、改 `fallback`、`.vpf`/`.alethe` 证书混用 → 退出码 4 | T81 通过 |
| 干净检出不依赖外部求解器 | 离线 `.alethe` 样例可独立签发并重验；本机无 `cvc5` 时 `--solver cvc5` 退出码 3，且不写证书 |
| 保持 `vcl-k2-v1`，旧 `vcl-k1-*` 仍拒绝 | S2.1 的 `.vpf` 守恒证明与 checker 证明本次重签、无缓存审计均退出 0；版本字符串未升 |

### 3.2 计划交付物

- 内核三条古典/整数原语已实现，并由 kernel 单测覆盖正向与 `ByContradiction` 非荒谬负向。
- 子句按负蕴含链编码；`la_generic` 要求 `:args` 个数与字面量一致，有理系数按 LCM 通分后交给 `LinearArith`，缺系数直接拒绝。
- `(assume ...)` 只接受义务前件、否定结论、`anchor` 局部假设，或无前提已准入定义展开（走 `DefUnfold`）。
- 计划中的跨 crate 接口均存在：`parse_alethe`、`reconstruct_for_obligation`、`prove_alethe_obligation`、`emit_obligation_smt2`、`run_cvc5_alethe`。
- README 已改口承认 S2.2/K2.1，并补了 abs/plan 的 Alethe 命令。Stage 3 仍写明留待后续。

### 3.3 架构 v5

架构 §5.3 要求：外部求解器可生成 Alethe，由不受信重建器转成 VCL 步骤；第三方检查器单独通过不能签发证书；未实现规则保留 `Unknown`。当前实现符合这条信任边界。§8 的 S2 行要求“逐片段支持 Alethe 重建，破坏证书必须被拒绝”。本阶段交付的是 Core + QF_UF + QF_LIA 这一段，不是全部 VCL。架构还写明守恒证明需要列表折叠、单笔相消、有限 Map 求和交换等引理；这些仍走原有 `.vpf`，Alethe 导出对守恒义务因 `Match` 直接 `Unknown`。

架构文档本身没有更新到“S2.2 已落地”。

## 4. 复跑结果

环境：默认工具链仍是 Rust 1.83.0，无法编译 `edition = "2024"`。本次使用临时安装的 stable **1.101.0**。仓库仍无 `rust-toolchain.toml`，无 GitHub Actions。

| 命令 | 结果 |
| --- | --- |
| `cargo fmt --all -- --check` | 通过 |
| `cargo clippy --locked --workspace --all-targets -- -D warnings` | 通过 |
| `cargo test --locked --workspace` | **267 通过，0 失败，0 忽略**（上次 237；新增 19+10+1=30） |
| 计划中的 abs Alethe `prove` + `audit --no-cache` | 退出 0；证书 `vcl-k2-v1`，`proof_source = "alethe-reconstructed"`；`ensures_1` 仍为 `UnprovedUniversalObligation` |
| 计划中的 plan Alethe `prove` + `audit --no-cache` | 退出 0；`RuntimeChecked (ProvedChecker)`；候选自身 `ensures_0` 仍未证；`DEC_PLAN_001` 仍 Failed |
| S2.1 清结算守恒与 plan `.vpf` 证明/审计 | 退出 0，无回归 |
| `--emit-smt2`（abs） | 写出括号平衡的 `QF_UFLIA` 脚本 |
| `--solver cvc5`（本机无二进制 / 故意给不存在路径） | 退出 3，`Unknown`，不写证书 |
| 清结算 `conservation` 走 `--emit-smt2 --solver cvc5` | 退出 3：`VCL term variant 'Match' is outside the QF_UF/QF_LIA SMT-LIB2 export fragment` |

本机未安装 `cvc5`，因此没有跑通“实时求解 → 导出 Alethe → 重建 → 小核复核”的正向路径。计划把这条标成可选通道。

## 5. 发现

未发现 P0 / P1。下面按严重级别列出仍应记账的问题。

### P2 · 架构文档与阶段计划未同步

`docs/mvp-architecture.md` 开头仍写仓库是 Pre-MVP、“命令、证书与示例账本尚未实现”；§8 仍把 Alethe 重建写成 S2 待做能力。`docs/s2-k2-part1-implementation-plan.md` 仍把 Stage 2 标成后续。读者若只看这两份文档，会以为 S2.2 还没开始。README 与 part2 计划已经改口。

### P2 · 实时 `cvc5` 正向路径本次无法验收

计划 §1.2 把 `--solver cvc5` 列为可选实时通道。本环境没有 `cvc5`，只验证了缺失二进制时的 fail-closed。求解器若产出含未支持规则的证明，按预扫描应落到 `Unknown`；这条正向/半正向路径没有在本机跑过。

### P2 · Alethe / SMT 片段到不了清结算守恒

`settle_model::conservation` 的 VCL 目标含 `Match`（以及实现里的 `fold_until`）。`--emit-smt2` 对该义务返回 `Unknown`（退出码 3），不会降级签发证书。这与 fail-closed 一致，也与架构“守恒需要额外引理”一致。但它意味着 S2.2 目前能端到端演示的是 `abs` 非负和 `plan` 的恒等 checker，而不是清结算主性质。`empty_batch` / `swap_neighbors` / `split_two` 在 `.vpf` 审计里仍是 `UnprovedUniversalObligation`。

### P2 · 工程基线仍缺工具链钉扎与 CI

与上次评审相同：默认 Rust 1.83 无法编译；没有 `rust-toolchain.toml`；没有 CI。本次是临时安装 1.101.0 才跑通。这不是 S2.2 引入的回归，但会继续挡住干净机器上的默认复现。

### P3 · CLI `--help` 仍自称 S0/K0

`crates/vouch-cli/src/lib.rs` 的 `about` 仍是 `Vouch S0/K0 Contract-first prototype verifier`。功能已到 K2.1，帮助文本未改。上次评审已记录，本提交未修。

### P3 · 版本号仍是 `vcl-k2-v1`

计划明确要求本阶段不升 `VCL_VERSION`。新增规则使用新的证明编码标签 28/29/30，旧 `.vpf` 证书本次仍能重验。副作用是：只看证书版本无法区分 K2.0 与 K2.1 小核。旧二进制遇到含 `NotIntro` 的新证明会解码失败，而不是靠版本字符串提前拒绝。当前证书文件本身不携带完整证明脚本，`audit` 仍要重放 `.vpf` 或 `.alethe`。

### P3 · 不受信重建器里仍有内部 `expect` / `unwrap` / `unreachable!`

`crates/vouch-alethe/src/terms.rs` 等处对“scope 必存在 / 已准入定义必能取回”使用 `expect`。T82 覆盖的畸形输入本次都干净返回退出码 2。这些断言针对的是内部不变式，不是 Alethe 文本本身；若不变式被打破，CLI 仍可能 panic。计划要求畸形输入零 panic，默认矩阵已覆盖，但生产路径没有把这些断言全部改成结构化错误。

### 观察（不单列为缺陷）

- `plan_witness` 的定义就是 `executes_to`，Alethe 证明与原 `.vpf` 一样，是定义展开后的恒等可靠性，不是对透支候选本身的全称 `ensures` 证明。审计仍把候选 `ensures_0` 标成未证，并把 `DEC_PLAN_001` 标成 Failed。这与 S2.1 设计一致。
- `abs_ok` 的 Alethe 证书只覆盖 `ensures_0`；`ensures_1` 在同一次 `audit --alethe` 中保持未证。账本没有把单条义务证书提升成整个函数已证。
- SMT 导出把无法进入 QF 片段的定义抽象成未解释函数。这会让求解更难成功，证书仍必须经小核对原义务复核。本次守恒义务在导出阶段就被拒绝，没有走到这条抽象。

## 6. 回归与 fail-closed

- 既有 S0/S1/S2.1 矩阵（含 T63–T73）全绿，测试文件无改写。
- 旧 `vcl-k2-v1` `.vpf` 路径仍签发 `proof_source` 缺省/`vpf` 证书；Alethe 证书不能拿去配 `--proof` 重放，反之亦然（T81）。
- 不支持规则、缺求解器、非 QF 义务：退出码 3，零证书。
- 篡改与偷渡假设：退出码 2，零证书。
- 策略或证明来源不一致：退出码 4。

未看到 S2.1 Witness 包装壳、`RuntimeChecked` 分级或旧证书拒绝行为被这次提交改坏。

## 7. 仍未做

- S2.3 / K2.2：跨函数 `Checked<T, P>`
- 联合验收：`vouch.toml` 门槛、`vouch clarify`、WASM、`refine` / `mutate`、资源界证明
- 清结算除守恒外的全称证明；Alethe 尚未覆盖 `Match` / 折叠 / 有限 Map 归纳
- 架构文档与 CLI 帮助文本同步

## 8. 评审边界

本次核对了提交范围、计划矩阵、信任边界、证书字段、默认测试和计划命令，并额外抽查了缺求解器、错误目标、守恒义务导出。没有对 6000+ 行重建器做逐规则手工证明。原始评审时本机未安装 `cvc5`。证书是否成立，最终仍取决于 `vouch-kernel` 对重建后 `ProofStep` 的复核，以及 frontend / SIR / lowering 的既有信任假设。

## 9. 修复记录

针对第 5 节发现，在 `dc03f4c` 之上做了如下处理。

### 已修复

- **P2 文档滞后**：`docs/mvp-architecture.md` 开头与 §8 已改到 S2.2/K2.1 落地状态；`docs/s2-k2-part1-implementation-plan.md` 将 Stage 2 标为已落地，Stage 3 仍为后续。本文件已加入仓库 `docs/s2-2-k2-1-review.md`。
- **P2 实时 `cvc5`**：安装 cvc5 1.5.0 后复跑计划中的 abs / plan `--solver cvc5`。原始实现把 cvc5 输出解析失败并返回退出码 2：`unsat` 后的外包列表、`--dump-proofs` 与脚本内 `(get-proof)` 导致的重复证明、anchor 的 `(:= (x Int) x)`，以及 subproof 的 `:discharge`。解析器现接受这些输出并只取第一份完整证明。随后重建在预扫描阶段 fail-closed：abs 因 `hole`、plan 因 `ho_cong` 返回 `Unknown`（退出码 3），不签发证书。要把 cvc5 1.5.0 的 live 证明重建成功，需要支持 lambda / `bind` / `ho_cong` / `hole` 或 `poly_simp` 等规则，超出本阶段 Core + QF_UF + QF_LIA 范围，因此没有为此扩展证明系统。
- **P2 工具链与 CI**：新增 `rust-toolchain.toml`（钉扎 1.101.0，含 rustfmt/clippy）与 `.github/workflows/ci.yml`（fmt、clippy `-D warnings`、`cargo test --locked --workspace`）。
- **P3 CLI `--help`**：`about` 不再自称 S0/K0。
- **P3 重建器 panic**：解析器、项翻译与重建器中可由 CLI / 畸形 Alethe 输入到达的 `expect` / `unwrap` / `unreachable!` 已改为结构化错误。

### 保持原样并记账

- **P2 守恒义务 `Match` / `fold_until` 导出 `Unknown`**：义务目标本身含 `Match`，超出 QF_UF/QF_LIA SMT 导出片段。正确编码需要归纳/折叠引理，不是小修补。继续 fail-closed，不签发证书。清结算守恒仍走既有 `.vpf`。
- **P3 `VCL_VERSION` 仍为 `vcl-k2-v1`**：计划明确要求本阶段不升版本。兼容性说明：证书版本字符串不能区分 K2.0 与 K2.1 小核；旧二进制遇到含 `NotIntro` / `ByContradiction` / `IntAntisym` 的新证明会在解码阶段失败。当前 `.vcert` 不携带完整证明脚本，`audit` 仍重放 `.vpf` 或 `.alethe`。未发现必须升版本的缺陷，故不提升。
