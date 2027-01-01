# S2.1 / K2.0 代码评审

对照 [实施计划](s2-k2-part1-implementation-plan.md) 和基线 `21600f8`，评审 [a2f8a35](https://github.com/PseudoPower/vouch/commit/a2f8a355c767acca82aee6af918f89ff4fed2c8e)。

## 修复进展

T63–T72 已修复并加入默认回归，保留 T73 作为正常回退的对照。下文记录评审版本的原始行为。

- **包装与回退**　Rust 生成器为源码局部变量与内部临时变量分配不同的名字。回退与公开入口的 `via` 不同时，发布前要通过两套守卫与状态保持检查，且观察值和各参数的提交标志必须一致。失败时返回 `AdapterOkFailed` 并丢弃暂存状态。
- **前端**　`E0216` 覆盖经过普通调用和闭包的策略环、`specs/` 对 `src/` 或 `verify/` 的反向依赖，以及自身或传递依赖带包装的 witness。当前还拒绝直接声明或从契约继承 `requires` 的 witness，因为候选的待检输出可能不满足其前提。
- **证书和审计**　受保护目标的环境摘要绑定 SIR 策略及依赖，已有受保护目标的证书须重新签发。显式传入 `--cert` 会先检查证书，复核还需 `--proof`。同名 Law 的 checker 使用 `g::checker_soundness::law::ensures_0`，后置条件仍用 `g::checker_soundness::ensures_0`。
- **裁决**　`expect_where` 超出预算返回退出码 3，跳过反例缩减，语料重放同样处理。新增 `DEC_PLAN_003` 覆盖两个付款方清空余额并汇入同一收款方，两种合法候选均需通过三条裁决。
- **成本对照**　运行 `cargo bench --locked -p vouch-rt --bench delta_cost`，比较 10,000 个账户上每批 10 笔转账的快照、读写、比较和提交。独立进程统计 200 批的平均耗时、分配次数和字节数，分配量纳入断言，耗时仅作本机参考。

## 原始评审结论

**评审时建议暂缓验收。** T63–T65 均能签发 `CheckerSoundness` 证书，通过 `audit --no-cache --proof --cert`，并显示 `RuntimeChecked (ProvedChecker)`。实际编译执行生成的 Rust 后，两个包装函数接受违约值，另一个在返回拒绝时发布写入。小核验证的 VCL 命题本身成立，错误发生在把该命题用于运行时保证的环节。

| 级别 | 回归 | 实际结果 |
| --- | --- | --- |
| P0 | T63 | 生成的临时变量遮蔽输入，校验器把输出和自身比较 |
| P0 | T64 | 小核展开原函数，Rust 调用带回退的包装函数，判定结果相反 |
| P0 | T65 | 回退使用另一套 `via`，公开入口返回 `Reject` 并发布写入 |
| P1 | T66 | 回退函数重新调用受保护入口，触发栈溢出 |
| P1 | T67 | 校验器在前提不成立时被调用，除零中止回退 |
| P1 | T68 | `audit --show --cert` 缺少 `--proof` 时忽略旧证书并退出 0 |
| P1 | T69 | 更换 fallback 后仍通过旧证书绑定检查 |
| P1 | T70 | `expect_where` 求值预算耗尽被报告为已证伪，还会缩减反例 |
| P2 | T71 | 同名 Law 与 ensures 的 checker 义务 ID 冲突，阻断证明 |
| P2 | T72 | `specs/` 中的策略可以反向依赖 `src/` |
| 对照 | T73 | 正常签发证书、拒绝错误候选、回退并返回合法值 |

[完整复现代码](../crates/vouch-cli/tests/s2_k2_part1_review.rs) 包含源码、VPF、CLI 调用和独立 Rust 驱动程序。

## P0 · 三条通过证明复核后仍会违约的路径

### T63 · 包装函数覆盖了原始输入

T73 的契约要求 `y == x`，候选 `g` 恒返 0，回退 `fb` 返回输入，校验器 `w(x, y)` 判断 `x == y`。输入 1 时，正常结果为 `Ok(1)`，事件依次为 `CandidateFailed(WitnessRejected)` 和 `FallbackSucceeded`。T63 仅把 `g` 的形参从 `x` 改名为 `__vouch_ret`。此时得到 `Ok(0)` 和 `CandidateAccepted`。

[生成返回值绑定](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-codegen-rust/src/lib.rs#L2125-L2142)时使用固定名字。[生成 witness 实参](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-codegen-rust/src/lib.rs#L2221-L2264)时又按源码名字读取输入。以下两行 Rust 可编译，第二行两次读取的都是返回值。

```rust
let __vouch_ret = g__raw(__vouch_ret);
if w(__vouch_ret, __vouch_ret) {
```

建议在生成 Rust 标识符后统一分配包装函数的临时名，对所有形参、模式绑定和内部变量去重。候选、回退、观察值和写集变量都需要同一规则。用 T73 对照检查改名前后的返回值和事件序列。

### T64 · checker 间接调用了带回退的函数

在 T73 中把 `w(x,y)` 改为调用 `eq(x,y)`。这个辅助函数本身有一套策略。

```vouch
contract inner(x: u64, y: u64) -> bool
    ensures |b| b
pub total fn want_true(x: u64, y: u64, b: bool) -> bool { b }
pub total fn yes(x: u64, y: u64) -> bool implements inner { true }
@verify(witness = want_true, fallback = yes)
pub total fn eq(x: u64, y: u64) -> bool implements inner { x == y }
```

[生成 checker 义务](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-lower/src/lib.rs#L621-L652)时收集 `w` 的传递依赖，[函数降级](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-lower/src/lib.rs#L1635-L1647)只翻译原始函数体。VPF 依次展开 `w` 和 `eq`，证明了 `w(x,y) ⇒ x == y`。而 [VIR 的普通调用](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-vir/src/lower.rs#L1387-L1405)保留了公开入口名。生成的 Rust 在 `eq(1,0)` 返回假时回退到 `yes`，于是 `w(1,0)` 为真，外层 `g_checked(1)` 接受 0。

建议先拒绝校验器及其传递依赖中会切换到另一套运行语义的调用，覆盖回调及校验器自身带 `@verify` 的情形。要支持这类组合，需让证明和运行时对每个被调函数使用相同语义，并把依赖记入审计。

### T65 · 回退返回值违反公开函数的状态保持义务

契约只允许 `Publish(1)`。候选和回退的签名、契约版本、入参映射以及原始返回枚举完全一致，只有 `via` 映射不同。

| 原始状态 | 公开入口 `g` 的解释 | 回退 `fb` 的解释 |
| --- | --- | --- |
| `Ok` | `Publish(x)`，允许发布 | `No`，必须保持原值 |
| `Reject` | `No`，必须保持原值 | `Publish(x)`，允许发布 |

初值 0。候选直接拒绝，未通过 witness。回退把 `x` 写成 1 后返回 `Reject`。观察到 `CandidateFailed(WitnessRejected)` 和 `FallbackSucceeded`。调用方获得 `Ok(Status::Reject)` 且 `x == 1`，同时违反 `g$adapter_ok` 的 `x == old(x)` 和 `g$obs` 对应的契约后置条件。

[前端](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-front/src/sema.rs#L1592-L1610)比较了 `contract_param_map`。[回退代码](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-codegen-rust/src/lib.rs#L1963-L1997)用 `fallback_via` 求观察值和提交标志，直接发布写集并向调用方返回回退的原始状态。建议在发布前对拟返回的状态及写集重验公开入口的 `AdapterOk` 和 `witness(x, obs_g)`。保守做法是在前端拒绝不能确认兼容的映射，比较时还需考虑守卫和各个 `inout` 的保持条件。

## P1 · 运行时失败路径

### T66 · 普通函数调用形成间接回退环

把 T73 的 `fb(x)` 改为返回 `g(x)`。单看 `@verify` 只有 `g → fb` 一条边，[检测回退环](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-front/src/sema.rs#L1654-L1675)时看不到 `fb` 的普通调用。源码、证明复核和代码生成均通过。独立运行生成的 `g_checked(1)` 会重复进入 `g_checked → fb → g → g_with_observer → g_checked`，最终栈溢出，进程收到 `SIGABRT`。

应按包装后的实际调用图检测环，纳入普通调用、witness、回退及其辅助函数，并区分 raw 和包装入口。T66 检查生成前拒绝，避免在测试套件内反复触发进程中止。

### T67 · witness 的调用前提没有保证

将 T73 的 checker 改成下列定义。候选返回 0，恰好是最需要拦截的输出。

```vouch
pub total fn w(x: u64, y: u64) -> bool
    requires y != 0u64
{ y / y == 1u64 && x == y }
```

[前端验签](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-front/src/sema.rs#L1447-L1505)允许带条件的 `total fn`。[生成的调用](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-codegen-rust/src/lib.rs#L2259-L2264)没有验证该条件。`g_checked(1)` 在发出 `CandidateFailed` 前发生除零 panic，合法回退未执行。该例只要求生成 Rust，未宣称证明通过。

建议在无法证明 `P_C(x) ⇒ requires_w(x,y)` 对任意可观察输出成立时拒绝策略，或将前提检查作为运行期拒绝的一部分，并同步更新静态义务。不能预先假设待检结果满足契约。

## P1 · 证书与裁决

### T68 · 只有 `--show` 时忽略了显式传入的证书

用父提交 `21600f8` 的 CLI 为 `settle_model::conservation` 签发真实的 `vcl-k1-v2` 证书。同一个文件在当前提交上的表现如下。

| `audit --no-cache` 选项 | 退出码 | 结果 |
| --- | --- | --- |
| `--proof … --cert old.vcert` | 4 | 明确拒绝旧版本并提示重签 |
| `--show settle_model --cert old.vcert` | 0 | `verified_cert_file` 为空，未核验证书 |

[证书读取](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-cli/src/lib.rs#L3100-L3118)位于 [存在 proof 的条件分支](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-cli/src/lib.rs#L3049)内。这里没有把旧证明升级为已证明，但依赖退出码的调用方会收到成功信号，违反计划 §2 和 T60。应在选择证明入口前读取并检查显式证书的版本。如后续验证需要 VPF，应明确诊断缺少证明文件。

### T69 · 更换回退策略可以复用旧证书

先用计划中的 `checker_soundness.vpf` 签发 `plan_buggy_overdraft` 的证书。只将注解中的 `fallback = plan_canonical` 换为 `fallback = plan_alt`。原 VPF 和原证书通过 `audit --no-cache --show plan_buggy_overdraft --proof … --cert …`，退出 0，显示新 fallback 下的 `RuntimeChecked (ProvedChecker)`。T69 用两个同签名的标量回退复现同一问题。

[SIR 摘要](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-sir/src/lib.rs#L1328-L1356)已纳入策略，但 [证书绑定](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-proof/src/lib.rs#L368-L412)检查的 VCL 目标、环境和义务没有记录这次选择。改变 fallback 本身不推翻 checker 定理，但计划 §3.2.1 明确要求策略变更使旧证书失效。建议在签发和复核时绑定策略及其依赖的语义摘要，并保留无关源码格式变化可复用的测试。

### T70 · 未完成的 `expect_where` 被缩减成反例

输入为 1，恒等候选返回 1。裁决为 `|y| y == 1u64 && [1,2,3,4,5,6,7,8,9,10].sum() == 55`。

| 命令 | `--fuel 10` | `--fuel 100` |
| --- | --- | --- |
| `check` | 退出 1，`DecisionMismatch` | 退出 0 |
| `falsify` | 退出 1，标记 `ExhaustiveMinimalInOrder` | 退出 0 |

低预算下 `check --kernel` 退出 3，JSON 中却仍带有 `DecisionMismatch`。[判定入口](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-explore/src/lib.rs#L3094-L3126)和[缩减](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-explore/src/shrink.rs#L1142-L1170)、[重放](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-explore/src/shrink.rs#L1739-L1768)均用 `matches!(…, Ok(Bool(true)))` 合并了谓词不成立与求值未完成。建议单独传播 `BudgetExhausted`，退出 3，清除失败记录并跳过缩减。保留谓词正常返回假的反例测试。

## P2 · 义务命名和模块依赖

### T71 · 两条 checker 义务使用同一 ID

给 T73 添加 `law ensures_0(x: u64) for c { c(x) == 0u64 }`。第一条 [ensures 义务](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-lower/src/lib.rs#L1937-L1947)与[同名 Law 义务](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-lower/src/lib.rs#L2082-L2092)都称为 `checker_soundness:c/ensures_0@g`。审计输出两个相同 ID，`prove` 因 `duplicate ProofObligation` 退出 2。小核正确地拒绝了歧义。建议在 checker 义务的结构化 ID、显示名和 VPF 绑定键中保留来源种类，或在前端诊断保留名冲突。

### T72 · 策略引用未检查文件依赖方向

把契约和受保护函数放在 `specs/contract.vch`，把 `w` 和 `fb` 放在 `src/deps.vch`。跨文件依赖仅来自注解，`codegen` 和 `audit` 都退出 0。[前端入口](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-front/src/lib.rs#L21-L39)将所有文件一起传给类型检查，[策略解析](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-front/src/sema.rs#L1430-L1439)直接查全局函数表。建议按计划 §3.2.1 第 5 条，在解析策略时结合源文件归属检查两条引用，并将诊断定位到引用处。

## 验收与复现

- 在评审提交上，原工作区 225 项测试通过。加入本轮测试后，默认运行 226 项通过、0 项失败、10 项忽略。格式与 Clippy 检查通过。
- `plan_canonical` 和 `plan_alt` 均通过两条 DEC 的 `check --kernel`。透支候选的 `check --kernel` 和 `falsify` 均在 `DEC_PLAN_001` 报错。清结算守恒和 plan checker 的证书均能重新签发并通过无缓存复核。
- [T51 规模测试](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-rt/src/delta.rs#L806-L884)覆盖触碰键数和克隆次数。[集成测试](https://github.com/PseudoPower/vouch/blob/a2f8a355c767acca82aee6af918f89ff4fed2c8e/crates/vouch-cli/tests/s2_k2_part1_matrix.rs#L70-L139)校验读写结果。尚缺计划 §3.3 要求的增量路径与整表克隆的耗时和分配量对照。示例包含 `DEC_PLAN_001/002`，未包含 §3.4 列出的 `DEC_PLAN_003`。

在评审提交 `dc9b7fa` 上，最后一条命令预期报告 1 项通过、10 项失败。修复后默认执行全部 11 项。

```sh
cargo fmt --all -- --check
cargo clippy --locked --workspace --all-targets -- -D warnings
cargo test --locked --workspace
cargo test --locked -p vouch-cli --test s2_k2_part1_review -- --include-ignored
```
