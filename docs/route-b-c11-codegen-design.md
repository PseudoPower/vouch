# Vouch Route B v0 / v1 工程设计 · 零堆分配 ISO C11 生产代码生成

> 本文档定义 **Vouch Route B**（`vouch codegen --target c`）的完整架构、ABI 契约、VIR 降级规则、严格告警卫生与验收测试矩阵，覆盖 **v0（纯值零堆基线）** 与 **v1（Checked `Int`/`i64`、只读 `List<T>` 切片与有界循环、固定值 `inout`）**，作为 `vouch-vir`、`vouch-codegen-c` 与 `vouch-cli` 的直接实现规范。
>
> 关联基线：[架构 v5](mvp-architecture.md)（§4.1、§7.3、§8）、[S2.3/K2.2 `Checked<T, P>` 计划](s2-k2-part3-implementation-plan.md)、既有 Route A 零堆 C11 Oracle 导出（`vouch-c11-abi-v1`，`crates/vouch-codegen-c`）。

---

## 1. 目标、非目标与分阶段路线图（v0 / v1 / v2）

Vouch 面向嵌入式 C11 项目的两条互补路线共享同一套零堆数据布局契约 **`vouch-c11-abi-v1`**：

- **Route A（已落地，`vouch export-c`）**：从 `SIR` 导出静态 `const` 测试向量与深度结构相等辅助函数，用于对拍**手写 C11 实现**。
- **Route B（本文档，`vouch codegen --target c`）**：从经过小核门禁验证的 `VIR` 直接生成**确定性、零堆分配、自包含的 ISO C11 生产头文件**，使嵌入式系统可以直接调用经 Vouch 形式化验证的纯逻辑微核，无需手写等价 C 实现。

### 1.1 Route B v0 核心目标

1. **首个真实生产客户闭环**：零修改、零告警编译并运行 CartOS 的 `ui_dirty.vch`（`cartos/verify/ui_dirty/specs/ui_dirty.vch`，共 22 个 `pub total fn`，涵盖 `Size`、`Rect`、`DirtySet`、`BestPick`、`Option<Rect>`、Checked `u64` 算术、嵌套 `if`/`else if`/`match` 与结构体深等 `==`）。
2. **与 Route A 二进制/源码级无缝互操作**：同一 `--prefix` 下，Route B 生成的生产头文件与 Route A 生成的多个 `export-c` 向量头文件可在同一 `.c` 编译单元内以**任意 `#include` 顺序**共存，共享完全一致的 `vouch-c11-abi-v1` 类型定义与 `_eq_` 辅助函数，无需任何胶水转换层。
3. **零堆分配、零外部运行时依赖**：仅依赖标准 C11 头文件 `<stdbool.h>`、`<stddef.h>`、`<stdint.h>` 及（默认陷阱路径下的）`<stdlib.h>`；严禁 `malloc`/`free`、变长数组（VLA）或任何 GNU/Clang 扩展。
4. **语义忠实与 fail-closed**：
   - `CheckedU64` 算术永不静默回绕或除零未定义行为，越界必经可覆写宏 `VOUCH_C11_TRAP()` 触发陷阱；
   - 继承 `vouch codegen` 既有的小核静态 `Checked::from_proved` 证明门禁（未证明时退出码 `2`，且不落盘）；
   - 任何超出 v0 支持子集的 `VIR` 类型、参数模式、语句、表达式、模式或 `@verify` 包装壳均在代码生成前 **fail-closed 拒绝**，绝不静默丢弃或降级。
5. **严苛嵌入式编译器告警清零**：在 `clang -std=c11 -Wall -Wextra -Werror -Wshadow -Wconversion -Wpedantic` 与 `gcc -std=c11 -Wall -Wextra -Werror -Wshadow -Wconversion` 下零告警通过，并满足 CartOS / ESP32 任务的 `-Wframe-larger-than=512` 栈帧约束。

### 1.2 明确的非目标（v0 边界）

- 不支持任意精度整数 `BigInt`（`Int`）、`CheckedI64`（`i64`）、`CheckedI128`（`i128`）。
- 不支持 `List<T>`、`Map<K, V>` 及其全部 `VirContainerOp`、闭包（`map`/`filter`/`fold`/`map_values`）与 `for` 循环。
- 不支持 `inout` 可变参数（`InOutMut`、`DeltaMapMut`、`CowStageMut`）与 `@verify(witness = ..., fallback = ...)` 运行期隔离包装壳。
- 不生成独立 `.c` 编译单元或构建系统脚本（v0 仅输出单一自包含 `static inline` `.h` 头文件）。
- 不承诺替代静态栈深度证明（`resource_bound` 在 `audit` 中仍显式披露为 `Unknown`）。

### 1.3 分阶段路线图

| 阶段 | 能力范围 | 典型目标场景 |
| --- | --- | --- |
| **v0（已落地，字节级冻结）** | 零堆纯值 ISO C11 生产代码生成：`Unit`、`bool`、`u64`（`CheckedU64`）、`Tuple`、`Option`、`Struct`、`Enum`、`Checked<T, P>`；`ByVal` + `ByRef`（`const T *`）；无循环/无容器/无 `@verify`；单头文件 `static inline`；与 Route A `vouch-c11-abi-v1` 全量互操作 | CartOS `ui_dirty.vch`、纯值状态机、协议解析/裁剪/校验微核 |
| **v1（已落地，见 §7）** | Checked 有符号 64 位整数（`Int` / `BigInt` 与 `CheckedI64` 统一按值降级为 `<prefix>_int_t` = `int64_t` + 防溢出/除零/`INT64_MIN` 陷阱 + 显式有限位宽信任边界披露）；只读 `List<T>` 切片视图（复用 `vouch-c11-abi-v1` 的 `{ const T *data; size_t len; }` + 空列表字面量 `[]` + `len`/`is_empty`/`get`/`contains`/`sum`）；有界 `for` 循环（含 `forall`/`exists` 量词、`break`/`continue`、嵌套循环与 `len > 0 && data == NULL` 陷阱防御）；固定值 `inout`（`InOutMut -> T *` + 嵌套转发与局部 `let mut` 转发 + 别名快照保护）。纯 v0 模块保持 100% 字节一致 | CartOS `ui_layout` Flex 1D、`ui_focus`、`examples/abs/strict.vch`、`examples/checked/v1.vch` 只读切片与 `Checked<List<Int>, is_sorted>` |
| **v2（后续）** | 固定容量有界容器（`BoundedList` / `BoundedMap` 静态容量缓冲、可变 `inout List`/`Map`）与零堆 `@verify(witness = ..., fallback = ...)` 运行期隔离包装壳（基于栈上或调用方暂存槽位的回滚与提交） | 带运行期 Witness 校验壳的嵌入式关键路径、`cart_mem` 槽位表 |

---

## 2. CLI 与 Crate 公共 API 设计

### 2.1 CLI 接口（`vouch-cli`）

扩展 `crates/vouch-cli/src/lib.rs` 中既有的 `CodegenTarget` 与 `Command::Codegen`：

```rust
#[derive(Debug, Clone, Copy, PartialEq, Eq, ValueEnum)]
pub enum CodegenTarget {
    Rust,
    Wasm,
    C,
}
```

命令形式：

```sh
vouch codegen <files...> \
  --target c \
  [--prefix <PREFIX>] \
  [--proof <file.vpf>...] \
  [--alethe <file.alethe>... --proof-target <fn>... --obligation <sel>...] \
  [--fuel <N>] \
  [-o <out.h>]
```

**参数规则与 fail-closed 约束**：

1. **`--prefix <PREFIX>`**：
   - 仅 `--target c` 允许传入；若在 `--target rust` 或 `--target wasm` 时指定 `--prefix`，`exec_codegen` 立即以 `DiagCode::E0001IoOrCli`（退出码 `2`）拒绝。
   - 省略时默认值为 `"vouch"`（与 `vouch export-c` 默认值保持一致）。
   - 复用 `vouch_codegen_c::validate_prefix(&prefix)` 在编译与代码生成前校验：必须匹配 `[a-zA-Z_][a-zA-Z0-9_]*`，拒绝空串、非 ASCII 标识符字符、ISO C11 关键字及 `bool`/`true`/`false`/`NULL`，以及 ISO C11 §7.1.3 保留前缀 `__*` 与 `_[A-Z]*`。校验失败返回 `DiagCode::E0001IoOrCli`（退出码 `2`）。
   - 注：虽然 `validate_prefix` 允许以单下划线加小写字母开头（兼容既有 Route A 行为），但在文档与提示中建议生产前缀以 ASCII 字母开头（如 `ui_dirty`、`cart_mem`），以完全避开 ISO C11 §7.1.3 文件作用域单下划线保留域。
2. **输出位置 `-o <out.h>`**：
   - 指定 `-o <path>` 时，仅在全部小核门禁与 Route B 代码生成成功后才创建父目录并写入文件；任何错误均**不创建、不覆盖**目标文件。
   - 省略 `-o` 时，文本模式将生成的 C11 头文件直接输出至 `stdout`；JSON 模式在 `source` 字段返回头文件字符串（与 `--target rust`/`wasm` 一致）。
3. **静态 `Checked::from_proved` 门禁（不可绕过）**：
   - `exec_codegen` 既有流程在调用 `vouch_vir::lower_sir_to_vir` **之前**，已强制对模块中每一个含 `Checked::from_proved` 的函数运行小核验证（自动 `PathFacts`、`.vpf` 或 `.alethe`）。
   - `--target c` 位于该门禁之后，因此任何未证 `Checked::from_proved` 均以 `E0301KernelAdmission`（退出码 `2`）阻断，绝不生成 C11 代码。
4. **JSON 与文本输出摘要**：
   - JSON 模式沿用既有 `codegen` 字段，并在 `target == "c"` 时额外附带 `abi_version`（`"vouch-c11-abi-v1"`）、`prefix` 与 `non_abi_items`（成功时为空数组 `[]`）。
   - 文本模式（指定 `-o` 时）输出：
     `codegen c => <out.h> (abi=vouch-c11-abi-v1, vir=vir-s2-v1, digest=<12hex>, prefix=<p>, functions=...)`

### 2.2 `vouch-vir` 多后端边界扩展（`VirBackendTarget::C11`）

在 `crates/vouch-vir/src/ir.rs` 中将 `VirBackendTarget` 扩展为四目标，明确区分 Route A（Oracle 向量）与 Route B（生产 C11）：

```rust
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
pub enum VirBackendTarget {
    Rust,
    Wasm,
    C11Oracle,
    C11,
}
```

`check_backend_boundary(module, VirBackendTarget::C11)` 的确定性输出规则：

1. **`execution_dependencies`**：
   - `format!("vouch-vir ({vir_version})")`
   - `"vouch-codegen-c (Route B v0, vouch-c11-abi-v1)"`
   - `"ISO C11 compiler (-std=c11, <stdbool.h>, <stddef.h>, <stdint.h>, <stdlib.h> / VOUCH_C11_TRAP)"`
   - 若模块使用了任意 `VirType::Checked`，追加显式信任边界披露：
     `"C11 Checked<T, P> encapsulation: struct `.value` is readable in C11; external C callers must construct Checked values via `<prefix>_<checked>_check(...)` rather than raw struct literals"`
2. **`integer_representation_notes`**：
   - 声明 Route B v0 调用约定（标量按值、复合类型按非空 `const T *`、返回值按值）；
   - `CheckedU64`：`uint64_t` + 可移植显式检查算术 `<prefix>_u64_checked_*`，越界调用 `VOUCH_C11_TRAP()`（默认 `abort()`）；
   - `Bool`：`<stdbool.h>` `bool`；
   - 若模块出现 `BigInt` / `CheckedI64` / `CheckedI128`，逐项注明在 Route B v0 中 fail-closed 拒绝及原因。
3. **`non_abi_items`**：
   - 扫描**全部** `module.wrappers`（每项记为 `"@verify witness wrapper is unsupported in Route B v0 (deferred to v2)"`）及其对应的 `raw_fn_name`；
   - 扫描**全部** `module.functions`（含签名参数类型/模式、返回类型及函数体内的表达式/语句/模式），只要命中任何 v0 不支持项（`BigInt`、`CheckedI64`、`CheckedI128`、`List`、`Map`、`InOutMut`/`DeltaMapMut`/`CowStageMut`、`ForList`/`ForMap`/`Break`/`Continue`、`ContainerOp`、`Unary::Neg`、`OldBase`），即以函数名和精确原因写入 `non_abi_items`。
   - 注：保持 `VIR_VERSION = "vir-s2-v1"` 不变（`VirBackendTarget` 仅用于运行时报告，不参与 `VirModule::digest()` 哈希）。

### 2.3 `vouch-codegen-c` 模块拓扑与 `C11LayoutRegistry` 复用

#### 依赖拓扑变更

在 `crates/vouch-codegen-c/Cargo.toml` 中新增内部工作区依赖：

```toml
vouch-vir.workspace = true
```

无循环依赖（`vouch-vir` 仅依赖 `vouch-front`、`vouch-sir`、`num-bigint`、`serde`、`sha2`），且严格保持 `#![forbid(unsafe_code)]` 与零新增第三方 crate。

#### 共享 `C11LayoutRegistry`（全模块单一类型表）

Route A（`vectors.rs`）按**单个 contract/函数**的签名根类型构建 `C11LayoutRegistry`，而 Route B 必须为**整个 `VirModule` 中所有可达类型**构建单一共享 `C11LayoutRegistry`（涵盖全部 `vir.structs`、`vir.enums`、所有函数参数/返回类型，以及函数体内部 `let`、中间 `TupleLit`/`OptionSome`/`OptionNone`/`Checked*` 表达式类型）。

为避免复制任何拓扑排序、Tarjan SCC、环检测、标识符消毒或 `_eq_` 代码生成逻辑，并保证与 Route A 的 `vouch-c11-abi-v1` 命名及 `#ifndef` 宏守卫 **100% 字节级一致**，对 `crates/vouch-codegen-c/src/layout.rs` 做最小内聚重构：

1. 抽离内部只读目录接口 `pub(crate) trait LayoutDeclCatalog`（仅需两个方法：`struct_fields(&self, StructId) -> Option<&[(String, ValType)]>` 与 `enum_variants(&self, EnumId) -> Option<&[(String, Option<ValType>)]>`）：
   - `SirModule` 直接实现 `LayoutDeclCatalog`，**Route A 既有公共 API（`C11LayoutRegistry::build`、`emit_declarations` 等）签名零改动**。
   - 新增内部适配器 `VirLayoutCatalog`，按 `vir.structs` / `vir.enums` 的索引映射为 `StructId(i)` / `EnumId(i)`，并提供 `vir_type_to_val_type(&VirType) -> Result<ValType, C11CodegenError>`（将 `VirType::Unit` 与空 `VirType::Tuple([])` 规范映射为 `ValType::Tuple(vec![])`；将 `VirType::Int(CheckedU64)` 映射为 `ValType::U64`；将 `VirType::Struct(name)` / `Enum(name)` 解析为对应 `StructId`/`EnumId`；将 `VirType::Checked { inner, pred_fn }` 映射为 `ValType::Checked`）。
2. 提供面向 Route B 的入口 `C11LayoutRegistry::build_from_vir(vir: &VirModule, prefix: C11Prefix, roots: &[VirType]) -> Result<(Self, VirLayoutCatalog), C11CodegenError>`：
   - 构建 `C11LayoutRegistry` 时传 `extra_reserved = &[]`，确保复合类型与用户结构体/枚举的名称、tag 常量与 `_eq_` 名称**不受 Route B 函数名干扰**，与 Route A 完全同构；
   - 随后 Route B 校验所有函数符号与 `C11LayoutRegistry` 的普通标识符命名空间无冲突。
3. **关键边界提示（`spec` 作为 `Checked<T, P>` 谓词时的命名一致性）**：
   - 对常规 `total fn is_pos(x: u64) -> bool`，`ValType::Checked.pred_name` 与 `VirType::Checked.pred_fn` 均为 `"is_pos"`，Route A 与 Route B 生成的类型名完全一致（`<p>_checked_is_pos_u64_t`）。
   - 若用户将 `spec is_pos(x: u64) -> bool` 用作谓词，`vouch-front` 在 `ValType::Checked` 中记录 `pred_name = "is_pos"`，而 `vouch-vir` 在 `VirType::Checked` 中将其降级为合成体函数名 `pred_fn = "is_pos__body"`（对应 `VirFn { is_pub: false, name: "is_pos__body" }`）。
   - 规则：`VirLayoutCatalog` 在构造 `ValType::Checked.pred_name` 时，若 `pred_fn` 以 `"__body"` 结尾且该 `VirFn` 为私有函数，同时模块内不存在名为去掉 `"__body"` 后的函数，则将用于 `vouch-c11-abi-v1` 布局 slug 的 `pred_name` 规范化为去掉 `"__body"` 后的原始名（调用时仍调用真实的 `pred_fn` C11 符号）。这样即便使用 `spec` 谓词，Route A 与 Route B 仍保持 100% 头文件类型一致。

#### 新增公共 API（`crates/vouch-codegen-c/src/codegen.rs` 及 `lib.rs` 重导出）

```rust
pub struct C11CodegenOptions<'a> {
    pub prefix: &'a str,
}

#[derive(Debug, Clone)]
pub struct C11CodegenOutput {
    pub abi_version: &'static str,
    pub vir_version: String,
    pub vir_digest: String,
    pub prefix: String,
    pub functions: Vec<String>,
    pub header: String,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum C11CodegenError {
    InvalidPrefix { prefix: String, reason: String },
    CyclicValueLayout { cycle: Vec<String> },
    UnknownTypeDecl { kind: &'static str, name: String },
    EmptyEnum { enum_name: String },
    UnsupportedType { context: String, ty: String, reason: String },
    UnsupportedPassMode { fn_name: String, param_name: String, mode: String },
    UnsupportedWitnessWrapper { wrapper_name: String },
    UnsupportedExpr { fn_name: String, kind: &'static str, detail: String },
    UnsupportedStmt { fn_name: String, kind: &'static str, detail: String },
    UnsupportedPattern { fn_name: String, kind: &'static str, detail: String },
    UnknownCallee { caller: String, callee: String },
    UnknownCheckedPred { context: String, pred_fn: String },
    SymbolCollision { symbol: String, detail: String },
    InternalInvariant { detail: String },
}

pub fn emit_c11_header(
    module: &VirModule,
    opts: &C11CodegenOptions<'_>,
) -> Result<C11CodegenOutput, C11CodegenError>;
```

`vouch-cli` 将 `C11CodegenError::InvalidPrefix` 映射为 `DiagCode::E0001IoOrCli`，其余所有错误统一映射为 `DiagCode::E0301KernelAdmission`（均以退出码 `2` 退出，不写文件）。

---

## 3. Route B v0 支持子集与 Fail-Closed 拒绝全表

Route B v0 在发射任何 C11 代码之前，先执行完整的前置校验遍历（`validate_and_collect_vir_types`），对 `vouch-vir/src/ir.rs` 中的**每一个**枚举变体给出确定性判定。

### 3.1 模块级项与 `VirPassMode`

| `VIR` 项 / 变体 | v0 状态 | 行为 / 拒绝错误 |
| --- | --- | --- |
| `VirModule.structs` | **支持** | 校验字段类型均在 v0 子集、无按值循环依赖；零字段结构体按 `vouch-c11-abi-v1` 发射 `uint8_t _empty;` |
| `VirModule.enums` | **支持** | 校验非空变体列表（空枚举报 `EmptyEnum`）、负载类型均在 v0 子集、无按值循环依赖 |
| `VirModule.functions` | **支持** | 全部降级为 `VOUCH_C11_UNUSED static inline`（先全量前置原型声明，再按模块顺序发射定义） |
| `VirModule.wrappers`（非空） | **拒绝** | 报 `UnsupportedWitnessWrapper`；**严禁**丢弃包装壳并裸发射未校验的 `<name>__raw` |
| `VirPassMode::ByVal` | **支持** | C11 按值传参 `T` |
| `VirPassMode::ByRef` | **支持** | C11 按非空常量指针传参 `const T *` |
| `VirPassMode::InOutMut` | **拒绝** | 报 `UnsupportedPassMode`（留待 v1） |
| `VirPassMode::DeltaMapMut` | **拒绝** | 报 `UnsupportedPassMode`（留待 v2） |
| `VirPassMode::CowStageMut` | **拒绝** | 报 `UnsupportedPassMode`（留待 v2） |

### 3.2 `VirType` 与 `VirIntRepr`（全部变体）

| `VirType` 变体 | v0 状态 | C11 类型表示（`vouch-c11-abi-v1`） / 拒绝错误 |
| --- | --- | --- |
| `VirType::Unit` | **支持** | `typedef struct { uint8_t _unit; } <p>_unit_t;`（`ByVal`） |
| `VirType::Bool` | **支持** | `bool`（`<stdbool.h>`，`ByVal`） |
| `VirType::Int(VirIntRepr::CheckedU64)` | **支持** | `uint64_t`（`<stdint.h>`，`ByVal`） |
| `VirType::Int(VirIntRepr::BigInt)` | **拒绝** | `UnsupportedType`（零堆 C11 无任意精度整数） |
| `VirType::Int(VirIntRepr::CheckedI64)` | **拒绝** | `UnsupportedType`（留待 v1，防静默回落到无检查有符号运算） |
| `VirType::Int(VirIntRepr::CheckedI128)` | **拒绝** | `UnsupportedType`（无 ISO C11 可移植 128 位整数） |
| `VirType::Tuple(elems)` | **支持** | 空元组规范化为 `<p>_unit_t`；非空为 `<p>_tuple_*_t`（成员 `f0, f1, ...`，`ByRef`）；递归校验元素 |
| `VirType::Option(inner)` | **支持** | `<p>_opt_*_t`（`{ bool is_some; T value; }`，`ByRef`）；递归校验 `inner` |
| `VirType::Struct(name)` | **支持** | `<p>_<Name>_t`（`ByRef`）；校验声明存在、字段合法且无按值环 |
| `VirType::Enum(name)` | **支持** | `<p>_<Name>_t`（`{ tag; [union data;] }`，`ByRef`）；校验声明存在、非空、负载合法且无按值环 |
| `VirType::Checked { inner, pred_fn }` | **支持** | `<p>_checked_<pred>_<inner>_t`（`{ T value; }`）；`inner.is_copy_scalar()` 时 `ByVal`，否则 `ByRef`；校验 `pred_fn` 为模块内单参 `-> bool` 函数 |
| `VirType::List(_)` | **拒绝** | `UnsupportedType`（留待 v1 只读切片） |
| `VirType::Map(_, _)` | **拒绝** | `UnsupportedType`（留待 v2 有界容器） |

### 3.3 `VirUnaryOp`、`VirBinOp` 与 `VirContainerOp`（全部变体）

| 运算符 / 容器操作 | v0 状态 | 语义 / 拒绝错误 |
| --- | --- | --- |
| `VirUnaryOp::Not`（`operand_ty == Bool`） | **支持** | `(bool)(!(<expr>))` |
| `VirUnaryOp::Neg`（任意类型） | **拒绝** | `UnsupportedExpr`（无有符号整数类型） |
| `VirBinOp::{Add, Sub, Mul, Div, Mod}`（`CheckedU64`） | **支持** | `<p>_u64_checked_{add,sub,mul,div,rem}(lhs, rhs)` |
| `VirBinOp::{Add, Sub, Mul, Div, Mod}`（非 `CheckedU64`） | **拒绝** | `UnsupportedExpr` |
| `VirBinOp::{Lt, Le, Gt, Ge}`（`CheckedU64`） | **支持** | `(bool)((lhs) <op> (rhs))` |
| `VirBinOp::{Lt, Le, Gt, Ge}`（非 `CheckedU64`） | **拒绝** | `UnsupportedExpr` |
| `VirBinOp::{Eq, Ne}`（所有 v0 支持类型） | **支持** | `Bool`/`CheckedU64` 直接 `==`/`!=`；复合类型与 `Unit` 一律调用 `<p>_eq_*(&lhs, &rhs)` |
| `VirBinOp::{And, Or}`（`Bool`） | **支持** | 严格短路求值（右操作数含语句提升时展开为 `if` 分支，禁止提前求值右侧） |
| `VirContainerOp::*`（全部 19 个变体：`ListConcat`, `ListLen`, `ListIsEmpty`, `ListGet`, `ListContains`, `ListSumInt`, `ListPush`, `ListMap`, `ListFilter`, `ListFold`, `MapLen`, `MapIsEmpty`, `MapContains`, `MapGet`, `MapInsert`, `MapRemove`, `MapKeys`, `MapValues`, `MapMapValues`） | **拒绝** | `UnsupportedExpr`（全部依赖 `List`/`Map` 或闭包） |

### 3.4 `VirExpr`（全部 28 个变体）

| `VirExpr` 变体 | v0 状态 | 说明 / 拒绝错误 |
| --- | --- | --- |
| `Unit` | **支持** | `((<p>_unit_t){ ._unit = (uint8_t)0u })` |
| `BoolLit(bool)` | **支持** | `true` / `false` |
| `IntLit(_)` | **拒绝** | `UnsupportedExpr`（`BigInt`） |
| `U64Lit(u64)` | **支持** | `UINT64_C(<n>)` |
| `I64Lit(_)` | **拒绝** | `UnsupportedExpr`（留待 v1） |
| `I128Lit(_)` | **拒绝** | `UnsupportedExpr` |
| `Var(name)` | **支持** | 解析到参数 `_vouch_p_*` 或局部 `_vouch_l_*` |
| `OldBase(_)` | **拒绝** | `UnsupportedExpr`（仅存在于 `@verify` `via` 包装壳） |
| `Unary { .. }` | **支持（仅 `Not` on `Bool`）** | 其余报 `UnsupportedExpr` |
| `Binary { .. }` | **支持（按 §3.3）** | 其余报 `UnsupportedExpr` |
| `TupleLit(items)` | **支持** | 空为 `Unit`；非空按左到右求值后构造复合字面量 |
| `TupleProj { tuple, index }` | **支持** | 就地 `.f<index>` / `->f<index>` 投影 |
| `OptionSome(inner)` | **支持** | `((<p>_opt_*_t){ .is_some = true, .value = <inner> })` |
| `OptionNone { elem_ty }` | **支持** | `((<p>_opt_*_t){ .is_some = false, .value = <zero_init(elem_ty)> })` |
| `ListLit { .. }` | **拒绝** | `UnsupportedExpr` |
| `MapLit { .. }` | **拒绝** | `UnsupportedExpr` |
| `StructLit { struct_name, fields }` | **支持** | 左到右求值并用 `StructLayoutInfo.c_fields` 指定的成员名构造复合字面量 |
| `FieldAccess { base, field }` | **支持** | 使用消毒后的 C 成员名（`StructLayoutInfo.c_fields`），按需 `.` 或 `->` |
| `EnumVariant { enum_name, variant_name, payload }` | **支持** | 按 `EnumLayoutInfo` 构造 `{ .tag = ..., [.data = { .<mem> = ... }] }`（无负载变体置首成员 `zero_init`） |
| `Call { callee, args }` | **支持** | 校验 `callee` 存在、无 `is_inout` 且所有 `pass_mode` 为 `ByVal`/`ByRef`；左到右求值 |
| `If { cond, then_branch, else_branch }` | **支持** | 目标驱动语句级降级（见 §4.2） |
| `Match { scrutinee, arms }` | **支持** | 目标驱动语句级降级，完整支持嵌套模式与守卫回落（见 §4.2） |
| `Return(val)` | **支持** | 以 `Dest::Return` 降级内层表达式并提前返回 |
| `Block { stmts, tail }` | **支持** | 独立 C11 词法块 `{ ... }`，尾部写入当前 `Dest` |
| `ContainerOp(_)` | **拒绝** | `UnsupportedExpr` |
| `CheckedCheck { inner_ty, pred_fn, expr }` | **支持** | 求值一次 `expr`，调用谓词返回 `Option<Checked<T, P>>`（见 §4.5） |
| `CheckedFromProved { inner_ty, pred_fn, expr }` | **支持** | 零运行期检查包装（由 `vouch codegen` 静态小核门禁把关） |
| `CheckedValue { inner_ty, pred_fn, expr }` | **支持** | 零开销 `.value` / `->value` 字段读取 |

### 3.5 `VirStmt`（全部 10 个变体）

| `VirStmt` 变体 | v0 状态 | 说明 / 拒绝错误 |
| --- | --- | --- |
| `Let { name, mutable, ty, value }` | **支持** | 校验 `ty`；`name == "_"` 走 `Dest::Discard`（仍保留副作用/陷阱/`return`）；未使用变量补 `(void)` |
| `Assign { target, value }` | **支持** | 仅限作用域内 `let mut` 局部；按 `Dest::Assign` 写入 |
| `Expr(expr)` | **支持** | 走 `Dest::Discard`（内部 `Return` 仍发射 `return`；纯值结果补 `(void)(...)`） |
| `MapSet { .. }` | **拒绝** | `UnsupportedStmt` |
| `MapRemove { .. }` | **拒绝** | `UnsupportedStmt` |
| `ListPush { .. }` | **拒绝** | `UnsupportedStmt` |
| `ForList { .. }` | **拒绝** | `UnsupportedStmt`（留待 v1） |
| `ForMap { .. }` | **拒绝** | `UnsupportedStmt`（留待 v2） |
| `Break` | **拒绝** | `UnsupportedStmt`（留待 v1） |
| `Continue` | **拒绝** | `UnsupportedStmt`（留待 v1） |

### 3.6 `VirPattern`（全部 11 个变体）

| `VirPattern` 变体 | v0 状态 | 匹配条件与绑定规则 / 拒绝错误 |
| --- | --- | --- |
| `Wildcard` | **支持** | 恒真，无绑定 |
| `Bind(name)` | **支持** | 恒真；`name != "_"` 时绑定 `_vouch_l_<name>` |
| `BoolLit(b)` | **支持** | `(<scrut> == true)` / `(<scrut> == false)` |
| `U64Lit(u)` | **支持** | `(<scrut> == UINT64_C(<u>))` |
| `Tuple(pats)` | **支持** | 空元组恒真；非空逐分量 `f0, f1, ...` 短路合取 |
| `OptionSome(inner)` | **支持** | 先检查 `<scrut>.is_some`，成立后才检查并绑定 `<scrut>.value` |
| `OptionNone` | **支持** | `(!(<scrut>.is_some))` |
| `EnumVariant { enum_name, variant_name, payload }` | **支持** | 先检查 `<scrut>.tag == <TAG_CONST>`，成立后才访问 `<scrut>.data.<mem>`（绝不读取非活跃联合体成员） |
| `IntLit(_)` | **拒绝** | `UnsupportedPattern`（`BigInt`） |
| `I64Lit(_)` | **拒绝** | `UnsupportedPattern`（留待 v1） |
| `I128Lit(_)` | **拒绝** | `UnsupportedPattern` |

---

## 4. C11 ABI、调用约定、表达式降级与严格告警卫生

### 4.1 参数传递约定决策：`ByVal` 按值、`ByRef` 按非空 `const T *`

`vouch-vir` 已根据 `VirType::is_copy_scalar()` 为每个只读参数固定了 `VirPassMode`：

- `ByVal`：`Unit`（1 B）、`Bool`（1 B）、`CheckedU64`（8 B）、以及内部类型为上述标量的 `Checked<Scalar, P>`（1–8 B）。
- `ByRef`：`Struct`、`Enum`、`Tuple`、`Option`、以及内部类型为复合类型的 `Checked<Composite, P>`。

针对 `ByRef` 复合类型参数，对比两种 C11 调用约定候选方案：

| 评估维度 | 方案 A（采纳）：尊重 `VirPassMode`（`ByVal` -> `T`，`ByRef` -> `const T *`） | 方案 B（否决）：全部参数一律按值传参 `T` |
| --- | --- | --- |
| **ESP32 6–8 KiB FreeRTOS 任务栈 & `-Wframe-larger-than=512`** | 以 `ui_dirty.vch` 为例：`DirtySet` 为 **136 B**、`Rect` 为 **32 B**、`Size` 为 **16 B**。`dirty_add_impl` 传参仅占 3 个指针（32 位 ESP32 上 **12 B**）；`find_best_full_pair(r0,r1,r2,r3,c)` 仅占 **20 B**（全部落入 Xtensa `a2..a7` 寄存器）。即使 `-O0` 下也能控制单帧远低于 512 B | `dirty_add_impl` 每次调用复制 **184 B** 入参；`find_best_full_pair` 复制 **160 B**（5 个 `Rect` 溢出 24 B 寄存器窗口直接压栈）；`coalesce_all` -> `coalesce_step` 叠加多个 136 B 拷贝极易突破 512 B 帧告警 |
| **Route A 零拷贝互操作** | `vouch export-c` 将用例放在只读 `.rodata`/Flash 数组 `cases[i].input` 中，直接传 `&tc->input.set` 零拷贝调用 | 调用每个测试向量都要先把 136 B 从 Flash 拷贝到栈帧 |
| **与 `C11LayoutRegistry` / `vouch-codegen-rust` 一致性** | 与 `vouch-codegen-rust`（`ByRef` -> `&T`）及 `C11LayoutRegistry` 的 `<p>_eq_*(const T *, const T *)` 100% 统一 | 与 `VirPassMode` 和 `_eq_` 指针签名割裂 |
| **v1 `inout` 与只读 `List` 演进连续性** | v0 只读复合为 `const T *`，v1 `inout` 自然为 `T *`，只读 `List<T>` 切片自然为 `const <p>_slice_T_t *`，ABI 风格无缝延续 | v1 引入 `inout` 时出现“只读按值、可写按指针、大结构体被迫改签名”的割裂 |
| **C11 调用点人体工程学** | 嵌入式 C11 结构体调用天然持有 lvalue（`&screen, &dirty, &rect`），完全符合 C11 惯例；临时字面量可用 C11 `&(T){...}` | 少量短参数调用省去 `&`，但与 C11 嵌入式惯例相悖 |

**最终决策（唯一选型）**：

1. **参数**：`VirPassMode::ByVal` 发射为 `T _vouch_p_<name>`；`VirPassMode::ByRef` 发射为 `const T *_vouch_p_<name>`。
2. **零参数函数**：严格发射 `(void)`（如 `static inline ui_dirty_Rect_t ui_dirty_zero_rect(void)`），禁止空括号 `()`。
3. **返回值**：全部按值返回 `T`（含 `Unit` 返回 `<p>_unit_t`，与 Route A 的 `expected` 字段和 `<p>_eq_unit` 完全一致；大结构体在 Xtensa/RISC-V/ARM/x86-64 C ABI 下由编译器通过隐式 `sret` 指针直写调用方槽位）。
4. **`ByRef` 非空入口防御**：在每个含 `const T *_vouch_p_<x>` 参数的函数入口发射：
   ```c
   if (_vouch_p_<x> == NULL) {
       VOUCH_C11_TRAP();
   }
   ```
   内部 `static inline` 调用传入 `&_vouch_l_*` 或已验非空的指针时，Clang/GCC 可将其完全优化消除（零运行时开销）；外部 C 代码误传 `NULL` 时则确定性触发 `VOUCH_C11_TRAP()`，杜绝空指针解引用 UB。**不**使用 `__attribute__((nonnull))` 或 `T p[static 1]`，以避免 `-Wnonnull-compare` 告警或破坏 C++ 兼容。

**`ui_dirty.vch` 核心函数生成的 C11 签名示例（`--prefix ui_dirty`）**：

```c
VOUCH_C11_UNUSED static inline ui_dirty_Rect_t ui_dirty_zero_rect(void);
VOUCH_C11_UNUSED static inline ui_dirty_DirtySet_t ui_dirty_dirty_empty(void);
VOUCH_C11_UNUSED static inline uint64_t ui_dirty_min_u64(uint64_t _vouch_p_a, uint64_t _vouch_p_b);
VOUCH_C11_UNUSED static inline ui_dirty_opt_Rect_t ui_dirty_clip_rect_impl(
    const ui_dirty_Size_t *_vouch_p_s,
    const ui_dirty_Rect_t *_vouch_p_r);
VOUCH_C11_UNUSED static inline ui_dirty_opt_Rect_t ui_dirty_dirty_bounds_impl(
    const ui_dirty_Size_t *_vouch_p_bounds,
    const ui_dirty_DirtySet_t *_vouch_p_set);
VOUCH_C11_UNUSED static inline ui_dirty_DirtySet_t ui_dirty_dirty_add_impl(
    const ui_dirty_Size_t *_vouch_p_bounds,
    const ui_dirty_DirtySet_t *_vouch_p_set,
    const ui_dirty_Rect_t *_vouch_p_raw,
    uint64_t _vouch_p_waste_limit);
```

### 4.2 严格 ISO C11 语句级表达式降级（禁用 `({ ... })`）

ISO C11 不支持 GCC 语句表达式 `({ ... })`（`-Wpedantic -Werror` 下必然报错）。Route B 采用**目标驱动（Destination-Driven）语句级降级**，所有表达式按目标上下文 `Dest` 降级：

```rust
enum Dest {
    Return,         // 函数尾位置或 VirExpr::Return：各分支直接 emit `return <expr>;`
    Assign(String), // 赋值给已声明的目标左值（如 `_vouch_l_pre` 或 `_vouch_t0`）
    Discard,        // 语句表达式或 `let _ = ...;`：保留副作用/陷阱/`return`，丢弃结果
}
```

#### 核心降级规则

1. **复合表达式 `If` / `Block` / `Match`**：
   - 在 `Dest::Return` 下（例如 `coalesce_step` 的 15 层 `if/else if`、`dirty_add_impl` 顶层 `match`），每个叶子分支直接输出 `return <expr>;`，**零中间 136 B 临时结构体**。
   - 在 `let pre = if ... { ... } else { ... };` 中，直接声明 `ui_dirty_DirtySet_t _vouch_l_pre;` 并以 `Dest::Assign("_vouch_l_pre")` 降级 `if`，只占用 **1 个** `DirtySet` 栈槽。
   - 当 `If` / `Block` / `Match` 出现在子表达式位置（如函数参数、结构体字面量字段、二元操作数）时，先在当前语句流中分配新鲜临时变量 `T _vouch_tN;`，以 `Dest::Assign("_vouch_tN")` 降级，再返回标识符 `_vouch_tN` 作为纯 C11 值表达式。
   - 当表达式包含无条件 `Return`（发散）时，返回 `ExprResult::Diverged`，外层停止继续生成不可达的构造代码。

2. **模式匹配 `Match` 降级（含嵌套模式、非活跃联合体保护与守卫回落）**：
   - **Scrutinee 求值一次**：若 `scrutinee` 是不可变可借用位置（如 `ByRef` 参数 `_vouch_p_x`、不可变局部 `_vouch_l_x` 或其字段链），直接用 `const T *_vouch_tS = <ptr>;`（零拷贝）；否则计算为 `const T _vouch_tS = <val>;` 并通过 `&_vouch_tS` 访问。
   - **嵌套模式条件短路**：对 `OptionSome(inner)` 与 `EnumVariant { payload: Some(inner), .. }`，**必须**先通过 `&&` 或嵌套 `if` 确认外层 `is_some == true` / `tag == <TAG>` 成立，才能读取 `.value` / `.data.<mem>`，彻底杜绝访问未激活 union 成员。
   - **带守卫（`arm.guard.is_some()`）的通用降级**：因某分支可能在结构匹配并绑定变量后，于 `guard` 求值为 `false` 时回落到下一分支，不能简单使用 `else if`，而采用布尔命中标志 `bool _vouch_mN = false;`：
     ```c
     bool _vouch_m0 = false;
     if (<pat_cond_0>) {
         /* 在此块作用域内绑定 arm 0 的模式变量 _vouch_l_* */
         /* 在同一作用域内语句级求值 guard_0 -> bool _vouch_tG */
         if (_vouch_tG) {
             _vouch_m0 = true;
             /* 以当前 Dest 降级 arm 0 body */
         }
     }
     if (!_vouch_m0) {
         if (<pat_cond_1>) {
             /* ... */
         }
     }
     if (!_vouch_m0) {
         VOUCH_C11_TRAP();
         /* Dest::Return => return <zero_init>;
          * Dest::Assign(d) => d = <zero_init>; */
     }
     ```
   - **无守卫快速路径**：当所有分支均无 `guard` 时，直接发射紧凑的 `if (...) { ... } else if (...) { ... } else { ... }`；
     - 若某无守卫分支为不可反驳模式（`Wildcard`、`Bind`、全不可反驳 `Tuple`），作为最终 `else { ... }` 结束，无需尾随 trap；
     - 对 `Option<T>` 若两分支分别覆盖 `None` 与 `Some(不可反驳)`，直接降级为 `if (!_vouch_tS->is_some) { ... } else { ... }`；
     - 对 `Enum` 若无通配尾分支，**保留** `else { VOUCH_C11_TRAP(); <return/assign zero_init>; }`，既防御外部 C 调用方构造非法枚举 tag，又向 GCC/Clang 保证所有路径均已初始化/返回。

3. **短路逻辑 `&&` / `||`**：
   - 若右侧表达式无需提升前置语句（纯单行 C11 表达式），发射 `(bool)((<lhs>) && (<rhs>))` / `(bool)((<lhs>) || (<rhs>))`。
   - 若右侧包含 `Block` / `If` / `Match` / 临时变量提升，**严禁**将右侧语句提升到左侧之前，必须展开为：
     ```c
     /* lhs && rhs */
     bool _vouch_t0 = false;
     /* 降级 lhs -> _vouch_t1 */
     if (_vouch_t1) {
         /* 降级 rhs -> _vouch_t0 */
     }
     ```
     （`lhs || rhs` 对称：初始 `true`，`if (!_vouch_t1) { 降级 rhs -> _vouch_t0; }`），严格保真 VCL §5.2 短路定义域语义（如 `x == 0u64 || 100u64 / x > 0u64`）。

4. **`Call` 参数求值顺序与可变局部防别名**：
   - 按从左到右顺序降级每个实参（保持陷阱顺序确定性）。
   - 对于 `ByRef` 实参：
     - 若实参是不可变位置（`ByRef` 参数、不可变局部及其 `.field`/`.fN`/`.value` 链），直接传地址（零拷贝）；
     - 若实参是可变的 `let mut` 局部（或其字段）且同一调用的**后续实参**包含 `VirStmt::Assign`，先将当前实参快照到 `const T _vouch_tN = <val>;` 再传 `&_vouch_tN`，防止后续实参副作用改写已借用实参；
     - 若实参是计算右值（`Call`、`StructLit`、`If` 等），先提升到 `const T _vouch_tN = <val>;` 再传 `&_vouch_tN`（ISO C11 §6.5.3.2 禁止对非左值函数返回值取地址）。

### 4.3 结构体/枚举/元组/`Option`/`Checked` 结构相等（严禁 `memcmp`）

结构体填充字节（如 `BestPick` 中 `bool found` 后的 7 字节 padding、`Option<Rect>` 中 `is_some` 后的 7 字节 padding）以及 `Enum` 联合体非活跃字节均可能包含未指定位模式，因此**严禁**使用 `memcmp`。

Route B 对 `VirBinOp::Eq` / `VirBinOp::Ne` 统一按 `operand_ty` 分派：

- `Bool`、`CheckedU64`：直接 `(bool)((<lhs>) == (<rhs>))` / `(bool)((<lhs>) != (<rhs>))`。
- `Unit`、`Tuple`、`Option`、`Struct`、`Enum`、`Checked`：
  1. 先按左到右将 `lhs`、`rhs` 各自解析为可取址位置（不可变位置直接取址，右值先提升到 `const T _vouch_tA` / `_vouch_tB`）；
  2. 复用 `C11LayoutRegistry` 发射的逐字段 `<prefix>_eq_<slug>(&lhs, &rhs)`（对 `Ne` 取 `(bool)(!<prefix>_eq_<slug>(&lhs, &rhs))`）。

例如 `ui_dirty.vch` 中的 `set.r0 == zr` 直接生成：

```c
ui_dirty_eq_Rect(&_vouch_p_set->r0, &_vouch_l_zr)
```

### 4.4 `CheckedU64` 算术与可覆写陷阱宏 `VOUCH_C11_TRAP`

采用 100% 可移植 ISO C11 检查函数（零 `__builtin_*_overflow`、零 `__uint128_t`），并用 `#ifndef` 守卫保证与同前缀头文件幂等共存：

```c
#ifndef VOUCH_C11_TRAP
#include <stdlib.h>
#define VOUCH_C11_TRAP() abort()
#endif

#ifndef <PREFIX>_U64_CHECKED_ARITH_DEFINED
#define <PREFIX>_U64_CHECKED_ARITH_DEFINED
VOUCH_C11_UNUSED static inline uint64_t <prefix>_u64_checked_add(uint64_t _vouch_a, uint64_t _vouch_b) {
    if (_vouch_a > UINT64_MAX - _vouch_b) {
        VOUCH_C11_TRAP();
        return UINT64_C(0);
    }
    return _vouch_a + _vouch_b;
}

VOUCH_C11_UNUSED static inline uint64_t <prefix>_u64_checked_sub(uint64_t _vouch_a, uint64_t _vouch_b) {
    if (_vouch_a < _vouch_b) {
        VOUCH_C11_TRAP();
        return UINT64_C(0);
    }
    return _vouch_a - _vouch_b;
}

VOUCH_C11_UNUSED static inline uint64_t <prefix>_u64_checked_mul(uint64_t _vouch_a, uint64_t _vouch_b) {
    if (_vouch_b != UINT64_C(0) && _vouch_a > UINT64_MAX / _vouch_b) {
        VOUCH_C11_TRAP();
        return UINT64_C(0);
    }
    return _vouch_a * _vouch_b;
}

VOUCH_C11_UNUSED static inline uint64_t <prefix>_u64_checked_div(uint64_t _vouch_a, uint64_t _vouch_b) {
    if (_vouch_b == UINT64_C(0)) {
        VOUCH_C11_TRAP();
        return UINT64_C(0);
    }
    return _vouch_a / _vouch_b;
}

VOUCH_C11_UNUSED static inline uint64_t <prefix>_u64_checked_rem(uint64_t _vouch_a, uint64_t _vouch_b) {
    if (_vouch_b == UINT64_C(0)) {
        VOUCH_C11_TRAP();
        return UINT64_C(0);
    }
    return _vouch_a % _vouch_b;
}
#endif
```

设计要点：

1. 将 `#include <stdlib.h>` 置于 `#ifndef VOUCH_C11_TRAP` 内，使裸机/ESP-IDF 环境只需在 `#include` 前定义 `#define VOUCH_C11_TRAP() esp_system_abort("vouch")` 即可完全摆脱 `<stdlib.h>` 依赖；默认场景自动包含 `<stdlib.h>` 并调用 `abort()`。
2. 每次 `VOUCH_C11_TRAP();` 后紧跟 `return UINT64_C(0);`，确保即便测试框架将 `VOUCH_C11_TRAP()` 覆写为非 `_Noreturn` 钩子或 `longjmp`，也不会触发 `-Wreturn-type` 告警。

### 4.5 `Checked<T, P>` 降级与 C11 信任边界

1. **布局**：沿用 `C11LayoutRegistry`：`typedef struct { <T> value; } <p>_checked_<pred>_<inner>_t;`（以及对应的 `<p>_opt_checked_<pred>_<inner>_t`）。
2. **公开构造辅助函数**：对模块中每个用到的 `Checked<T, P>`，发射供外部 C 调用方及内部 `CheckedCheck` 共用的安全构造器（带 `#ifndef` 守卫与前置原型）：
   ```c
   VOUCH_C11_UNUSED static inline <opt_checked_t> <p>_checked_<pred>_<inner>_check(
       /* ByVal: T _vouch_p_val;  ByRef: const T *_vouch_p_val */
   ) {
       /* ByRef 时先判 NULL -> VOUCH_C11_TRAP() */
       if (<p>_<pred_fn>(_vouch_p_val)) {
           return ((<opt_checked_t>){ .is_some = true, .value = { .value = <val> } });
       }
       return ((<opt_checked_t>){ .is_some = false, .value = { .value = <zero_init(inner)> } });
   }
   ```
3. **`VirExpr::CheckedCheck`**：调用上述 `<p>_checked_<pred>_<inner>_check(...)`。
4. **`VirExpr::CheckedFromProved`**：静态证明已由 `vouch codegen` 的 `vouch-kernel` 门禁放行，C11 侧零开销直接构造 `((<checked_t>){ .value = <inner_expr> })`。
5. **`VirExpr::CheckedValue`**：零开销字段读取 `.value`（当接收者为 `ByRef` 指针 `const <checked_t> *` 时读取 `->value`）。
6. **C11 封装信任边界披露**：不同于 Rust 可借助私有模块字段在编译期封死外部构造，ISO C11 零堆值类型结构体无法向包含头文件的 C 调用方隐藏 `.value` 字段。生成头文件顶部注释及 `VirBackendBoundaryReport` 必须显式披露：外部 C 调用方**必须**经由 `<p>_checked_*_check(...)` 构造 `Checked<T, P>` 实例，禁止手工拼装 `{ .value = ... }` 绕过谓词不变式。

### 4.6 严格编译器告警清零保证与头文件分段结构

目标编译命令（必须**同时**通过）：

- `clang -std=c11 -Wall -Wextra -Werror -Wshadow -Wconversion -Wpedantic`
- `gcc -std=c11 -Wall -Wextra -Werror -Wshadow -Wconversion`（以及开启 `-Wpedantic`）

| 潜在告警类别 | 精确工程对策 |
| --- | --- |
| **`-Wshadow`** | 所有函数参数统一命名 `_vouch_p_<sanitized>`；所有局部与模式绑定统一命名 `_vouch_l_<sanitized>[_<n>]`（函数内唯一，绝不遮蔽外层块）；所有临时变量统一命名 `_vouch_t0, _vouch_t1, ...` 与匹配标志 `_vouch_m0, ...`；所有算术/相等辅助参数统一命名 `_vouch_a, _vouch_b, _vouch_i`。彻底免疫调用方全局同名变量及 POSIX `<math.h>` 的 `y1`/`j0` 等符号遮蔽 |
| **`-Wconversion` / `-Wsign-conversion`** | 所有 `u64` 字面量一律发射 `UINT64_C(<n>)`；所有比较与逻辑组合显式产生 `(bool)(...)`；所有 `uint8_t` 占位字段显式写 `(uint8_t)0u` |
| **`-Wpedantic`** | 零 `({ ... })`；零空结构体/空枚举；零参函数一律 `(void)`；零 `__int128`/VLA/非标准扩展；仅使用 ISO C11 §6.5.2.5 标准复合字面量与指定初始化器 |
| **`-Wunused-parameter` / `-Wunused-variable` / `-Wunused-but-set-variable` / `-Wunused-function` / `-Wunused-value`** | 标量/叶函数发射 `VOUCH_C11_UNUSED static inline`；含复合返回值或复合局部栈帧压力的非叶函数发射 `VOUCH_C11_UNUSED VOUCH_C11_NOINLINE static`（防止 `-O2` 过度内联击穿 `-Wframe-larger-than=512`，同时避免 `inline` + `noinline` 触发 `-Wattributes`）；函数入口为未引用的 `ByVal` 参数补 `(void)_vouch_p_<name>;`（`ByRef` 参数已被 `NULL` 判空语句引用，如 `ui_dirty.vch` 中 `dirty_bounds_impl` 未使用的 `bounds` 自动无告警）；未读取的局部/模式绑定补 `(void)_vouch_l_<name>;`；丢弃位置表达式补 `(void)(...);` |
| **`-Wmaybe-uninitialized` / `-Wreturn-type`** | 全部 `VOUCH_C11_TRAP()` 分支后紧跟确定的 `<zero_init>` 赋值或 `return`；发散块不生成冗余返回 |
| **`-Wmissing-field-initializers` / `-Wmissing-braces`** | 全部聚合体与 `zero_init` 均使用逐字段指定初始化器（含无负载枚举变体的首联合体成员初始化） |
| **同前缀多头文件共存（`-Wmacro-redefined` / 重复定义）** | Route B 外层守卫为 `<PREFIX>_VOUCH_C11_CODEGEN_H`（与 Route A 的 `<PREFIX>_<TARGET>_H` 永不冲突）；`VOUCH_C11_UNUSED`、`VOUCH_C11_TRAP`、`<PREFIX>_ABI_VERSION`、`<PREFIX>_VIR_VERSION`、`<PREFIX>_VIR_DIGEST`、全部 `C11LayoutRegistry` 声明、`<PREFIX>_U64_CHECKED_ARITH_DEFINED` 及 `<PREFIX>_CHECKED_*_CHECK_DEFINED` 均带幂等 `#ifndef` 守卫 |

#### 生成头文件确定性分段顺序

```c
/* Auto-generated by Vouch Route B v0 (vouch-c11-abi-v1, vir-s2-v1). Do not edit. */
#ifndef <PREFIX>_VOUCH_C11_CODEGEN_H
#define <PREFIX>_VOUCH_C11_CODEGEN_H

/* 1. Standard C11 headers & overridable macros */
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#ifndef VOUCH_C11_UNUSED
...
#endif
#ifndef VOUCH_C11_NOINLINE
#if defined(__GNUC__) || defined(__clang__)
#define VOUCH_C11_NOINLINE __attribute__((noinline))
#else
#define VOUCH_C11_NOINLINE
#endif
#endif
#ifndef VOUCH_C11_TRAP
#include <stdlib.h>
#define VOUCH_C11_TRAP() abort()
#endif

/* 2. ABI & VIR digest metadata macros (idempotent #ifndef-guarded) */
#ifndef <PREFIX>_ABI_VERSION
#define <PREFIX>_ABI_VERSION "vouch-c11-abi-v1"
#endif
#ifndef <PREFIX>_VIR_VERSION
#define <PREFIX>_VIR_VERSION "vir-s2-v1"
#endif
#ifndef <PREFIX>_VIR_DIGEST
#define <PREFIX>_VIR_DIGEST "<64-hex>"
#endif

/* 3. Shared vouch-c11-abi-v1 type declarations & deep _eq_ helpers (C11LayoutRegistry) */
...

/* 4. Portable CheckedU64 arithmetic helpers (#ifndef <PREFIX>_U64_CHECKED_ARITH_DEFINED) */
...

/* 5. Forward static inline prototypes for all module functions (order-independent calls) */
...

/* 6. Checked<T, P> constructor helpers (<prefix>_checked_*_check, #ifndef-guarded) */
...

/* 7. static inline function definitions in deterministic module order */
...

#endif /* <PREFIX>_VOUCH_C11_CODEGEN_H */
```

#### 函数符号命名与冲突消解规则

1. 先构建 `C11LayoutRegistry` 并收集所有已占用的文件作用域普通标识符（typedef、`enum` 常量、`_eq_` 函数，以及 5 个 `<p>_u64_checked_*` 与各 `<p>_checked_*_check`）。
2. 为每个 `VirFn` 构造 C11 符号 `<prefix>_<sanitize_slug_part(f.name)>`（优先分配 `is_pub == true` 函数）：
   - 对公开函数（`is_pub == true`），若 `<prefix>_<slug>` 与已占用符号发生冲突，直接 fail-closed 返回 `C11CodegenError::SymbolCollision`（绝不静默改写公开 C API 名称）；
   - 对私有函数（`is_pub == false`，含 `spec` 合成体），若冲突则确定性附加 `_priv_<n>` 后缀（不含连续双下划线）。

---

## 5. 实施拆解与注意事项（供实现者查核）

| 模块 | 改动范围 | 实现关键注意点 |
| --- | --- | --- |
| `crates/vouch-vir/src/ir.rs` | 新增 `VirBackendTarget::C11` 并更新 `check_backend_boundary` 与 `build_int_repr_notes` | 同时检查函数签名与函数体，且将所有 `wrappers` 及其 `raw_fn_name` 记入 `non_abi_items`；补充单元测试 |
| `crates/vouch-codegen-c/Cargo.toml` | 新增 `vouch-vir.workspace = true` | 保持 `#![forbid(unsafe_code)]`，无新第三方依赖 |
| `crates/vouch-codegen-c/src/layout.rs` | 抽离 `LayoutDeclCatalog`，新增 `C11LayoutRegistry::build_from_vir` 与 `zero_init` 共享方法（供 `vectors.rs` 与 `codegen.rs` 共用） | 零破坏 Route A 既有公共 API；注意 `VirType::Unit` / 空 `Tuple` 归一化，以及 `spec` 谓词 `__body` slug 归一化 |
| `crates/vouch-codegen-c/src/codegen.rs` | 实现前置子集验证 + 全模块类型收集 + 目标驱动语句级降级 + 头文件发射 | 严防 6 类易错点：① 表达式内发散 `Return` 时的类型推导与死代码止步；② `Match` 守卫失败回落；③ 非活跃 union 成员短路保护；④ `&&`/`||` 右侧含语句时禁提前提升；⑤ 可变局部作 `ByRef` 实参遇后续 `Assign` 先快照；⑥ 未使用 `ByVal` 参数 / `let` / `let _` 补 `(void)` |
| `crates/vouch-codegen-c/src/lib.rs` | 导出 `codegen` 模块与 `C11CodegenOptions` / `C11CodegenOutput` / `C11CodegenError` / `emit_c11_header` | 保持 Route A 既有导出不变 |
| `crates/vouch-cli/src/lib.rs` | `CodegenTarget::C`、`--prefix` 参数校验、`exec_codegen` 接入 `emit_c11_header` 与 `VirBackendTarget::C11` | `--prefix` 仅允许配合 `--target c`；复用既有 `Checked::from_proved` 小核门禁；失败时绝不写输出文件 |

---

## 6. 验收测试矩阵（Test Plan）

所有新增测试均须通过 `cargo fmt --all -- --check`、`cargo clippy --locked --workspace --all-targets -- -D warnings` 与 `cargo test --locked --workspace`。

| 编号 | 测试层级 | 验证场景 | 必过断言 |
| --- | --- | --- | --- |
| **RB-01** | `vouch-vir` 单元测试 | `check_backend_boundary(&vir, VirBackendTarget::C11)` | 纯 `u64`/`bool`/`Struct`/`Enum`/`Option`/`Tuple`/`Checked` 模块返回 `non_abi_items.is_empty()`；含 `BigInt`/`CheckedI64`/`CheckedI128`/`List`/`Map`/`inout`/`@verify`/`ForList`/`ContainerOp` 时逐项精确报告非 ABI 原因并披露 `Checked` 封装边界 |
| **RB-02** | `vouch-codegen-c` 单元测试 | 全量 Fail-Closed 拒绝矩阵 | 对 `BigInt`、`CheckedI64`、`CheckedI128`、`List`、`Map`、`InOutMut`、`DeltaMapMut`、`CowStageMut`、`VirWitnessWrapper`、`ForList`/`ForMap`/`Break`/`Continue`、`ContainerOp`、`Unary::Neg`、`OldBase`、`EmptyEnum`、`CyclicValueLayout`、`InvalidPrefix`、`SymbolCollision` 分别断言返回对应 `C11CodegenError` |
| **RB-03** | `vouch-cli` 集成测试 | `vouch codegen --target c` 静态 `Checked::from_proved` 门禁 & CLI 校验 | 未提供证明的 `Checked::from_proved` 必以退出码 `2` 拒绝且**不创建** `-o <out.h>`；提供合法 `.vpf`/`.alethe` 或 `PathFacts` 自动消解后成功生成并编译运行；`--target rust --prefix foo` 必以退出码 `2` 拒绝；非法 `--prefix 1bad` / `--prefix __x` / `--prefix int` 必以退出码 `2` 拒绝 |
| **RB-04** | `vouch-codegen-c` 端到端编译运行 | 严格告警与全特性综合测试（`clang` + `gcc`） | 覆盖 `Unit`、`bool`、`u64`、嵌套 `Struct`/`Enum`（无负载 + 有负载 + 关键字字段名）、`Tuple`、`Option`、`Checked<u64, P>` & `Checked<Struct, P>`、表达式位 `if`/`else if`/`match`（含嵌套模式、守卫回落、提前 `return`）、`let mut` + 赋值 + `ByRef` 别名快照、短路 `&&`/`||`（`x == 0u64 \|\| 100u64 / x > 0u64`）、前向互调与结构递归、未使用参数。在文件顶层预定义冲突全局变量 `a, b, s, r, set, c, w, h, i, y1` 并 `#include <math.h>` 后，经 `-std=c11 -Wall -Wextra -Werror -Wshadow -Wconversion -Wpedantic`（同时测 `clang` 与可用时的真实 GNU `gcc`）零告警编译运行 |
| **RB-05** | `vouch-codegen-c` 端到端陷阱测试 | `CheckedU64` 与安全边界陷阱验证 | ① 使用自定义 `#define VOUCH_C11_TRAP() longjmp(env, 1)` 在单进程内精确捕获全部 7 类陷阱：`u64` 加法上溢、减法下溢、乘法上溢、除零、取模零、`ByRef` 空指针入参、外部构造非法 `Enum.tag`；② 使用默认 `VOUCH_C11_TRAP()`（`abort()`）在子进程中验证溢出/除零触发非零信号终止（`SIGABRT`） |
| **RB-06** | `vouch-cli` 端到端差分测试 | 仓库内自包含 Route A × Route B 双向对拍 | 编写含 `Struct`/`Enum`/`Tuple`/`Option`/`Checked`/守卫 `match` 的独立 `.vch` 夹具，分别运行 `vouch codegen --target c --prefix demo` 与 `vouch export-c --prefix demo`，验证 **A→B** 与 **B→A** 两种 `#include` 顺序下均零告警编译，且 Route B 生产函数输出 100% 通过 Route A `check_output` 校验 |
| **RB-07** | `vouch-cli` 真实目标差分测试 | **CartOS `ui_dirty.vch` Route A × Route B 全量自洽对拍** | 对 `/Users/han/projects/cartos/verify/ui_dirty/specs/ui_dirty.vch`（含 `decisions/` 与 `domain.toml`，遵循既有 `VOUCH_REQUIRE_CARTOS=1` 环境约定，本地存在时自动执行）：① 生成 Route B 生产头 `ui_dirty_prod.h`（`--prefix ui_dirty`）；② 导出 `clip_rect`、`dirty_bounds`、`dirty_add` 三个 Route A 向量头（同 `--prefix ui_dirty`）；③ 在单一 `.c` 驱动中同时包含全部 4 个头文件（并验证两种 include 顺序），在 `-std=c11 -Wall -Wextra -Werror -Wshadow -Wconversion -Wpedantic` 及 `-O2 -Wframe-larger-than=512` 下零告警编译；④ 遍历全部导出用例（`DECISION_EXACT`、`DECISION_WHERE`、`SAMPLED_ORACLE`），逐条断言 Route B 生产实现（`ui_dirty_clip_rect_impl`、`ui_dirty_dirty_bounds_impl`、`ui_dirty_dirty_add_impl`）输出 100% 通过 Route A `*_check_output`！ |
| **RB-08** | `vouch-codegen-c` 端到端陷阱与范围测试 | **Route B v1 Checked `Int`/`i64` 算术与全部 6 类有符号陷阱** | 覆盖 `BigInt` 与 `CheckedI64` 两种 VIR 表示、全部 6 类有符号陷阱（`INT64_MAX + 1` / `INT64_MIN + (-1)`、`INT64_MIN - 1` / `0 - INT64_MIN`、`INT64_MIN * -1` / `-1 * INT64_MIN` 及四象限溢出、`INT64_MIN / -1` 与除零、`INT64_MIN % -1` 与取模零、`-INT64_MIN`）、精确非陷阱边界值、向零截断 `/` `%` 语义、折叠字面量 `-9223372036854775808`、`IntLit`/`I64Lit` 模式匹配、默认 `abort()` `SIGABRT` 子进程验证、以及超出 `i64::MIN..=i64::MAX` 字面量与模式时的 `C11CodegenError::IntOutOfI64Range` fail-closed 编译期拒绝 |
| **RB-09** | `vouch-codegen-c` + `vouch-cli` 端到端与差分测试 | **只读 `List<T>` 切片、有界循环与迷你 `ui_layout` Flex 1D 求解器** | 覆盖 `len`（含 64 位下 `len > INT64_MAX` 陷阱）、`is_empty`、`get`（界内/负下标/越界/NULL `data` 陷阱）、`contains`（标量 + 含 dirty padding 的 `LayoutItem` 结构体）、`sum`（含溢出陷阱）、空 `ListLit`（`[]`）、切片深等 `==`、`for x in xs` 含 `break`（含 `match` 内 `break`）/`continue`/嵌套循环/未使用绑定/`forall`/`exists` 量词、以及 `len > 0 && data == NULL` 全解引用点陷阱；并在 `vouch-cli` 中用迷你 `ui_layout` Flex 1D 求解器完成 **Route A × Route B 双向 `#include` 顺序对拍**（`-O2 -Wframe-larger-than=512` 零告警） |
| **RB-10** | `vouch-codegen-c` 端到端与拒绝测试 | **固定值 `inout`（`InOutMut -> T *`）与 fail-closed 边界** | 覆盖标量（`Int`）、结构体（`Cursor`）、枚举（`Mode`）、`Checked<Int, P>` 的 `inout` 参数、`outer -> mid -> leaf` 嵌套 `inout` 转发、局部 `let mut` 传 `inout`、`match` 中安全修改 `inout`、后续参数含 `inout` 变更时的快照防别名保护、NULL `inout` 指针陷阱（`longjmp` 捕获），并断言 `inout List<T>`、`inout Checked<List<Int>, P>`、重复别名 `f(inout x, inout x)`、`DeltaMapMut`、`CowStageMut` 与 `@verify` 均 fail-closed 拒绝 |
| **RB-11** | `vouch-cli` 真实仓库示例测试 | **真实 Vouch 示例 `examples/abs/strict.vch` 与 `examples/checked/v1.vch`** | ① 直接对 `examples/abs/strict.vch` 运行 `vouch codegen --target c`，严格告警编译运行并验证 `abs_ok(INT64_MIN)` 触发 `VOUCH_C11_TRAP()`；② 断言完整 `examples/checked/v1.vch` 因 `pair_sorted` 构造非空 `[a, b]` `ListLit` 而 fail-closed 拒绝（退出码 `2` 且不创建 `-o`）；③ 提取 `examples/checked/v1.vch` 的全部只读函数（`is_sorted`、`head_if_sorted` 含 `Checked<List<Int>, is_sorted>`、`nonzero_reciprocal_bound`、`safe_div`、`add_nonneg_impl`、`clamp_nonneg`），验证缺省 `--alethe` 被小核门禁拒绝、传入真实 `examples/checked/proofs/clamp_nonneg.alethe` 放行，并在严格告警与 `-Wframe-larger-than=512` 下完成 `head_sorted_contract` 的 **Route A × Route B 双向对拍**与全函数实测 |

---

## 7. Route B v1 增量设计规范（Checked `Int`/`i64`、只读 `List<T>` 切片与固定值 `inout`）

Route B v1 在 **100% 保持 Route A 字节等价及 Route B v0 头文件字节等价**（纯 v0 模块仍发射 `Route B v0` 头部且不附加 `i64` 辅助块，确保 CartOS `ui_dirty_gen.h` 零字节漂移）的前提下，解锁嵌入式 UI 布局与状态微核（如 `ui_layout`、`ui_focus`）所需的三大零堆能力。

### 7.1 调用约定与 `Int` 按值（`ByVal`）归一化决策

在 `vouch-vir` 中，`VirType::Int(VirIntRepr::BigInt)` 的默认只读传参模式为 `VirPassMode::ByRef`（因为 Rust 后端将其降级为堆分配的 `vouch_rt::Int`），而 `VirType::Int(VirIntRepr::CheckedI64)` 为 `VirPassMode::ByVal`。在 ISO C11 零堆后端中，两者均映射到 `vouch-c11-abi-v1` 的 8 字节标量 `typedef int64_t <prefix>_int_t;`（且 Route A 同样将 `<prefix>_int_t` 视为值标量）。

因此，Route B v1 定义统一的 C11 标量判定 `is_c11_scalar` 与有效传参模式 `effective_c11_param_mode`（在原型声明、函数定义、调用点、`Checked` 构造器与模式绑定 5 处 100% 一致）：

| VIR 类型与传参模式 | Route B v1 C11 签名 | 入口防御与说明 |
| --- | --- | --- |
| `Unit`、`Bool`、`CheckedU64`、`Int`（`BigInt` \| `CheckedI64`）、`Checked<C11Scalar, P>`（只读 `ByVal` 或 `ByRef`） | `T _vouch_p_<name>`（**按值**） | 无指针间接开销（适配 32 位 ESP32 寄存器传递）；未读取时补 `(void)_vouch_p_<name>;` |
| `Tuple`、`Option`、`Struct`、`Enum`、`List<T>`、`Checked<Composite, P>`（只读 `ByRef`） | `const T *_vouch_p_<name>`（非空常量指针） | 函数入口 `if (_vouch_p_<x> == NULL) { VOUCH_C11_TRAP(); return <zero>; }` |
| 固定值类型（`Unit`/`Bool`/`u64`/`Int`/`i64`/`Tuple`/`Option`/`Struct`/`Enum`/`Checked<Fixed, P>`）的 `InOutMut` | `T *_vouch_p_<name>`（非空可变指针） | 函数入口 `NULL` 守卫；读为 `(*_vouch_p_<x>)` / `_vouch_p_<x>->f`，写为 `(*_vouch_p_<x>) = ...;` |
| `InOutMut` 用于 `List<T>`、`Map<K, V>`、`Checked<List/Map, P>`，或 `DeltaMapMut` / `CowStageMut` | **fail-closed 拒绝** | `C11CodegenError::UnsupportedPassMode`（留待 v2 有界容器） |

### 7.2 Checked 有符号 64 位整数（`Int` / `i64`）与有限位宽信任边界

1. **字面量与范围检查**：
   - `VirExpr::IntLit(s)` 与 `VirPattern::IntLit(s)` 经 `i64::from_str` 校验，超出 `i64::MIN..=i64::MAX` 时 fail-closed 返回 `C11CodegenError::IntOutOfI64Range`；
   - 特别折叠前端解析 `-9223372036854775808` 产生的 `Unary::Neg(IntLit("9223372036854775808"))` 为合法的 `i64::MIN`；
   - 为严格遵循 ISO C11 §7.20.4.1（`INT64_C` 参数必须为无符号十进制常量），发射规则为：`v == i64::MIN` -> `(-INT64_C(9223372036854775807) - INT64_C(1))`，`v < 0` -> `(-INT64_C(|v|))`，`v >= 0` -> `INT64_C(v)`。
2. **零 UB 可移植检查算术（`#ifndef <PREFIX>_I64_CHECKED_ARITH_DEFINED`，仅当模块使用 `Int`/`i64` 时发射）**：
   - `<p>_i64_checked_add(a, b)`：使用 `b > 0 && a > INT64_MAX - b` 与 `b < 0 && a < INT64_MIN - b`（绝不触发有符号溢出 UB）；
   - `<p>_i64_checked_sub(a, b)`：使用 `b < 0 && a > INT64_MAX + b` 与 `b > 0 && a < INT64_MIN + b`；
   - `<p>_i64_checked_mul(a, b)`：按四象限符号分派，显式处理 `0`、正正、正负、负正、负负（含 `INT64_MIN * -1` 与 `-1 * INT64_MIN` 陷阱）；
   - `<p>_i64_checked_div(a, b)` / `<p>_i64_checked_rem(a, b)`：检查 `b == 0 || (a == INT64_MIN && b == (-INT64_C(1)))`（ISO C11 `/` `%` 向零截断，与 Vouch `Int` 一致）；
   - `<p>_i64_checked_neg(a)`：检查 `a == INT64_MIN`。
3. **显式有限位宽信任边界披露**：
   - Vouch 核与前端 `Int` 为数学任意精度整数，而在零堆 Route B v1 中降级为有符号 64 位 `int64_t`；因此形式化证明的性质在运行期遵循 **soundness up to trap**（无静默回绕，任意 64 位溢出/下溢/除零/`-INT64_MIN` 必触发 `VOUCH_C11_TRAP()`）。
   - 该边界在两处同时显式披露：① 生成头文件顶部注释块（当模块使用 `Int`/`i64` 时发射）；② `check_backend_boundary(&vir, VirBackendTarget::C11)` 的 `execution_dependencies` 与 `integer_representation_notes`。

### 7.3 只读 `List<T>` 切片视图与有界循环（`ForList` / `Break` / `Continue`）

1. **切片布局与空指针/空数据防御**：
   - 直接复用 `vouch-c11-abi-v1` 的 `typedef struct { const T *data; size_t len; } <p>_slice_<elem>_t;`（零堆分配、与 Route A 测试向量数组零拷贝互通）；
   - 合法空切片为 `{ .data = NULL, .len = (size_t)0u }`（空 `VirExpr::ListLit { items: [] }` 合法；任意非空 `ListLit` fail-closed 拒绝，避免动态或悬垂栈指针）；
   - 所有切片解引用路径（`ForList`、界内 `ListGet`、`ListContains`、`ListSumInt`、`List` 相等 `==`/`!=`）均检查 `len > (size_t)0u && data == NULL` 并在违规时触发 `VOUCH_C11_TRAP()`（绝不解引用空指针）。
2. **只读容器操作（5 项支持 / 14 项继续 fail-closed 拒绝）**：
   - `ListLen(xs)`：通过 `(uint64_t)(len) > (uint64_t)INT64_MAX` 跨 32/64 位无告警防截断校验，越界触发 `VOUCH_C11_TRAP()`，否则返回 `(<p>_int_t)(len)`；
   - `ListIsEmpty(xs)`：`(bool)(len == (size_t)0u)`；
   - `ListGet { list, index }`：`idx < 0 || (uint64_t)idx >= (uint64_t)len` 返回 `None`；界内时检查 `data != NULL` 后返回 `Some(data[(size_t)idx])`；
   - `ListContains { list, elem }`：有界 `for` 循环，标量直接 `==`，复合类型调用 `<p>_eq_*`（嵌套 `List` 先检 NULL `data`）；
   - `ListSumInt(xs)`：有界 `for` 循环以 `<p>_i64_checked_add` 累加；
   - `ListConcat`、`ListPush`、`ListMap`、`ListFilter`、`ListFold` 及全部 `Map*` 操作继续 fail-closed 拒绝。
3. **有界循环 `ForList`、`Break`、`Continue`**：
   - `ForList` 发射 `for (size_t _vouch_iN = (size_t)0u; _vouch_iN < len; ++_vouch_iN)`（循环变量 `_vouch_i0, _vouch_i1, ...` 函数内唯一，免疫 `-Wshadow`）；
   - 标量元素按值绑定，复合元素按 `const T *_vouch_l_<var> = &data[_vouch_iN];` 零拷贝绑定；`_` 不发射变量，未读绑定补 `(void)`；
   - `Break` / `Continue` 校验 `loop_depth > 0`（循环外 fail-closed 拒绝）；因 `Match` 降级采用 `if`/`else if`/`else`（从不使用 C `switch`），`match` 分支内的 `break` 可准确跳出内层 `ForList`（同时无缝支持前端 `forall`/`exists` 有界量词降级）。

### 7.4 固定值 `inout`（`InOutMut`）降级与防别名规则

1. **读写与转发**：
   - `Assign` 写入 `InOutMut` 参数发射 `(*_vouch_p_<name>) = ...;`；
   - `Call` 传递 `inout` 实参时，若实参为本函数的 `InOutMut` 参数则直接转发 `_vouch_p_<name>`，若为局部 `let mut` 则传 `&_vouch_l_<name>`；
   - 禁止单次调用中将同一可变变量重复传入多个 `inout` 槽位（fail-closed 拒绝），并在后续实参含 `inout` 或 `Assign` 时对前置借用/标量实参执行快照保护，同时 `match` 对可变 scrutinee 先快照再匹配。
2. **明确保持 v2 延后（fail-closed）**：
   - `InOutMut` on `List`/`Map`/`Checked<List/Map>`、`DeltaMapMut`、`CowStageMut`、`@verify` 包装壳、`Map`、`ForMap`、`MapSet`/`MapRemove`、`ListPush`、非空 `ListLit`、`CheckedI128`、`OldBase`。
