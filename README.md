# Cpp2IL Development

## 项目简介

本项目基于开源 Cpp2IL，研究并实现 Unity IL2CPP 游戏的托管代码还原。它读取原生二进制 `libil2cpp.so`、`global-metadata.dat` 和 Unity 版本信息，重建托管程序集定义，分析原生方法，再生成带有 CIL 方法体的 DLL。生成的 DLL 可以交给 ILSpy 查看为 C#。

当前重点是 **Android ARM64** 的方法恢复：函数范围、运行时与托管类型布局、调用和泛型类型传播、数组与结构体访问、控制流及 CIL 发射。代码库也保留了上游的其他平台和指令集实现；本文描述的运行时布局预检查和下文列出的 ARM64 规则只适用于当前明确支持、已经验证的范围。

还原结果是对原生程序语义的推断。能够生成 DLL，或 ILSpy 能够显示 C#，都不能证明它与原始 C# 逻辑完全一致。无法确认的操作会保留告警或 `Cpp2ILHelpers.NoteDecompilerIssue` 诊断，供后续结合元数据和原生地址核验。

已构建的 .NET 10 命令行程序可以这样处理一组输入：

```sh
dotnet Cpp2IL/bin/Release/net10.0/Cpp2IL.dll \
  --force-binary-path /path/to/libil2cpp.so \
  --force-metadata-path /path/to/global-metadata.dat \
  --force-unity-version 2022.3.62f2 \
  --output-as dll_il_recovery \
  --output-to /path/to/output
```

示例版本必须换成输入游戏的真实 Unity 版本。`dll_il_recovery` 会在方法分析前检查 Android ARM64 运行时布局：优先读取已收录的**精确版本**配置；没有匹配项时尝试用对应 Unity SDK 计算；仍无法确定就停止，并要求提供经过验证的 `--runtime-layout /path/to/layout.json`。如果只希望恢复指定程序集，可设置环境变量 `CPP2IL_IL_RECOVERY_ASSEMBLIES=Assembly-CSharp,GameMain`；其他程序集仍可作为引用，但其方法体会使用占位实现。

## 项目文件结构

| 路径 | 作用 |
|---|---|
| [`Cpp2IL/`](Cpp2IL/) | 命令行入口、参数解析、处理层调度，以及 Android ARM64 运行时布局选择与校验。`RuntimeLayouts/` 保存已验证的版本配置。 |
| [`LibCpp2IL/`](LibCpp2IL/) | 读取 IL2CPP 元数据和原生二进制，建立程序集、类型、方法地址等基础索引。 |
| [`Cpp2IL.Core/`](Cpp2IL.Core/) | 主要还原逻辑：指令转 ISIL、函数范围、CFG、类型与字段布局、语义分析、CIL 发射和 DLL 输出。 |
| [`Cpp2IL.PostProcessing/`](Cpp2IL.PostProcessing/) | 独立的 Roslyn 校验与受证据约束的方法体修复试验；不是默认还原流程。 |
| [`Cpp2IL.Core.Tests/`](Cpp2IL.Core.Tests/)、[`LibCpp2ILTests/`](LibCpp2ILTests/) | 核心分析、指令语义、布局和元数据等测试源码。 |
| `Cpp2IL.Plugin.*` | 构建报告、控制流图、PDB 等可选插件。 |
| [`tools/`](tools/) | 原生地址与 C# 导出、语义审计、ctree 对照和 ELF unwind 核验等辅助工具。 |
| [`docs/`](docs/) | 运行时布局、ARM64 语义覆盖和已验证代码模式的详细记录。 |
| [`StableNameDotNet/`](StableNameDotNet/)、[`WasmDisassembler/`](WasmDisassembler/) | 稳定命名和 WebAssembly 反汇编等配套组件。 |

仓库发布的是源码、配置和文档。大型测试二进制、PDB、元数据样本、生成的测试 oracle，以及 OrbisPkg 的预编译依赖没有上传；本地的 `TestFiles/`、`Cpp2IL.Core.Tests/Fixtures/` 和 `Cpp2IL.Plugin.OrbisPkg/Deps/` 因而可能比仓库检出内容更多。运行依赖这些输入的测试或构建该插件时，需要单独准备相应文件。

## 项目核心流程

```mermaid
flowchart TD
    A[读取原生二进制、元数据和 Unity 版本] --> B[建立程序集、类型和方法地址索引]
    B --> C[选择并校验运行时布局]
    C --> D[确定方法边界并反汇编]
    D --> E[组合指令与调用预分析]
    E --> F[ARM64 指令转换为 ISIL]
    F --> G[CFG、SSA 与多轮语义和类型恢复]
    G --> H[生成 CIL 并写入托管 DLL]
    H --> I[使用 ILSpy 查看 C# 与诊断]
    H -. 可选 .-> J[Roslyn 校验试验]
```

1. **读取输入并建立模型。** `LibCpp2IL` 解析二进制与元数据；应用模型把元数据中的程序集、类型、字段、方法和原生地址关联起来。处理层可在输出前扩充这些信息。
2. **确认布局。** `RuntimeLayoutStartup` 在 `dll_il_recovery` 的方法分析之前检查平台、版本、配置完整性及可识别的原生继承检查。`TypeMemoryLayoutIndex` 建立托管类型的字段布局缓存；具体泛型实例按其类型实参查询，无法证明的开放泛型布局保持未知。
3. **确定原生函数范围。** ARM64 边界探测器优先使用有效且无歧义的 ELF `.eh_frame` FDE，并参考 LSDA；其他情况结合元数据中的方法起点、可达指令和函数序言判断范围。FDE 不会被直接当成独立托管方法清单。
4. **预分析并转换指令。** 反汇编后，先识别安全的组合指令、常量链和调用目标；检查寄存器写入与控制流边界，再逐条转换为带原生地址的 ISIL。调用的参数、返回值和已知辅助函数语义为后续类型推断提供证据。
5. **恢复方法语义。** 为 ISIL 建立控制流图、支配关系与 SSA。多轮分析让字段、数组、集合、泛型调用、结构体复制等较晚恢复的类型信息回流到较早指令；离开 SSA 后再处理局部变量、控制流和仍未解决的操作。
6. **生成 DLL。** AsmResolver 先建立可引用的托管程序集和成员，再把 ISIL 发射为 CIL 方法体，写入 DLL。原生地址映射和诊断会随结果保留；没有充分证据的语义不能仅凭类型强转当作已修复。
7. **检查结果。** ILSpy 将生成的 DLL 显示为 C#，便于阅读和逐方法审计。C# 的形态取决于所生成的 CIL；ILSpy 是查看工具，不负责恢复丢失的原生语义。

本文使用的主输出格式是 `dll_il_recovery`，运行时必须通过 `--output-as` 选择。`dll_il_recovery_roslyn` 是单独的后处理试验：在 DLL 输出之后执行 Roslyn 校验，并且只在证据足够时尝试回填方法体。它不是将任意 C# 文本直接改写成原始逻辑的通用修复器。

## 项目关键技术

### 运行时布局与泛型字段

[`RuntimeLayoutLibrary`](Cpp2IL/RuntimeLayoutLibrary.cs) 按精确 Unity 版本和 Android ARM64 ABI 读取配置，校验文件哈希、元数据版本以及必需字段。未命中时，[`RuntimeLayoutStartup`](Cpp2IL/RuntimeLayoutStartup.cs) 可用相应 SDK 的 C++ 头文件和 Android ARM64 编译器计算 `offsetof`、`sizeof` 等值；配置不足或与原生证据冲突时停止还原。布局涵盖 `Il2CppClass`、`MethodInfo`、接口表、数组和字符串等当前规则依赖的运行时结构。

游戏自身的 C# 类型布局由 [`TypeMemoryLayoutIndex`](Cpp2IL.Core/Model/TypeMemoryLayoutIndex.cs) 单独管理。它区分实例与静态字段、引用类型与值类型，以及开放泛型模板与已实例化类型；字段偏移、访问宽度和具体类型必须能相互印证，才把原生内存访问映射回托管字段。

### 函数边界、指令与调用

[`Arm64FunctionBoundaryProber`](Cpp2IL.Core/Utils/Arm64FunctionBoundaryProber.cs) 结合 unwind 信息和原生控制流限制方法范围，减少把相邻辅助函数或异常清理代码误算进方法体的情况。当前 unwind 信息用于边界和异常证据；原生清理入口还不能普遍还原为完整的 CIL `catch/finally` 表。

[`NewArmV8InstructionSet`](Cpp2IL.Core/InstructionSets/NewArmV8InstructionSet.cs) 先处理 `ADRP` 与后续地址计算、常量链等组合关系，并调用 ARM64 调用预分析，然后生成 ISIL。元数据解析、运行时辅助函数识别和调用约定分析共同约束参数、返回值、间接调用及泛型共享方法；指令证据不足时保留诊断。

### 控制流与语义恢复

[`MethodAnalysisContext.Analyze`](Cpp2IL.Core/Model/Contexts/MethodAnalysisContext.cs) 组织 CFG、支配关系、SSA 和后续恢复步骤。[`PassManager`](Cpp2IL.Core/Analysis/Pipeline/PassManager.cs) 根据分析事实重复执行可能受新类型信息影响的规则，并设置迭代上限。数组访问、集合模式、结构体复制和内存读写等规则以控制流、元数据布局、原生访问宽度和数据来源共同证明语义；晚期复核会再次处理类型信息补全后的操作。

### CIL、地址映射与外部核验

[`IlGenerator`](Cpp2IL.Core/IlGenerator.cs) 使用 AsmResolver 发射 CIL；[`NativeSourceMap`](Cpp2IL.Core/NativeSourceMap.cs) 保存 CIL 与原生地址的对应关系。告警和 `NoteDecompilerIssue` 尽量附带偏移；合成指令只能定位到方法时会标明精度。审计时应把“无告警、无诊断”和“与原始方法逻辑一致”分开判断。

IDA/Hex-Rays **不是日常还原或构建主程序的依赖**。[`tools/ctree-evidence/`](tools/ctree-evidence/) 和 [`tools/unwind-audit/`](tools/unwind-audit/) 中的脚本用于对疑难方法做可选的原生反编译与函数边界核验；普通 `dll_il_recovery` 不读取其 ctree 导出结果。Roslyn 也处于可选的后处理层，主流程生成托管 DLL 仍以 AsmResolver 为准。
