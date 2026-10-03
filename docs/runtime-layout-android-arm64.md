# Android ARM64 运行时布局配置

当前实现位于 `09291419/Cpp2IL-development`，用于 net10.0 CLI 的 `dll_il_recovery` 输出。范围是 Android、ARM64、64 位指针、小端。布局检查在元数据和二进制加载后、处理层与方法还原前执行。

## 2026-10-01：共用版本库与旧版布局

2026-10-03 补充：`2022.3.62f2` 已加入精确版本索引，使用 `shared-6ae10fed024f316c`。此前该版本未进入索引，自动回退到只有 35 项的 schema 1 配置，使运行时泛型大小和 invoker 恢复能力保持未知。本次使用该版本本机 SDK 和配套 Android NDK，以 `aarch64-linux-android23`、`IL2CPP_DEBUG=0` 重新编译核验：193 项偏移、结构大小与字段宽度一致，19 项位域位置一致，`InvokerMethod` 的五参数输出缓冲区签名通过 C++ `static_assert`。这不是根据相邻版本号推测兼容。原 schema 1 文件保留供显式配置兼容；未收录版本仍不套用相邻配置。

随后为运行时字段表恢复补充了 `FieldInfo` 的完整成员偏移、宽度和表项大小，重新编译核验 `2022.2.23f1`、`2022.3.62f2`、`2022.3.62f3` 三个 SDK 后，将这三项索引升级为 `shared-262a969d911459da`。字段表步长来自 `FieldInfo.size`；值类型标志来自 `Il2CppType` 的编译器位域记录。没有这些证据的旧配置保持该项恢复能力未知，不能套用固定偏移。运行时表索引按完整声明顺序计算，静态字段和常量字段也占据索引位置；实例访问另行拒绝这些字段。泛型实例使用同一字段定义身份，并替换实际泛型参数，不把运行时字段身份误当成固定的原生字段偏移。

工程已加入 `Cpp2IL/RuntimeLayouts/runtime-layout-index.json`，索引选用 16 份 `shared-*.json` 模板，覆盖 SDK 调查中 26 个经过独立编译验证的完整版本。包含旧版字段语义和扩展物理字段后，按完整配置保守去重；这与调查报告中仅比较原有必需字段所得的 14 组口径不同。目录中保留的旧哈希模板不代表额外版本，当前映射以索引为准。

自动选择先查询共用版本库；未收录时保留旧的精确版本、元数据子版本配置，再考虑 SDK 自动计算。显式 `--runtime-layout` 仍跳过所有自动选择。版本库不进行临近版本或整个补丁分支匹配；`6000.6.3f1` 因新接口表被明确排除，没有添加其适配。

共用模板是 schema 2，读取时检查文件 SHA-256、精确 Unity 版本映射和 SDK 元数据主版本，再绑定本次解析到的元数据子版本及二进制。schema 1 的既有配置仍可使用。

schema 2 保存真实字段偏移和宽度、结构大小、编译器位域证据。缺少的新字段通过语义规则表达，不伪造地址：

- `MethodInfo.klass` 不存在时，允许通过真实的 `declaring_type` 字段取得所属类型。早期类型传播和原生辅助函数分析使用同一接口。
- 独立 `virtualMethodPointer` 不存在时，旧版方法入口来自 `methodPointer`。间接调用识别不再把旧版 `MethodInfo + 8` 的 invoker 当作托管方法入口。
- 初始化成功条件优先使用 `initialized_and_no_error`；旧版根据 `initialized` 与 `has_initialization_error` 组合。只有没有独立错误状态的已验证旧结构使用单独的 `initialized`。
- 构造初始化的“无需继续执行”条件优先使用 `cctor_finished_or_no_cctor`；旧版表达为 `!has_cctor || cctor_finished`。此条件不等价于证明构造函数曾成功执行，不能据此丢弃异常或同步逻辑。

`RuntimeLayoutCondition` 保存条件树并按三值逻辑计算：无法读取的状态仍为未知，已充分确定的短路结果可以返回。它描述提供的运行时状态，不从磁盘初始值推测游戏运行中的状态。现有单字段守卫简化只使用真正的单字段条件；复合条件不会被误降为其中一个字段。跨块复合守卫的进一步语义还原仍需专项验证。

SDK 自动计算也改为自适应探针：通过 C++ 字段存在性检测、`offsetof` 和 `sizeof` 区分真实存在与不存在的字段，再建立相同语义规则。探针强制 Android ARM64、小端、8 字节指针和 `IL2CPP_DEBUG=0`；计算后仍保留原生继承检查交叉验证及失败即停止的要求。

### invoker 签名与运行时类型大小

配置现在还保存 `native_abis["InvokerMethod.signature"]`，由精确 SDK 的 C++ 函数指针类型计算：

- `1`：`void* (Il2CppMethodPointer, const MethodInfo*, void*, void**)`，通过返回值交付装箱结果。
- `2`：`void (Il2CppMethodPointer, const MethodInfo*, void*, void**, void*)`，第五个参数指向结果缓冲区。

不能从 `MethodInfo.invoker_method` 的偏移推导这个值。已验证的 `2020.3.49f1` 与 `2021.1.29f1` 的 invoker 偏移相同，但前者是签名 1，后者是签名 2。未知签名、没有物理 invoker 字段却宣称具备该能力的配置会被拒绝。旧显式配置未提供此能力时保持未知，不能据此展开 invoker；这不影响其原有分析能力。

支持 `Il2CppClass.stack_slot_size` 的 SDK 会导出该真实字段的偏移和宽度。方法分析中，来自已知运行时类型的无符号 32 位读取表示为携带类型身份的 `RuntimeTypeSize(T)`，发射为 CIL `sizeof T`。读取所在版本、字段偏移、访问宽度和类型身份必须一致；不把未知泛型大小算成零，也不将实例大小直接当作值大小。

基于此证据，`memset(&已证明的T存储, 0, sizeof(T))` 可恢复为 `default(T)`，两个已证明的同类型存储之间的 `memcpy/memmove` 可恢复为完整赋值。存储使用显式读写，防止 SSA 将地址获取时的旧值误当作复制时的当前值。存在重叠疑问的固定帧槽、未证明容量的 checked-copy 仍保留原生调用；动态栈区仅在下述独立探测器证明范围内支持。

`RuntimeInvokerRecovery` 已补充五参数 invoker 的受证明展开：依据同一方法身份、调用点实参数组的必达写入、参数表示和结果存储，建立实际托管调用。独立 `DynamicRuntimeBufferProbe` 处理类型大小驱动、用途闭合的私有动态结果区域，并将完整结果复制恢复为托管存储写入。四参数装箱返回形式、未证明的泛型实参表示及开放的缓冲区仍保留诊断。原生 void invoker 的寄存器捕获不会改接为托管返回寄存器；指针截断、覆盖和不重新产生结果的循环重入会拒绝展开。对于元数据解析器已明确替换成 `methodof(M)`、但仍保留原生读取记录的来源，校验 64 位读取证据后采用来源方法身份，不能仅信任目标变量的类型。详细证据及验证见工作区 `09291419/retests/20261001-invoker-frame-proof/`；前一目录 `20261001-invoker-lowering-final/` 保留误拒绝修复前的复测，未发布。

新增验证：98 项布局相关测试通过，其中 26 项用生产探针重新编译全部收录 SDK，与独立调查结果逐项核对。完整 Core 测试 11,444 项通过；最后新增的默认查询优先级用例包含在随后 98 项专项验证中。验证与两个游戏的串行复测保存在工作区 `09291419/retests/20261001-runtime-layout-library/`。以下原有章节中的两份配置、35 个条目及历史测试数量描述的是最初 schema 1 实现。

## 选择顺序

1. 指定 `--runtime-layout FILE`：校验并使用该配置，跳过本地版本库、SDK 查找、编译计算和原生布局推断。
2. 未指定配置：查询 CLI 旁的 `runtime-layouts/`，按 Unity 精确版本、Android、ARM64、实际元数据版本匹配。命中后直接读取布局，不调用编译器；检查可识别的原生类型检查指令是否与布局冲突。
3. 没有匹配配置：用对应 Unity 版本的运行时头文件和 Android NDK 编译器计算布局，再与原生类型检查证据核对。
4. 配置无效、证据冲突、依赖缺失或无法确认布局：以非零状态退出，提示提供 `--runtime-layout FILE`。本次执行不开始方法还原、不输出还原 DLL，也不退回猜测偏移。

本地配置存在但与二进制冲突时直接停止，不尝试悄悄覆盖。输出目录里以前已有的 DLL 不会被删除，判断本次结果时应检查退出状态与日志，或使用新目录。

## 本地版本库

目前收录以下精确版本配置：

| Unity / 元数据 | Android ARM64 配置 | 验证输入 |
|---|---|---|
| 2021.3.56f2 / 31 | `Cpp2IL/RuntimeLayouts/2021.3.56f2-android-arm64-m31.json` | Ant Fight v1.45；111 处原生继承检查一致 |
| 2022.3.62f2 / 31.1 | `Cpp2IL/RuntimeLayouts/2022.3.62f2-android-arm64-m31.1.json` | demo1 的七个 APK 及后续 demo2 样本 |

这里的 `31.1` 是 LibCpp2IL 解析后的实际元数据版本。不会把同一 Unity 大版本、相邻补丁版本或不同元数据版本当作相同配置。

2021.3.56f2 的版本配置此前未持久化到此目录。本次依据 [Il2CppVersions 的精确版本结构头](https://github.com/nneonneo/Il2CppVersions/blob/master/headers/2021.3.56f2.h)，用 Android NDK clang 的 `aarch64-linux-android23` 目标重新计算。该仓库的提取器将零长度柔性数组替换为 `[32]` 以方便 IDA 显示；计算前只将 `vtable`、`vector`、`chars` 三类展示占位恢复为 `[0]`，否则 `sizeof(Il2CppClass)` 和 `sizeof(Il2CppString)` 会失真。原始头、规范化头、提取脚本、LLVM 常量、编译器布局记录及哈希保存在工作区 `09291419/retests/20260930-tower-six/layout-evidence/`。

两个版本的 `typeHierarchyDepth` 分别为 `0x12C` / `0x130`，`interface_offsets_count` 为 `0x12A` / `0x12E`，`thread_static_fields_offset` 为 `0x110` / `0x114`，初始化位域首字节为 `0x132` / `0x135`。不通过更改版本名称复用另一版本的偏移表。原生交叉验证直接覆盖继承深度与继承表；其余条目的依据是精确版本结构定义及目标 ABI 编译结果。

构建和发布时，该文件会复制到 CLI 旁的 `runtime-layouts/`。可通过环境变量 `CPP2IL_RUNTIME_LAYOUT_LIBRARY` 指向其他布局库目录；不设置时使用默认目录。

标准 Unity 运行时在相同精确版本、平台、架构和 ABI 编译条件下可以复用布局。修改过的 IL2CPP 运行时或特殊编译条件可能改变布局，版本号本身不能证明所有字段正确。当前原生交叉检查覆盖继承表和继承深度的访问模式；它不能证明每一个字段都与标准运行时相同。对这类定制输入应提供经过人工确认的完整配置。

## 配置内容及边界

配置包含 schema、Unity 精确版本、平台、架构、指针宽度、字节序、ABI 标识、元数据版本和 35 个布局条目，覆盖当前分析所依赖的结构：

- `Il2CppClass`：继承深度、继承表、接口表及计数、虚表、静态字段、线程静态字段、RGCTXData、初始化字段等。
- `MethodInfo`：方法指针、类、RGCTXData、方法槽等。
- `VirtualInvokeData`、接口偏移表项：成员偏移与结构大小。
- 对象、数组、字符串：头部大小和相关成员位置。

这是当前恢复器所需的运行时布局集合，不是所有 Unity C++ 结构和全部位域的通用描述。游戏托管类型的实例字段布局仍由已有元数据布局系统处理。

位域、数组头和若干底层 ABI 表示暂时只支持当前已验证的形式。配置出现尚未支持的形式会被拒绝，避免仅修改数字而让后续规则继续假设旧表示。

配置中的 `offsets` 数值为十进制字节偏移或结构大小，例如：

| 字段 | 十六进制 | JSON 数值 |
|---|---:|---:|
| `Il2CppClass.typeHierarchyDepth` | `0x130` | 304 |
| `Il2CppClass.typeHierarchy` | `0xC8` | 200 |
| `Il2CppClass.interface_offsets_count` | `0x12E` | 302 |
| `Il2CppClass.thread_static_fields_offset` | `0x114` | 276 |
| `Il2CppClass.vtable` | `0x138` | 312 |

版本库模板的 `binary_sha256` 为空，以便同版本不同项目复用。每次成功选择布局后，输出目录中的 `runtime-layout.json` 会绑定当前输入的二进制哈希。`--runtime-layout` 接收这种绑定后的配置，并检查哈希，防止误用于另一个输入。

布局校验包含必填项、输入身份、大小、字段范围和对齐。显式配置具有最高优先级，其数值的真实性由配置提供者确认；完整性检查不能替代 IDA 等工具的人工验证。

## 自动计算依赖

当前自动计算在本机 macOS 环境使用：

```text
/Applications/Unity/Hub/Editor/<精确版本>/Unity.app/Contents/
  il2cpp/libil2cpp/
  PlaybackEngines/AndroidPlayer/NDK/toolchains/llvm/prebuilt/darwin-x86_64/bin/clang++
```

可用 `CPP2IL_UNITY_EDITOR_ROOT` 指定另一个同版本安装目录。当前实现要求目录路径包含精确版本，以减少误用 SDK；这不是对 SDK 文件真实性的完整鉴定。

编译器以 `aarch64-linux-android23` 目标计算 `offsetof`、`sizeof` 和记录布局。自动计算要求至少两处一致的、寄存器依赖与失败分支目标均成立的继承检查指令序列；冲突或缺少证据都会失败。头文件记录布局和头文件哈希随结果保存。

计算结果保存到当前输出目录的 `runtime-layout.json`，不会自动把未知版本加入公共版本库。加入新版本库条目前，应确认其适用于标准运行时和对应编译条件，并保留来源证据。

## 使用

正常调用无需增加参数：

```sh
dotnet 09291419/tools/cpp2il/Cpp2IL.dll \
  --force-binary-path /path/libil2cpp.so \
  --force-metadata-path /path/global-metadata.dat \
  --force-unity-version 2022.3.62f2 \
  --output-as dll_il_recovery \
  --output-to /path/result
```

显式指定已验证且与当前输入绑定的配置时，在原有命令后增加：

```sh
--runtime-layout /path/verified-runtime-layout.json
```

## 验证记录

- `RuntimeLayoutTests`：20 项通过，覆盖序列化、必填项、配置身份、字段范围、对齐、配置不可变性及原生指令近似匹配拒绝。
- 完整 Core 测试：3,857 项通过。
- 真实 CLI 集成：7 项通过，覆盖无 SDK 的版本库命中、显式配置绕过损坏版本库、库未命中后自动计算、缺 SDK 失败、哈希错误、缺少字段、原生证据冲突。
- 集成日志和结果：工作区 `demo1/semantic-fix/layout-integration/`。

CLI 入口执行严格预检查。现有直接调用 Core 分析 API 的测试和旧 API 保留兼容行为，不应把它们当成已执行布局预检查的 CLI 流程。
