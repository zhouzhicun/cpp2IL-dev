# C# 特征 → IL2CPP 范式 → 已观察变体 → 恢复模块

本目录是模式引擎（`Cpp2IL.Core/Analysis/Patterns/IdiomEngine.cs`）的规格：每一条 C# 语法/运行时特征在 IL2CPP 生成的 C++ 中有固定模板，再经 clang -O2/LTO 变换后形成一个等价类；恢复逻辑按「类型化 SSA 上的 def-use 子图 + CFG 约束」匹配，而不是按指令顺序直译。
「变体」列出的是在案例二进制（Unity 2021.3.56f2 / metadata v31 / arm64）中实证过的形态；「恢复」列出负责的模块。标注「（待迁移）」的是仍为手写匹配、尚未声明成引擎模式的部分。

| # | C# 特征 | IL2CPP 模板（C++ 层） | 编译器变体（已实证） | 恢复模块 |
|---|---|---|---|---|
| 1 | 接口方法调用 `obj.IMethod()` | 扫描 `klass->interfaceOffsets`（`[klass+0xB0]`，条目 16 字节：`[entry-8]`=接口 klass 比较），命中后取 `vtable[0x138+16*slot]`；未命中走 `il2cpp_codegen_get_interface_invoke_data` 慢路径 | 多槽位尾合并（几个查找共用一个慢路径与合流块）；klass 加载块被两个扫描共享；异常路径把无关对象合流进扫描块（垃圾 phi）；泛型接口方法槽位来自 `[methodof+0x50]` | `InterfaceDispatchRecovery`、`MultiSlotInterfaceDispatch`、`DispatchSplitter`、`GenericVirtualMethodDispatch`（待迁移） |
| 2 | 虚方法调用 | `[klass+0x138+16*slot]` 取 methodPtr，`+8` 取 MethodInfo | 尾合并多目标；klass 在 `obj is Derived` 之前加载而槽位属于派生类 vtable（按收窄后的 this 类型重查）；抽象泛型类（`ArrayPool<byte>`）槽位在泛型定义上 | `MetadataResolver.ResolveVirtualCalls`、`MultiTargetVirtualCall`（待迁移） |
| 3 | 委托调用 `d(args)` | `d->invoke_impl(d->method_code?, args, d->method)` | 接收者是 `TryGetValue` 的 out 栈槽（类型晚到）；`as Action` 之后仍用原寄存器（cast 作用域）；形参被复制进其它实参槽 | `DelegateInvokeRecovery`、`CastScopeTypePropagation` |
| 4 | `obj is T` / `obj as T` / `(T)obj` | 类层级比较：`[klass+0xC8]`+深度 `+0x12C`；sealed 类型精确比较 `obj->klass == typeof(T)`；共享泛型 `(T)obj` 比较 `element_class`（`[klass+0x40]`） | 深度检查折叠；值类型精确比较（`obj is bool`）作为拆箱守卫 | `TypeHierarchyCheckRecovery`、`ElementClassCheckRecovery`、`CastScopeTypePropagation` |
| 5 | 装箱 `(object)v` | `il2cpp_value_box(klass, &v)` | 各前驱选不同 klass 的合流装箱（`cond ? (object)d : (object)l`）；klass 寄存器被合并误定型（回退到值操作数类型） | `UncheckedUnboxRecovery`（box 部分）、`PathDependentBoxRecovery` |
| 6 | 拆箱 `(T)obj` | `il2cpp_vm_object_unbox(obj)` + 类型检查 | 检查被内联成 #4 的守卫；`Enum.Parse(typeof(T))` 结果的隐式拆箱；泛型参数 `unbox.any T` | `UncheckedUnboxRecovery`、`UnboxCheckRecovery` |
| 7 | 静态字段 / 静态构造 | `[klass+0xB8]` 静态存储；线程静态 getter；`cctor_finished`（`+0xE0`）守卫 + `il2cpp_runtime_class_init` | init 块被尾复制；方法级 `s_Il2CppMethodInitialized` 全局字节标志（LDRB）+ `initialize_runtime_metadata`；`cctor_finished == 0` 与无关的 `x == 0` 比较尾合并成一个 phi；类静态访问被外提成无名函数（GOT 取 klass→cctor→class_init→读静态） | `MetadataInitGuardRemover`、`Idioms/RuntimeIdioms.ClassInitFlagIsSet`（数据流：`[klass+0xE0]` 读取直接折成「已初始化」常量）、`LocalVariables.PropagateStaticFieldStorage`；无名外提函数：**待做** |
| 8 | 泛型共享 / rgctx | `[rgctx+off]` 取 klass/MethodInfo；hidden MethodInfo 实参 | GOT 地址被外提到循环外并经 phi/备用寄存器（X26/X29）循环 | `MetadataResolver.ResolveMetadataUsages`（phi 网传播）、`GenericTypePreservation` |
| 9 | 数组访问 / 多维数组 | `[arr+0x20+i*size]`，长度 `[arr+0x18]`；矩形数组边界 `[arr+0x10]`、扁平索引 `i*len1+j`、`il2cpp_array_new_full` | 索引预缩放；基址被外提（`arr+idx` 后 `[+0x20]`，索引为字段引用）；**强度削弱的字节偏移归纳变量**（`v -= 4`、`phi(x<<2)`、`arr + v` 后 `[+0x20]`，比较也按字节）；边界检查 + `IndexOutOfRangeException` 抛出块 | `ArrayRecovery`、`MultiDimArrayRecovery`、`InjectedCheckRemover`、`Idioms/ArrayIdioms.ByteOffsetIndexWeb`（整张 phi/拷贝/步进网按元素尺寸重标度，比较与基址和同步改写） |
| 10 | 结构体赋值 / 返回 | `memcpy(&dst,&src,n)`；≤16 字节走 X0:X1，HFA 走 V 寄存器；返回缓冲区 X8 | memcpy 的目标/源是本身就代表结构体的局部（返回缓冲、按引用形参）；帧槽复用 | `MemoryCopyRecovery`、`FrameSlots`、调用约定解析器 |
| 11 | 向量结构体运算（`Vector2/3`、`Vector2Int`） | 标量 C++ 运算 | LLVM 向量化：`FSUB/FADD/FMUL .2S/.4S`；`Dot`=`FMUL.2S`+`FADDP`；`magnitude`=`Sqrt(Dot)`；`Distance`=`Sqrt(Dot(a-b))`；`REV64 .2S` 换序；HFA 参数多余槽位上的无用 lane 运算 | 提升器留 `Cpp2ILHelpers.Simd*` 锚点 → `Analysis/Idioms/VectorIdioms.cs`（`BinaryVectorOp`、`PairwiseDot`、`DistanceOrMagnitude`、`LaneSwap`）；无用锚点由 DCE 删除 |
| 12 | 相邻标量字段成对更新（`a += n; b += n;`） | 两条标量运算 | SLP 向量化：D 寄存器一次加载两个 4 字节字段，`DUP/MOVI` 广播标量，`.2S` 运算后整体存回 | `VectorIdioms.LaneExpansion`（通用两通道展开：字段对/8 字节结构体两分量/广播/按元素标量/REV64 交换，锚定在成对存储） |
| 13 | 结构体字段整体初始化（两个 long 同值） | 两次存储 | `DUP Vd.2D, Xn` + 16 字节 `STUR` | 提升器直接展开为 `Vd_L/Vd_H` 两通道赋值 |
| 14 | 异常 `throw` / `try-catch` | `il2cpp_codegen_raise_exception`；C++ EH `__cxa_throw` / landing pad（X0/X1=异常/选择子） | finally/lock 中的重抛；throw 到 catch 的分支 | `CxxThrowRecovery`、异常落地块处理 |
| 15 | `using` / `foreach` | 枚举器结构体字段内联；`IDisposable.Dispose` 接口分发 | Dispose 扫描与 try/finally 路径共享（垃圾 phi 进入扫描块，区域不封闭——**部分待做**） | #1 的模块 |
| 16 | 常量除法 / `modf` | `smulh/umulh` 魔数乘法；`modf` | — | 提升器 `MulHigh` 助手、`Truncate` 展开 |
| 17 | `switch` 跳转表 | 跳转表 + 外提基址 + 边界检查 `cmp idx,#n; b.hi default` | 基址/表地址经 `adrp/add/mov` 链外提；边界检查落在索引寄存器的**拷贝源**上（`cmp w26,#6 … mov w8,w26`）或与分支之间隔着调度进来的存储；常量查表 `[base+off+idx*4]`（**待做**）。**边界漏识别的后果是灾难性的**：按上限读 4096 条目→假边把状态机无关分支合流→大面积类型污染（z--dE-.Update 2.4 万行/22 条诊断的根因） | `Arm64FunctionBoundaryProber`（`JumpTable` 日志源：`bound -1` 即未识别边界）、提升器跳转表 |
| 18 | 栈保护 | `mrs tpidr_el0; ldr [+0x28]` canary + `__stack_chk_fail` | 帧中有按值传栈的结构体（`decimal`）时出现 | `StackProtectorRemover` |
| 20 | 宽整数字段的子字节读取 `(byte)(f >> 16)` | 移位+截断 | `ldrb/ldrh [obj + fieldOff + k]`（落在 uint/ulong 字段内部） | `Idioms/RuntimeIdioms.WiderFieldByteLane`（按覆盖字段改写成 `(f >> 8k) & mask`） |
| 19 | 相同代码折叠（ICF）/ 冷路径外提 | 多个方法共用一份代码；冷分支成为无名函数 | `@A5E458` 类无名调用 | ICF 已处理；外提函数**待做**（见 #7） |
| 21 | 编译器外提的整函数克隆 / 冷函数（`static` 序列化尾段、按常量特化的克隆 `f(x, 0)`/`f(x, 1)`） | 无元数据指针的完整函数：自带序言/尾声，经栈上「上下文结构体」（异常槽 + `&local` 指针）与调用方交互；末尾 `if (ctx.exception) il2cpp_codegen_raise_if_pending()` | 克隆体紧邻排列，`BL raise_if_pending` 在编译器眼中可返回 → 边界扫描会滑入下一个克隆；预索引保存 `str x22,[sp,#-0x30]!` 与后索引恢复 `ldr x22,[sp],#0x30` 偏移不同名；多路径分支到被剥掉的尾声 | 内联器 `TryInlineOutlined`（不可达强序言截断、保存/恢复按帧偏移归一、被剥指令留 Nop 占位、上限 128） |
| 22 | 经帧指针访问调用方局部（内联后的上下文结构体：`p = &stack[k]; [p+8]`、`&local` 先存入槽位再经 `[[p+8]]` 读取） | 指针算术 + 内存访问 | 地址经寄存器拷贝、`add` 立即数、槽位存取多跳传播；取址会让 SSA 制造「被调方可能改写」的幽灵版本 | `Analysis/FramePointerDereference.cs`（SSA 前前向数据流：寄存器/槽位 → 帧偏移，访问改写为槽位；逃逸分析把不逃逸的取址记入 `NonClobberingAddressTakes`，`SsaForm` 不为其造新版本） |
| 23 | 序列化器对 `ref byte`/`T*` 的偏移读写（MemoryPack `Unsafe.ReadUnaligned(ref Unsafe.Add(ref p, k))`） | 指针 + 常量偏移的 load/store | 基址局部类型为 `Byte&` 等，宽度只在消费方类型上 | `IlGenerator`：`ByRef/Pointer` 基址 + 偏移 → `ldobj/stobj`（`stind.ref`），宽度取期望类型/值类型 |
| 24 | 逻辑非 vs 按位取反 | 标志位/比较结果的 `!x`；`mvn`/`orn`/`bic`/`eon` 的按位补 | 常量传播后 `Not(1)` 若按位折成 `-2` 会把「永不抛」折成「必抛」 | `OpCode.Not` 专表逻辑非（`ConstantFolder` 按 0/1 折叠，IL 发 `ceq 0`），按位补提升为 `Xor x, -1` |
| 25 | 内联体内的接口分发（外提函数体自带 `interfaceOffsets` 扫描 + 慢路径 + 合流块） | 与 #1 同 | 慢路径末尾 `B merge` 是体内前向跳转；若按**调用方**方法范围判定就成了「尾调用」→ `Call @merge + Return`，扫描区域不封闭 | 提升器 `IsOutsideCurrentCode`：内联期用体范围（`_inlineBodyStart/End`）判定 B 是跳转还是尾调用 |
| 26 | `this.buffer[this.pos + k]`（字段数组 + 字段索引） | `[arr + pos + 0x20 + k]` | 字段读被前推进 `Add`（数组与索引都是 FieldReference），基址寄存器还被复用（多重定义） | `ArrayRecovery`：字段数组先落到持有局部再登记外提基址；索引可为整型字段；多重定义的基址按同块内最近定义解析 |
| 27 | `if (o is A a) x = a.F; else if (o is B b) x = b.F;`（同偏移不同字段） | 两次类型检查后各读字段 | 编译器把同偏移的两个读**尾合并**成一次对接口定型对象的读；实现类在该偏移各有不同字段，`SoleImplementorField` 无法唯一 | `RuntimeIdioms.PathSplitFieldRead`：找合流块每个前驱的守卫（唯一前驱以 `IsInst` 结果的空检查分支、且进入边是非空边），把读拆回各路径（SSA 中以 Phi 汇合，出 SSA 后直接多处定义）；为此在 `TypeHierarchyCheckRecovery` 之后再跑一次 `IdiomRecovery` |
| 28 | 数值强制转换 `(int)f`、`(float)i`、`(double)f` | `fcvtzs/fcvtzu/fcvtm*/fcvtn*/fcvtp*/fcvta*/scvtf/ucvtf/fcvt` | 曾被提升为 `Move`，值传递把源类型复制给结果，float→int 之后的整型链全部失型 | ISIL `Convert dest, targetType, src[, sourceType]`；`ValueTransferInferrer` 两端分别定型；IL `conv.*` |
| 29 | 打包结构体的通道读取（`Color32.r/g/b/a`）与整值算术 | 整体按 4 字节整数加载后 `>> 8k`、`& 0xFF` | 显式布局 `rgba@0` 与 `r@0` 同偏移；裸移位后续再掩码；截断前省略掩码的算术直接带结构体操作数 | `RuntimeIdioms.PackedStructByteLane`：偏移+宽度选通道；裸移位让位给掩码；无通道则改读整值字段 `rgba` |
| 30 | 浮点与常量的比较/运算 `f < 0f` | 常量来自 rodata（一律读成 double）或整数立即数 0 | `ldc.r8`/`ldc.i4` 与 F4 局部比较 | `LiteralWidthInferrer`：按并列的 float/double 局部改写字面量宽度 |
| 31 | 32 位整数上的位运算常量 | W 寄存器立即数；或 X 寄存器上对低 32 位做掩码 | 解码器把 32 位位掩码按 64 位符号扩展（`0xFFFFFFFF00FFFFFF`），整条表达式被当成 long | 提升器按 W 目标截断；`LiteralWidthInferrer` 按并列 32 位操作数取低 32 位；`AND #0xFFFFFFFF` 提升为零扩展 Move |
| 32 | 浮点常量赋值/比较 `f = 0f`、`f < 0f` | `movi`/`fmov` 立即数或整数 0 | 整数立即数 0 赋给浮点局部或与浮点比较 | `LiteralWidthInferrer`（Move/比较/算术） |
| 33 | 注入助手的形参 | `Cpp2ILHelpers.Simd*/MulHigh/NoteDecompilerIssue(object…)` | 形参是占位符却被当作原型证据，把 `Vector4` 寄存器盖成 object | 原型推导跳过 `Cpp2ILInjected.Cpp2ILHelpers` |
| 34 | 值类型上的虚/接口方法调用 `enumValue.ToString()`、`struct.Equals(obj)` | `Il2CppFakeBox<T>`：帧上写 klass@0、monitor@8、值@0x10，传 `&slot` 作 this | 头部写成 `Move slot, typeof(T)`，实参 `&slot`（klass 指针被当作对象） | `RuntimeIdioms.FakeBoxOnStack`：插 `Box` 并替换实参 |

## 明确不可恢复（退化输出即可接受）

- 局部变量名、源码写法差异（`a*2` vs `a<<1`、`==` vs `String.Equals` 内联后同形）。
- 内联后的属性访问与字段读取不可区分（语义等价）。
- Disarm 无法解码的编码：目前仅 `REV64 .2S`（已手工解码），其余保持 `NotImplemented` 诊断并带 `offset:`。
| 35 | 常量除法 `n / d`、`n % d` | 魔数乘高位：`smulh/umulh`（64 位）或 `smull` 后 `>>32`（32 位），`[±n] >>s (+符号位)`；无符号 add 形态 `t=n−h;t>>=1;t+=h;t>>s−1`；mulhi 可被多个商共享 | `Cpp2ILHelpers.MulHigh(n, M) >> 3 + (… >> 63)`，`num * 26` 再减 | `ArithmeticIdioms.MagicDivision` + `RemainderFromQuotient`（Hacker's Delight 精确重算验证除数，含负除数） |
| 36 | 小常数乘 `x * 3`、`x * 31`、`x * -7` | 移位加/减：`(x<<1)+x`、`(x<<5)-x`、`x-(x<<3)` | `int num5 = num4 << 1; num6 = num4 + num5` | `ArithmeticIdioms.ShiftAddMultiply` |
| 37 | 64 位常量 / 浮点字面量 | `MOV`(位掩码)+`MOVK` 分块（与无关指令交错）；`MOV Wn,#bits; FMOV Sd,Wn` | 常量错（0xAAAA… 而非 0x2AAA…）、`* 1152385024` | lifter `PendingConstantOf`：块内回溯最近一次立即数赋值，原地并块 / 直接给 `FloatLiteral` |
| 38 | HFA 结构体实参（Vector2/3/4、Color、Quaternion） | S0..S{k-1} 各一 lane；编译器按调度选 `LDR S0+LDR D1`/`LDR D0+LDR S2`、`REV64`、`MOV S1,V0.S[1]` 摆放 lane；只写 x/y 的 `.2S` 运算 + 单独的 z 标量运算 | 调用只读 V0，z lane 运算被 DCE（`Vector3.Scale` 丢 z）；`(Vector3)SimdFMUL2(...)` | lifter `HfaPack{k}` 显式打包 + `LaneAlgebra` 符号化 lane 求值 + `HfaArgument`（整值 / 运算符 / `new T(...)`，Phi 递归下沉到前驱） |
| 39 | 相邻两个 4 字节字段赋常量 `a = -158; b = 1771f` | `MOV X8,#lo; MOVK …,LSL#32/48; STR X8,[obj+off]` 一次 8 字节写 | 第一个字段被写 64 位常量（`Expected I4, got I8`）或丢第二字段 | `RuntimeIdioms.PackedConstantFieldStore`：按字段类型拆成两次写（float 走位模式） |
| 40 | 隐藏缓冲区返回结构体 `return s;` | 调用方传 X8 缓冲区，被调方 `str` 各成员到 `[x8+off]` 后 `ret`（X0 无意义） | `return (T)(nint)intPtr` | `IlGenerator` Return 时装载 `returnBuffer` 结构体局部 |
| 41 | 值类型实例方法 `this.field.ToString()` / `sm.<>t__builder.Start(ref sm)` | `add x0, obj, #off`（栈上结构体可用 `orr`）作 this | `((ulong*)(this+40))->ToString()`、`(nint)&sm \| 8` | `ValueTypeReceiverFieldAddress` → `&obj.field`（ldflda） |
| 42 | 结构体局部 `var sm = new SM(); sm.a = …` | initobj 展开成逐成员零写，死存储消除后只剩未被覆盖的成员零写；`<>1__state = -1` 是对偏移 0 的 4 字节写 | `sm = (T)(-1)`、中途 `sm = default(T)`、一串 `sm.x = null` | `WholeStructImmediateStore` + `StructZeroInitCollapse`（全覆盖→`default(T)`，新鲜局部→删除） |
| 43 | 16 字节结构体值搬运（builder、Vector4） | `ldr/str q`、`ldp/stp q` 半寄存器 | 半寄存器与整寄存器名不一致 → `default` 伪值 | lifter 统一 `Vn_L/Vn_H` |
| 44 | `switch (e) { case A: return "a"; … }` 字符串常量 | 字面量指针表 `[[TABLE + i*8]]`（表项为 `String**` 全局槽）+ 默认 `String.Empty`（`klass+0xB8` 静态字段区），两路 Phi 合流后再双重解引用 | `(string)(0x3AFE768 + type*8)`、`typeof(string)+184` | 待做：Phi 下沉解引用 + 字面量表展开为 `new string[]{…}[i]` |
| 45 | 分支选择相邻两个 int/enum 字段值，再尾合并写入 | `MOVI Vn.2S,#k` / `LDR Dn,[literal]` → Phi → `STR Dn,[obj+off]` | Phi 各来源可能是不同的 64 位位模式；D 局部被标为 Double 不代表浮点运算，不能统一 splat 或丢掉高 32 位 | `PackedLanePhiStore`：验证常量来源及 SIMD 锚点，按前驱顺序生成两个 32 位 Phi，分写相邻字段；0x1DC8608 经 idat 核验 |
| 46 | `obj is int/float/decimal` 的 boxed 值类型测试 | `LDR X8,[obj]; CMP X8,Target_TypeInfo; B.EQ`；后续 unbox 才读数值 | IsInst 结果误定型为值类型，引发 `Expected I4/F4, got O`，并误将类型检查改成数值非零 | `TypeTestResultInferrer`：IsInst 对值类型/泛型返回 object 引用，对引用类型返回目标类型；创建 IsInst 时同步定型，Unbox 语义保持独立；0x20059AC 经 idat 核验 |
| 47 | 多路字符串常量选择，共享一次加载 | 多条 `LDR Xn,[GOT]` 取不同字符串槽地址 → Phi → `LDR X0,[Xn]` | 只支持同一槽的地址传播会遗失一级指针；提前把地址替为 string 导致后续读取被误判为 klass | `LiteralSlotPhiRecovery` 在 GOT 事实完整、第二次直接解析之前生成字符串值 Phi；所有前驱必须有已知字符串槽事实；0x1FDD44C 经 idat 核验 |

48. **ARM64 浮点比较标志**：FCMP/FCMPE 的 N/Z/C/V 按 less/equal/greater/unordered 恢复，不能复用整数减法溢出公式；`Arm64FloatComparison` 用比较和 NaN 自不等测试构建标志。证据 TimeScaleManager `0x1E9A578`，`work/timescale_ida.txt`。
49. **HFA 输入寄存器与标量存储**：入参 Vector3/Color 等各分量分别占 FP 寄存器，SSA 初值的 scalar 使用为字段；完整托管调用参数保留 aggregate。结构体字段起点的单 float 写是 `.x/.r` 写，宽度必须匹配。初始化检查消除遗留的单输入 Phi 作为拷贝穿透，避免重组 fallback 丢分量。模块 `HfaParameterRecovery`、`ScalarStructFieldStore`、`LaneAlgebra`；idat `work/gradient_ida.txt`、`work/baseeffect_ida.txt`、`work/fly_ida.txt`。
50. **间接调用的 HFA 原样转发**：目标从 MethodInfo 恢复后，raw X0–X7/V0–V7 参数列表将被裁剪；裁剪前用 `RawHfaArgumentRecovery` 验证 HFA 每个 lane 都是同一结构体对应字段，保留整个值。证据 `GlobalUnityEngineAPI.Instantiate` `0x109F3E8`、`work/global_ida.txt`；不同来源不合并。
51. **线程静态存储**：`il2cpp_codegen_get_thread_static_data(klass)` 返回独立线程块；字段编码偏移最高位是标签，实际偏移清最高位。普通 static_fields 不使用这一映射，-1 保留无偏移含义；`ThreadStaticFieldStorageTypeAnalysisContext` 隔离两种存储。证据 `Utility.Text.Format` `0x1DF0ED8`、helper `0xB9EF2C`。
52. **HFA 溢出栈参数**：ARM64 HFA 装不下剩余 V 寄存器时整体入栈，后续 FP 参数也入栈；使用真实结构体内存大小向8字节取整（Vector3=16），不能按 lane 数×8。证据 EffectModule.CreateEffect `0x1084790` 的 LineEffect 调用；依据 AAPCS64 §6.8.2 C.3–C.6。
53. **移位寄存器的操作数属性**：Disarm把`EOR W1,W12,W1,LSR#6`的LSR存于Op3ShiftType而非FinalOpShiftType；`Arm64RegisterShift`兼容两处信息，ISIL `ShiftRightUnsigned`生成`shr.un`。LSL保留仿射地址形状；右移显式32/64位语义。`MagicDivision`仅穿透lifter专用SHIFTINPUT整数转换并继续验证整个魔数模式，还原商/余数时重置结果到被除数类型。
54. **数组指针递推**：`phi(array+header+i*size,p+step)`且所有指针使用均为当前元素读写/回边时，`ArrayPointerInductionRecovery`改写为索引Phi与`array[i]`，保留前驱顺序。要求头部偏移、元素尺度完全吻合，无外泄。证据Utility.Verifier `0x1DF1E00`，`work/verifier_ida.txt`。
55. **SUBS别名与循环活跃性**：Rd与Rn/Rm同寄存器时，SUBS须在写Rd前计算原操作数的标志。出SSA后`x=x-1`仍读取x，ReadLocals只排除目标位置；从块尾检查后续使用时，循环回边仍可能读取同块前半段，Simplifier不能把整个起始块预标为已访问。否则会删除计数初值或Phi回边拷贝，产生无warning的死循环。

56. **SXTW整数符号扩展**：`SXTW Xd,Wn`必须截取低32位并符号扩展到64位，即`(long)(int)value`；不能视为Move，否则64位XOR/MUL链可能被误推为I4，连MOVK构造的64位乘数也被截断。独立`Arm64IntegerExtension`；AssetBundleHelper `0x1E04870`经idat核验。数组byte/char等元素内联到算术后，IntegerResultType仍须读取ArrayAccess.ElementType，不能仅识别Local/Field。

57. **LSL的机器位宽与托管IL栈宽**：`LDR W8,[array+0x18]; LSL X9,X8,#32`计算的是64位左移，不能由Length的Int32类型决定。IntegerShiftWidth保留W/X宽度，正常及兜底推导一致消费；IL发射时转换，避免早期cast破坏仿射地址识别。常量折叠按对应32/64位掩码执行。证据0x1E04B4C、`work/asset_mix_ida.txt`；完整生成方法3000例验证脚本`work/check_asset_mix.py`。
58. **IL整数混合位宽**：已还原托管整数表达式两侧为I4/I8时，发射前根据类型提升到共同栈宽（UInt32零扩展、Int32符号扩展），移位计数仍I4；不能直接把I4和I8压入同一个add/xor/div/compare。独立IntegerOperandConversion拒绝引用/指针/未知/浮点，后者仍由原有转换规则处理。

59. **混合UDIV X/MSUB W的余数与枚举选择**：UDIV按64位unsigned商，MSUB W先截取商/乘数/被减数低32位并在32位环中乘减，CMP W的Carry表示unsigned no-borrow，CSEL CC按unsigned less选择。不能统一signed long链或只给返回值加cast。Arm64IntegerArithmetic、四种unsigned比较、IntegerComparisonWidth、UnsignedDivisionEmission共同保留语义。证据AssetBundleHelper `0x1E01D50`；seed=0x8000000000000001/divisor10应选择枚举9，旧输出4294967289。UDIV除数0按ARM返回0。
60. **List.Add容量检查符号性**：`_size < _items.Length`在ARM64常用unsigned Carry分支；CollectionIdiomRecovery在确认同一list的size/items、完整快速写入/慢速AddWithResize两路以及共享merge后接受signed/unsigned同形，避免正确恢复unsigned比较后丢失Add惯用法。

## 61. 大结构体的帧地址与复制版本（实验，snap174–178）
- `ADD Xn, SP, #page; ADD Xn, Xn, #offset`应在SSA前合成为最终帧槽地址；不能把中间地址先解释为某个结构体成员再偏移。跨调用仅保留callee-saved/独立伪寄存器的地址事实，合流必须一致。
- AAPCS64隐藏返回指针X8是调用输入；分析器合成的调用后结构体store必须使用调用前捕获的地址，不能读取已被调用破坏的X8。
- `memcpy(&dst,&src,sizeof(T))`若晚于SSA才改成`dst=src`，必须确保有独立写版本；否则与早期zero-init共享版本会错误常量传播。当前以隐藏返回已知大小、精确复制长度、明确帧槽为证据，在SSA前恢复完整赋值。证据0x1E37700、`work/threecolor_mesh_ida.txt`。
- MOVI零位模式没有唯一托管结构体类型；同一零lane写入Vector4、float等位置不能共享反向推导的一个类型。当前零存储传播仍在处理全量回归，尚未正式验收。

## 62. 原生未使用receiver与按分支装箱（实验，snap179–185）
- memcpy返回X0=dst不能丢掉；若随后被用作实例receiver，只有证明callee在任何读取或控制转移前覆盖X0，才能恢复相容this。Arm64UnusedReceiver采用受限直线指令前缀证明，拒绝保存/读取W0/X0、内存基址X0及早期调用/分支。样本0x1E38EAC。
- 动态`il2cpp_value_box(klassPhi, addressPhi)`不能以地址某个推导类型代替klass。按同一前驱位置配对嵌套Phi，逐分支装箱后合流object；要求每条路径的精确类型一致，不能跨越调用/内存读写等副作用。样本Tools.Json.GetT 0x1E6AC40，`work/toolsjson_ida.txt`。
- Phi只是选择已有SSA值，不是物理栈store；另一个SSA版本地址逃逸不应使无实际使用的Phi循环永远保活。但不能因此全局移除Box地址的帧保护：尚未完整恢复的别名写入仍可能需要它（snap183全量回归已验证，已撤回）。


## 63. 帧地址的读取时间与假盒生命期
- `ADD X1,SP,#slot`只是地址，后续写slot再调用box时应读取调用时最新SSA值；不能绑定取地址时旧值。FrameBoxValueCapture在SSA前捕获call处帧offset，跨块仅接受FramePointerDereference证明一致的X1事实，普通call破坏X1事实。
- 栈上klass/monitor/payload组成的假盒只在header有效期间存在。同一物理slot后来可被scalar覆盖用于真正native box；按slot名字匹配所有消费者会重复装箱。StackBoxEvidence沿唯一Move追地址并核对最近header写，拒绝跨call及不明memory写。证据ResourceCollection0x1CFB428。
- 大结构体by-value参数地址早于字段写时，FrameStructArgumentRecovery在call之前搜集同块最近写；所有scalar/ref字段完整覆盖才生成独立typed aggregate。不得把旧枚举header类型当作当前结构体，也不由padding零写猜字段。证据Iap0x1CE3A2C。

## 64. 从元数据地址Phi加载的动态klass
- `klass = [phi(Double_TypeInfoSlot, Int64_TypeInfoSlot)]`仍是路径相关klass；不能先按复用帧槽的某个旧类型固定为long/Boolean。SsaPathDependentBoxRecovery用元数据全局映射解析每个叶子并与值Phi按同前驱位置配对，在路径上装箱，再合流object。
- 只允许已证实的元数据klass加载穿过纯合流；未知地址、缺类型、类型不一致、多定义或有副作用路径拒绝变换。证据DCGJSON0x2003778：有小数点用Double.TryParse，否则Int64.TryParse，包含无小数点指数文本时也保持原生整数分支。
- `work/check_json_number.py`对实际生成方法验证3000例返回类型和值，使用CLR parse及受控字符串提供器。与mesh/算术行为测试一样，它验证提取的具体路径，不能替代完整应用验证。


61–64验收状态更新：上述模块及门槛已随snap192通过三次全量一致性与逐文件无回增检查（1650→1310）；Core203/203。61/62标题中的“实验”保留为历史记录，以本更新为准。SIMD零传播仍在SSA早期执行；Box物理栈逃逸保护保留、死Phi不作物理写保护；BoxValueRecovery启用。整体还原仍未完成。


## 65. 整数寄存器中的小结构体值
- ARM64小结构体可以作为整数位模式在W0/X0返回。Color32的UBFX/MUL/BFI/BFXIL产生4字节结果，IL必须构造value type而不是`(Color32)int`。PackedStructValueEmission基于真实unboxed大小与字段offset，支持1–8字节且所有字节由整数字段覆盖的结构体；来源至少具有目标位数，拒绝引用/浮点/未知来源与未知布局。
- 存在完整整数overlay时直接写该字段（Color32.rgba）；否则逐字段按offset右移并截取，来源只求值一次。用默认初始化后按值返回，不借助指针强转，也不变更结构体字段布局。idat证据`work/color32_return_ida.txt`，0x1E376B0。
- 返回前`MOV X0,X8`可能把托管返回类型反向传播到整数OR的目的变量，造成算术指令直接写struct。PackedStructResultRecovery在最终发射前把纯整数计算写独立scalar，再构造原typed local；保留原有struct消费者。未知/引用/浮点算术不处理。证据`work/color32_or_ida.txt`，0x1E3ADE0。
- Core含真实CLR生成程序集的4/8字节位模式核验及拒绝边界；`work/check_color32_return.py`提取两个完整导出方法，各3000例按原生位指令对照，方法体仅改名，无算术替换。


65验收更新：snap194三次全量一致，逐文件无回增，1310→1240；ThreeColor/TwoColor均0警告。Core217/217，两个完整Color32生成方法各3000例通过；仅确认已核验路径与IL栈类型，不代表整个Unity渲染功能已执行验证。


## 66. 二维数组的固定行与字节偏移
- `array + 32 + ((row * length1 + col) << 3)`对应64位平台的引用元素T[,]；bounds指针在array+16，每维length/lowerBound共16字节。RectangularArrayAddress保留同一数组的length事实，支持row0直接常量偏移、row1省乘法、纯乘积和一般row/col。copy传播后的数组FieldReference仅匹配同一字段及同一实例（static例外）的已捕获数组局部。
- 新RectangularConstantRow分解`length1 * 系数 + 常量`，支持嵌套shift/mul/add、无损AND及可证明精确整除的logical right shift。OR只能在系数保证的低零位与常量位段互不重叠时视作相加；重叠位、奇系数除2及显式32位左移拒绝。样本0x1D61F78：row14采用MUL X、LSR X、BFI X组合。
- GetValue/SetValue使用确切Int32行列索引重载；SXTW的Int32→Int64索引仅剥离这次已证明扩展，不将未知64位索引随意截断。循环执行pass时复用已有GetLength结果，不能丢掉上一轮恢复的length事实。

## 67. 字符串常量槽与元素地址的合流读取
- `phi(literalSlot, computedElementAddress)`后统一LDR时，常量槽分支必须先加载字符串，元素分支也必须先读取，然后合流值。不能把一个分支替成string后让另一个仍带地址。MixedLiteralPointerLoadRecovery在literal-slot元数据事实尚存时做这个变换；仅处理返回String、前驱单successor、合流load前只有Phi/Nop的情形，拒绝跨副作用/关键边和未证明metadata常量。
- 证据GameFrameWorkLang.Get0x1D61610、`work/lang_md_get_ida.txt`。Get生成方法3000例覆盖有效行列、语言fallback及空串分支；不将此核验扩大解释为未知异常helper语义已修复。
- 初始化验证`work/check_rectangular_init.py`独立解释idat指令与外部chunk，读取原ELF的18×5长度向量，与生成cctor的全部90格逐一比较；元数据字符串前导空格必须保留，不能对IDA注释literal部分使用strip。


66–67验收更新：snap197全量三次一致且逐文件无回增，1240→1138，GameFrameWorkLang86→0；Core235/235。Get3000例、完整18×5初始化90格独立原生对照通过，保留原生字符串前导空格。正式已同步。

## 68. ARM64 调用预分析与 PLT 名称/ABI 签名
- 顺序为函数指令读取、组合地址预处理、调用目标识别、ABI 参数约束、原有 SSA/metadata 恢复。目标可来自 BL 地址、PLT/GOT 重定位或直线区间内可证明的 ADRP/ADD/LDR/MOV；事实不能越过合流入口、调用、寄存器覆盖（含W/X别名与LDP第二目的）和指令地址断层。
- PLT 的 BR 必须使用该桩 LDR 加载的寄存器；建立 PLT地址→Import符号→已知原型映射，显示改名只是这个映射的呈现。未知和可变参数 Import 不猜原型。已知GOT间接内存函数可复用 MemoryCopyRecovery。
- 原生指针原型只提供 ABI 位置，不提供 managed pointee 类型。不能把 void* 强制成Object，也不能在 runtime klass/boxing 事实未建立前强制推导所有托管接收者；snap199因此回归，已撤回。签名提前绑定，托管源类型在既有fixpoint中传播。

## 69. 结构体整体传参与嵌套指针的部分访问
- 16字节非HFA参数占两个通用寄存器。签名与真实 LDP 两lane同时成立，且到调用之间没有覆盖/存储/调用/分支入口，才可把未变的完整存储恢复成单个参数。synthetic whole-value load不标成原生8字节单lane。
- 独立保留原生 MemoryAccessSize；访问宽度等于指针大小，嵌套offset0字段路径唯一、尺寸吻合且leaf确为IntPtr/UIntPtr/byref/pointer时，才把部分访问解析到该leaf。HFA首lane不使用本规则，完整aggregate读取也不下降。
- idat证据 `work/video_serialize_ida.txt`：GetReference<byte>前LDP X0,X1读取完整Span；advance单独加pointer并减length。`work/check_span_advance.py`执行实际导出32段连续更新，每段3000例，只验证该片段，不宣称完整serializer/异常分支已恢复。

68–69验收更新：snap202三次全量872份C#字节一致，1138→961且逐文件无回增；Core263/263，历史行为验证和32个Span更新片段×3000例通过，正式产物已同步。剩余Ref/Object及地址+长度构造Span需要独立证据，不能从同源LDP规则直接外推。

后续架构方向（尚非已实现功能）：识别pass应声明前置事实/产出事实并保留native证据，允许调用签名、类型、字段相互促进直到稳定。ISIL成熟度应按事实维度记录；无法证明时保留未知，警告数量只作为一个回归指标。

## 70. 由 Span 字段操作提升为 Slice / Length
- 在SSA仍保留唯一def和Phi来源时匹配同一Span的pointer+start与length-start。byte/sbyte元素才允许未缩放指针加法。两个结果各只有完整配对写入这一用途；用途检查须包括MemoryOperand/FieldReference/AddressOf中的嵌套引用。
- 需要unsigned范围比较（或start=1的非零长度检查）、成功边和System.ThrowHelper.ThrowArgumentOutOfRangeException失败边；checked length与pointer不得来自陈旧块，运算到写入之间无调用/额外写入/多入口。规则在原运算处产生Slice值，在原存储处写回整个Span；原有guard/异常路径保留。跨块合流且不能证明来源对应的更新留待后续。
- Slice匹配完再恢复_length的getter语义，避免过早丢失guard字段事实。ISIL Destination只描述普通可赋值变量，不能单靠它区分字段读写；必须按真正source操作数和写入位置排除。字段写入保留。
- snap206候选：38处Slice、277项Core；实际导出38个Slice核心片段和31个完整计数更新片段各3000例，用真实CLR Span核对bounds、alias、length及计数溢出。ThrowHelper为测试替身；不据此宣称整个serializer或外部异常helper全部正确。回退点为snap202不可变归档，详见根目录进度总结6.16。

70验收更新：snap206正式已同步。三次872份C#字节一致，961警告无回增，Core277/277。12组行为验证通过，覆盖38个Slice核心片段、31个完整计数更新片段和10个未提升的advance片段；_pointer167→91、_length306→49。完整源码回退归档snap202已验证并保留。跨更复杂合流、地址+长度构造及全部异常/外部callee语义仍待继续。


## 71. raw调用参数中的双通用寄存器聚合值
- 前置事实：唯一/已解析托管签名、AAPCS64参数槽和9–16字节非HFA值类型完整布局。必须在raw X0–X7/V0–V7槽被裁剪前保留两个scalar值，再按metadata字段路径建立typed aggregate。参数位置由ABI计算；不匹配任何业务名称、地址、字段名或固定样例。规范来源：[Arm AAPCS64](https://github.com/ARM-software/abi-aa/blob/main/aapcs64/aapcs64.rst)，复合类型参数分配规则。
- 当前支持每个8字节lane起始位置恰有一个整数或原生指针leaf，允许嵌套包装与padding；所有托管字段均要覆盖。packed多leaf、未知大小、重叠、floating bits、托管引用、stack参数保持未识别。GenericInstanceFieldLayout使用自然对齐，泛型显式Pack必须拒绝；已恢复为完整aggregate/其他非scalar的来源不能再按原始机器lane解释。
- 产出是独立值及完整字段写，消费者实际使用这个值；不是把指针cast成整个struct。Convert按元数据width截断并保留native指针位模式，后续参数仍映射正确。不要在组装前写Move value,0让旧SSA把可变struct当不可变零常量。该旧常量传播限制尚未全局修复。
- 末期未定型地址加减整数字节偏移可定型IntPtr；不能把偏移当元素数量、把两个指针差当地址、覆盖已有类型或提前干扰字段/数组识别。
- 验证须同时检查两lane的活跃性、field写不被常量传播抹掉、真正call参数、类型/布局拒绝边界与实际执行值。snap211 Core299/299；21处实际导出组装×3000例通过，另12组行为验证通过。全量三次一致，961→940且逐文件无回增，正式已同步。原生idat仅作验证证据；当前还原的存储写未来只有在证明ctor/API效果和异常行为后才可继续提升。


## 72. 显式双lane值与构造调用前的依赖就绪
- 已知唯一托管目标必须在ABI槽裁剪前保留多lane值。PackIntegerPair(dest, type, low, high)表达完整值，类型只向dest传播，low/high必须同时参与SSA保活和版本选择；不得把一个scalar生产者当成整个struct。
- 当low/high某一项已表示完整同型值，只按该lane的元数据路径取字段；另一项仍以其自身SSA值为准。恢复不能直接复用整个旧值而忽略高lane修改。
- newobj与稍后ctor融合会提前消费参数。任何字段组装的恢复都必须检查实际IL求值位置：只在定义支配分配、输入稳定无逃逸、布局和输入没有原生指针风险时移动纯组装。别名局部本身若仍在分配后定义，移动根生产者仍不足。无法证明时保留未识别证据。
- 存储来源与值类型分类正交。SP/FP派生地址证明栈来源；分配器返回值及其别名证明堆来源；值类型字段可嵌入堆对象。构造函数本身不证明分配行为。
- snap215验证：318 Core、14组生成行为验证，39组装×3000、真实构造调用×3000并有失败版本负对照；三次872文件一致，940→922，实际诊断/ helper/THREW均0。测试类名与Unity样例仅作验证，不能进入识别条件。


## 73. 帧内成对存储的完整值捕获
- 不能仅凭栈/堆区别值类型与指针类型。先用SP/FP规范化证明地址来源，再用真实写宽、相邻偏移、同一原生指令和已知托管消费签名证明存储的具体值类型。
- 同一STP的两个8字节通用寄存器写入，在SSA前产生PackIntegerPair(frame, type, low, high)，以写入时刻捕获源值；签名给frame定型，不反向把low生产者推成整个struct。保留第二raw槽，未知宽度/重叠/逃逸/控制边界须保守停止。直接native target操作数可能仍是Immediate，应读取唯一PreResolvedMethod证据，不能随意从同地址候选中选一个。
- MemoryAccessSize必须覆盖StackOffset与MemoryOperand；缺失证据不能用寄存器名称或应用字段大小补猜。当前支持范围仍限制为每个8字节lane开头一个整数/原生指针leaf、完整无重叠布局，允许嵌套。
- 后续LowerPacks能恢复字段写，完整值与独立lane混合时仅提取对应leaf。通过完整源值折叠回整体复制需要另行证明各lane同源且期间无变化，不能因为类型名称相同就省略。
- snap220验收340 Core/16行为组，真实X/W编码验证宽度边界；7个实际帧内复制区间和7个嵌套值组装区间各3000例通过；46参数组装片段通过。三次872份C#一致，922→915且逐文件无警告回增，正式已同步。整体方法语义仍需继续成熟，下一重点为条件边常量事实进入Phi。


## 74. 按控制流边证明Phi输入常量
- 原生代码可复用刚被条件分支证明为0的寄存器，而不再发出MOV 0。若空边仍以原对象变量进入Phi，任何输入驱动的类型传播都可能把另一边的整数结果推成对象，后续合并还会覆盖对象引用。
- SSA类型传播前建立每条边的常量事实；汇合取交、定义使旧事实失效、循环迭代到固定点后才替换Phi的对应predecessor输入。仅整值相等成立的边产生事实，非相等边不能赋该常量；Not只在可追溯到比较的布尔链上反转。SSA局部一旦多定义、被取地址或字段可变，不能套用不可变值事实。
- 必须保留比较宽度。CBZ Xn可证明64位为0，CBZ Wn只证明低32位；不能用后者推导整个指针为null。当前规则接受完整64位比较，窄位宽留待独立扩展证明。任意名称/常量均可，不能按业务场景识别。
- 常量成熟后，下游必须同时支持Local与Immediate形式的Phi输入。地址恢复仍要求同一有效映像地址及唯一SSA定义，不得因操作数形式变化丢失metadata guard或把地址当普通对象。
- snap222：新增23个Core，合计363通过；17组实际行为验证，新增空分支8字段×3000通过。三次872文件一致，915→863，无文件警告回增或实际诊断/helper/THREW。统计不能代替未覆盖方法的语义证明。


## 75. 地址来源、托管类型与原生scalar传输分离
- ref byte只描述托管视图，不证明LDR/STR的宽度。类型为值类型也不证明位于栈，指针不证明目标在堆；来源需由SP/FP、分配返回值、对象/数组字段路径和别名证明。ctor只能提供初始化及接收者类型证据。
- scalar机器访问必须保存实际字节数、W/X结果宽度、signed extension、FP寄存器类别及acquire/release。先规范帧地址，再把已知primitive/enum指针且无索引的访问提升为显式ReadMemory/WriteMemory，之后字段解析不得重写成primitive内部字段。未知对象/aggregate/索引或SIMD宽访问不得套用本规则。
- W写入零扩展到X：LDRSB W先在32位内符号扩展，仍不代表64位有符号扩展；LDRSW X才是完整Int64。读取的native结果和消费者的托管类型分别建模，已知Int32参数或字段执行低32位截断，其他64位使用保留原值。
- 零/非零偏移统一按原生宽度ldind/stind，byte缓冲区使用unaligned，ordered保留volatile前缀。窄store只写低位；整数和浮点之间的同宽copy保持位模式，必须与SCVTF/FCVT等数值Convert区别。Memory-write语义要同时进入SSA依赖和复制传播屏障，不能只接发射器。
- snap226：53个新增Core，416通过；9种整数读取/4种写入、2种FP访问与4种bitcast在CLR各3000例；新增实际生成的buffer读写片段并复跑历史17组。三次872份C#一致，863→795，无文件回增或实际诊断/helper/THREW。剩余ref合流和type-handle未知不可由零警告推断正确。


## 76. 已知类型的句柄消费与指令读写契约
- IL2CPP runtime class pointer、CLR System.Type对象和RuntimeTypeHandle是不同表示。已恢复的精确类型值进入已知RuntimeTypeHandle参数/返回/存储位置时用ldtoken；普通typeof表达式才再调用Type.GetTypeFromHandle。不能把所有metadata指针统一替成0或System.Type对象，也不能把一个对象的静态class bound当作动态精确类型。
- 每个新ISIL操作都必须声明真实输入与定义位置。Convert的类型op2/op4不是数据依赖，但op3是；NewArr定义op1，读取op3长度。Throw和IndirectJump读取控制转移值。漏记依赖会让正确的Phi降级copy被删除，即使发射代码本身支持该操作，且最终没有ILSpy警告。
- 检查多轮转换应记录首次丢失语义的阶段：本轮原生双ref返回→SSA Phi→退出SSA两条copy均正确，Simplifier首次删除慢分支copy。修复通用依赖契约后，后续原指针转换和实际消费自然保持两条来源，不需要按serializer或C#文本补丁。
- snap228：新增28 Core，共444；20行为组；完整泛型类37方法×4类型核对类型身份，11实际ref合流/字符串片段×3000×2验证不同缓冲区与UTF-16内容。三次872文件字节相同，795→678，无文件回增/实际诊断/helper/THREW。计数不能代替未覆盖路径证明。


## 77. 类型、存储位置与实例字段地址
- 值类型可以出现在寄存器、栈、对象字段、数组或装箱存储中；指针/ref可以指向栈、堆或静态区。class值是对象引用，ref class则指向保存引用的槽位；对后者要先加载引用，不能直接按对象字段偏移解释。ctor说明初始化，memset说明字节写入，均不能单独证明分配。
- 已知对象引用＋精确元数据offset，或显式结构体地址＋unboxed offset，可提升为AddressOf(FieldReference)。只接受唯一覆盖目标字节且字段恰从该处开始的布局；普通值局部不自动取址，未知/动态/字段中部/重叠/泛型重新布局需要各自的证据。本轮不推断嵌套字段链或数组元素。
- 在SSA类型/字段固定点中先解析地址，再传播调用签名；消费者可保留既有ref object/raw地址视图。目标位置由字段身份表达，调用效果仍由原操作表达，不能把原子helper换成普通赋值。实例、类型、字段名与业务地址都不参与识别。
- 地址表达式本身有依赖：&obj.field读取obj；&array[index]读取array与index。清理阶段只看顶层操作数，会把唯一对象快照删掉并留下default owner。无法安全替换嵌套owner时必须保留其定义；本轮snap229→230的负对照证明警告数相同也可能有严重行为差异。
- snap230：678→571，三次872文件一致，469 Core、22行为组。49个实际原子更新体随机与并发核验，布尔写入覆盖回调异常/次序，Serialize头部对象捕获纳入17字节写入核验；测试CLR头、框架替身及ref声明语法适配均记录，不等于完整应用运行正确。


## 78. 数组内部地址、值类型receiver与边界证据
- 元素为值类型不说明存储在栈上。已知数组中的值直接作为实例方法receiver时，ARM64常通过ADD传元素地址，并不先LDR取值。托管签名给出referent类型，不能把该地址producer定成byte/int等scalar；需结合来源、布局和实际用途。
- 数组头为4个目标指针字节、length在3个指针偏移处；只有已知SzArray和可确定的元素大小才使用此布局。nativeWidth ADD/SUB/MUL/shift形成字节偏移表达式，必须精确等于header+checkedIndex*size，才可变为AddressOf(ArrayAccess)。动态index需要同宽unsigned边界比较，不能提前截断高位。常量index须由length下界证明。
- 成功边支配地址producer、comparison也支配producer，保留guard和失败边。支持同源数组复制、length复制/整数转换/Phi循环，循环必须有ground来源；被取址或多重定义的槽不作为稳定值。逐个实际reader验证ref/值类型instance类型，拒绝未知用途和地址逃逸；原始调用多余的寄存器尾槽不算实际参数。
- 不能用格式串、方法名或推测算法替代语义证明。测试样例存在constant-index重复循环，应该如实还原；有限轨迹测试保留原控制流，只在32次Append后用测试异常截断无限执行，并观测实际读取字节，防止format忽略数字而掩盖错误index。
- snap232验收537警告、512 Core、24行为组，3×872文件相同。Core实际生成IL覆盖byte引用修改与64位越界拒绝；完整int[]格式化在CLR运行；其余数组循环只验证提取区域，外部hash/file调用没有纳入。32位平台与完整导出DLL运行仍未在本轮验证。


## 79. Box读的是存储值，不能把未知栈槽当object
- 原生value_box(type,&slot)与托管box T(value)的边界不同：先确定调用时槽内的值，再执行装箱分配。Box已有类型不说明整个物理槽在方法内始终是该类型；帧复用应由具体SSA写入版本说明。
- 当唯一且支配的native帧写入具有精确宽度、其常量来源没有更早的窄写，并排除逃逸/重叠/多定义/旁路后，可直接形成typed Box常量。1/2/4/8字节的低位与符号必须显式保存，浮点立即数按位解释；未知宽度不能从Box目标倒推。底层枚举整数表示决定IL栈宽度，枚举token决定boxed运行时身份。
- 复制链每段的定义都应支配自己的使用；若中间步骤是原生访存，要保留该步骤的捕获和截断含义。无证明的间接写入或其他帧地址逃逸不能默认为不影响槽。typed值与立即数使用相同的稳定性原则，不能用常量传播抹去潜在修改。
- snap234：537→509，Core547，25行为组，3×872文件一致。Core实际执行15种装箱表示各128种位模式；导出类14个完整方法的异常分支各3000例检查盒内UInt16、format与异常消息、buffer/position无提前修改。CLR头与元数据由测试提供，普通writer全路径和整份DLL执行没有在本轮证明。


## 80. HFA完整成员与地址来源（snap236实验，未验收）
- ABI布局与存储位置分别证明。HFA识别先于size<=8的整数聚合捷径；全部叶成员必须同种Single/Double且1–4个，真实布局连续，嵌套对齐等于base scalar对齐。整值与各scalar lane独立表达，无法匹配高层构造/运算也不可丢弃其余成员。
- Array pointer转index需要先证明所有reader有精确宽度和完整字段路径；某个外层字段能匹配不说明其余嵌套访问能匹配。unknown/partial/overlap/escape时保留原pointer web。负偏移以精确整数除余定位前一元素，不用浮点floor。
- 栈槽被callee签名识别为结构体，仅说明该区域有结构体视图，不说明每一写入都是整值赋值。首字段与整值都位于offset0，必须用原生store宽度区别；当前snap236仍有此缺口，不能验收。详见work/next_warning_analysis236.md。


## 81. ABI分量、存储身份及新语义节点的控制流契约（snap246）
- 字段offset0与整值首地址相同，必须结合native传输宽度、source scalar类型、元数据唯一字段路径才能区分。结构体可在寄存器/栈/堆对象字段/数组/装箱中，指针可指向所有这些存储；不能用值类型/指针类型直接分类栈和堆。
- HFA在整数size捷径之前分类，递归证明1–4同种Single或Double叶成员及布局；整值holder独立于FP lane。Pack/Extract保存所有来源，晚解析的BL/BLR必须在SSA前先定义返回候选，签名明确后绑定到新结果，不能使用旧FP寄存器的值。已证明noreturn没有返回候选，未知仍live不得用猜测值替代。
- 嵌套成员需要地址准备。CFG结构EntryBlock不输出IL，实际准备应放到可执行的入口边；Phi输入按前驱位置对应，插入prologue时保持序号并刷新dominance。仅检查ISIL有赋值不够，必须真实生成并执行IL来发现未发射的定义。
- 值复制与地址复制不同。明确取址或字段写入可改变struct storage，却不构成顶层local SSA重新赋值，因此SSA和post-SSA都不能把两份值内联成别名。所有定义均为取址/地址复制的local是address holder；receiver表面类型不构成存储来源证明。当前保护以显式地址/字段store为边界，不声称解决全部隐式mutable receiver。
- 新合成操作要同步维护纯指令和控制流消费者。ReadCallResult不读取旧FP寄存器；其producer身份与lane索引是约束。call后原生跳转目标分块会额外产生纯候选块，lookahead只可忽略完全由候选组成的块，native Jump/Nop仍按原预算计算。栈检查跨候选时必须确认同一producer，不跨额外计算/不同调用/有值返回。
- 91个新增Core测试与2组新增导出代码行为验证（合计638/27）覆盖所有分量、后续参数、可变值复制、Phi入口及控制流拒绝边界；3次872文件一致，509→453，无逐文件回增/实际诊断/helper/THREW。测试的元数据、max-stack及框架callee适配不表示整份应用恢复完成。


## 82. 地址表达式的快照与数组游标递推
- `saved = [base + index*scale]`保存的是读取时的值。memory没有被写入，不代表表达式仍等价：base/index/字段owner/array local的重新赋值同样使后续求值不同。普通`copy = source`也有相同依赖。先分析全部可达路径，再进行替换；任何失效路径到达汇合点，都要保留旧快照。
- 当前操作先读后写，因此替换可发生在失效指令的读取位置，不能发生在其后的使用；循环回边可能将失效状态带回读取点。只检查单条基本块或按遍历顺序边走边改写不够。
- 数组地址的内存归属不是元素语义证据。需要数组类型、准确header/元素步长、Phi来源和全部读写宽度。ARM W算术可证明32位index，明确32→64扩展可保留index；未知64位算术不能等同处理。
- 只有完整元素读写、步长为元素大小整数倍、无ordered访问与地址逃逸时，才能整体改为index递推。正向/反向与Add/Subtract是同一规则；业务名称、算法、固定地址均不参与。
- snap248以真实生成IL和完整导出方法验证时序及别名；35新增Core（673合计）、28行为组、3×872一致，453→434。零warning之后仍要检查真实receiver、字段身份、异常和外部callee语义，不能把缺失值静默补成null当作恢复成功。


## 83. Receiver身份与存储来源必须有各自的证明
- 数组是System.Array/Object的实例；接口实现和泛型擦除会使静态关系不完整。不能因receiver看似foreign就替成null。native incoming X0在所有路径中先被覆盖且从未被读取/保存，才可能是编译器遗留的死参数；直接helper、尾调用和switch路径也必须纳入证明。
- “附近CMP给了一个entry count”只是跳转表线索。需要无符号上界与正确分支方向、无绕过guard的入口、下标未改写、W比较到X地址的高位明确、表和base的支配定义、真实entry宽度/步长与全部目标；signed上界不能排除负数，猜测扫表不能用于丢弃receiver。
- 接口声明需callvirt；结构体receiver应保留地址并constrained调用。参数的地址用ldarga，local的地址用ldloca，value-type this已是地址。把参数错当影子local会产生零warning但实值错误，必须执行生成IL验证。
- 引用字段元数据可纠正旧scalar猜测，但要检验完整copy web的唯一定义、native宽度和所有用途。引用快照是读取时的值；后续源字段改写不能把旧receiver换成新值。未知/mixed/partial/byref逃逸不提供这种证明。
- 值类型/引用类型、存储来源、值或地址、生命周期是不同维度。结构体可以在寄存器、栈、堆内字段/数组/装箱中；指针/ref可指向栈/堆/静态存储。同一SP offset也可能被多个不同时期的结构体复用；ctor证明初始化类型，不能单凭它判定分配位置或覆盖此前生命周期。
- snap253：64新增Core，737合计；30行为组、3×872一致，434→430。完整数组helper与reverse真实执行，pool只验证真实getter/构造片段；剩余frame owner/聚合返回/数组store缺口明确保留，零warning不等于完整方法正确。


## 84. 聚合返回的存储必须在字段推断和SSA之前确定
- ARM64 BLR/BR的目标若能由MethodInfo/RGCTX和所有来路一致性证明，应在ABI选择之前绑定准确方法。泛型方法上下文可能没有独立native address；这不否定已经证明的托管签名。返回值超过普通寄存器聚合范围时，X8指向的存储才是后续原生load的来源，不能只给X0创建一个不相干的局部。
- 原生CFG必须遵守已知不返回调用边界。凭空穿过raise/unwind调用进入landing pad会让从未初始化的callee-saved寄存器加入汇合，错误丢掉后续元数据证明；但不能根据“看似异常的函数名”任意删边。
- 多条native lane load/store只有在宽度、同源、完整连续覆盖、非重叠及无干扰都成立时才是整值赋值。SIMD lane宽度与scalar load扩展方式是不同证据；缺scalar descriptor不能否定已有明确Q分量宽度，也不能把完全未知宽度当成已知。
- 整值赋值必须同时结束内部字节槽的旧版本。只定义base slot而保留field slot的旧0，会让SSA/常量传播把真实对象变成null，甚至让循环Phi所有来路都成为0。覆盖的槽需参与定义点/Phi/重命名；已知宽访问从写区前开始而重叠，也不能保留旧值。
- 同一帧offset可以先保存Enumerator<Wrapper<T>>，再保存Enumerator<T>或另一个结构体；唯一发现的布局也不能跨越未来定义反推过去用途。ctor、返回存储、字段/数组内部地址都应按各自地址来源和生命周期关联，值类型/指针类别本身不判定栈或堆。
- byref/pointer receiver应按其元素类型恢复泛型实例；Object擦除细化之后，已经建立的class metadata也应细化，不能让旧猜测阻断后续迭代。静态类型与动态精确类型仍需区分。
- snap260：59新增Core，796合计，32行为组、3×872一致，430→404。真实IL验证完整值复制与旧值失效，实际导出验证枚举器初始化和双泛型返回；未证明的ctor复制、复杂别名与数组store明确留待后续，零warning不等于全方法正确。


## 85. ctor、存储来源和完整元素写入必须沿同一条数据流衔接
- ctor确定接收者的初始化类型，地址来源证明它位于哪个区域；值类型不代表栈，指针/ref不代表堆。进入ctor的新区域版本必须覆盖内部槽，不能沿用前一个结构体的分量SSA。
- 多条load/store折叠时，未知指针可能指向源区域。首个store前已捕获所有字节、之后不再读取源，才能保持值快照；地址变化、部分/重复覆盖、unknown/ordered和中途别名观察均需拒绝。跨块只接受所有来路均到达同一未失效来源。
- 整值内存store仍不自动等于数组赋值。需要元数据元素大小、完整覆盖、header/stride、原生地址运算宽度和同一数组边界证明；W比较不能为未知高位的X地址背书。把地址正规化放在SSA拆除前，保存定义和支配证据；拒绝后不能让旧scalar heuristic绕过。
- 通用算术指令会更新自己的目的寄存器，但不应抹掉无关callee-saved metadata。条件选择/乘加的准确写集可让后续BLR的托管目标和X8返回及时参与识别；未知指令仍保守失效，不能凭寄存器通常保留来猜。
- 合成移位也要携带原生宽度。X寄存器左移32位不能退化为C# int左移32（位数会被掩码）；仅给输入补类型不够。验证应包括消费该结果的比较与边界值。
- snap264：404警告不变，但补回实际结构体数组写入；854 Core、34行为组与3×872一致通过。执行验证完整导出ObjectPool方法及ObjectInfo，两种T各3000例；另验证三个实际shifted ADD/unsigned比较。警告为零的函数仍可能漏写，语义恢复必须以实际行为和原生证据共同验收。


## 86. 结构体值、局部地址与集合折叠各有独立证明
- 类型已知的whole-value snapshot可以在SSA期间提供各native lane的同源证据；必须逐层检查定义支配、源稳定性、宽度、全部字节覆盖与目标布局。宽lane可能包含padding或跨字段，只有仍保留原始读取宽度才可按完整字节复制；普通scalar表达式不能替代这种证据。
- 普通load在首个store之前可原位保留；store之后的load可能观察半成品。未知调用、ordered访问、部分覆盖、字段写入及嵌套字段地址逃逸都不能当成无害。稳定性不能依赖不包含field-store的Destination便利属性，应检查实际指令操作数。
- 删除集合的快慢分支前，应证明入列值相同且定义不会随块删除，已有version增量恰好被消费且不抹掉异常边上的效果。证明不足应保留完整分支；不能通过将慢分支局部选作参数制造默认值，也不能保留version++后再调用Add重复更新。
- 内存store的目的地也读取base/index。只检查Sources会删除地址所需的旧快照，使`items[oldSize]`退化成未初始化下标；字段更新后仍须使用更新前捕获的值。
- 在嵌套结构体起点读/写4字节，并不等于访问整个结构体字段。根据元数据布局逐层选取偏移0、宽度完全匹配的叶字段；保留原生访问类型与HFA边界，unknown/ordered/显式重叠不猜。
- 栈/堆来源与类型仍是不同维度。一个frame指针可先形成、随后其指向位置才写入，不能把地址与取址时某个SSA值永久绑定；跨分支使用指针时要重新证明实际到达写入。类型由Boolean装箱参数确定也不意味着已恢复其指向的byte值。
- snap271：913 Core、36行为组、3×872一致，404→392。完整TaskInfo与四个列表循环的原样执行覆盖真实值、旧下标及版本效果；仍保留未解决的Boolean地址Phi装箱及整方法边界，见work/next_warning_analysis271.md。


## 87. 地址选择必须在使用时解析为当前存储值
- `p=&slot`确定存储位置，不表示把slot此时的值保存到p。后续写入同一物理offset后，box(p)必须看到新值；SSA槽版本与地址身份不能混同。地址Phi选的是位置，值Phi需沿各条边独立寻找实际到达写入后建立。
- 装箱类型已知仍不等于载荷已知。klass所有来路须一致并可用，值来源须是最近的完整、普通、精确native-width写入；unknown/partial/overlap、逃逸、未知调用和ordered不能被跳过。调用恰好写其它frame也仍可能有副作用。
- 捕获插入原store之后，Box留在原调用位置。这样既保存低字节与浮点位模式，也保留单次装箱的执行/分配时机；不能为简化Phi随意将Box移到前驱。不同branch常量按实际写入保留，不按业务语义模板修正。
- 类型、值或地址、栈/堆/静态来源、生命周期仍是不同维度。相同offset上的ctor或写入应产生新的存储状态，值类型本身不证明它位于栈；指针本身也不证明堆分配。
- snap273：959 Core、37行为组、3×872一致，392→356。五个完整dispatcher与17组真实生成IL覆盖当前装箱变化。下一项8字节Nullable ctor之后读取旧0以及unused receiver被错误Phi类型掩盖，表明无warning仍不等于数据流正确；原生证据与范围见work/next_warning_analysis273.md。


## 88. 构造更新存储版本；不用的receiver也不能随意变成null
- 值类型、指针、存储位置和生命周期是独立维度。结构体可以位于寄存器、栈、对象字段、数组元素或装箱对象中；指针可以指向栈、堆或静态存储。SP/FP派生证明frame来源，ctor/签名/字段元数据证明类型；LDR/STR或一个普通基址寄存器本身不证明堆。
- resolved value ctor在已证明的frame地址上正常返回后，定义整段新存储状态。先取址再清零不应使后续读取永久绑定旧零值；失效范围须精确到整个结构体，包含内部槽而不覆盖邻居。1/2/4/8/12/16字节同样适用，完整copy仍需native宽度/覆盖/稳定性证明。
- 封闭泛型不能借未知参数的pointer-size猜测大小。递归计算字段alignment；自动布局只有在字段重排不影响完整范围时可接受。本轮仅使用同大小/同对齐字段的范围证明，不由此推断AutoLayout字段顺序。显式、packing或自定义大小需要其它证据。
- 调用签名可能把原本错误的Boolean/this Phi标成对象类型，掩盖来源问题。因此unused receiver证明应在早期SSA使用，但不得删除潜在fault的接收者求值或producer副作用。仅在native所有路径不读incoming receiver且现有this类型兼容时替换；virtual/interface/ctor不适用。
- 直接IL call允许的null receiver未必能被普通C#表达式无损再编译：编译器可能增加callvirt空检查。不能只以IL能执行或warning减少判断成功；本轮撤回这一实验替代，缺少兼容this时保留原receiver。
- snap278：1000 Core、39行为组、3×872一致，356→319，逐文件无warning/null-receiver增加。下一例caller未将get_Value的W0结果移到W2，不能按常见包装方法外形猜返回值转发；须检查callee是否确实不使用该参数，并保留getter异常。见work/next_warning_analysis278.md。


## 89. 参数未读证明必须覆盖调用图，也必须保留合法托管实参
- incoming寄存器的“未读并保留”与“未读且已覆盖”不能混同。BL的caller-saved约定不是实际覆盖证据；callee可能保留旧值供caller后续读取。X/W写入、load第二目的、status寄存器和返回lane按真实语义处理，未知隐式效果拒绝。
- 递归边可以承担未读安全性的临时假设，但只能按可能保留继续检查，不可假设覆盖或跳过continuation；active body全部完成才发布root结论。依赖祖先假设的中间摘要不当作独立证明缓存。深度和访问预算限制下，跨查询只复用完整root，不能让并行cache预热改变证明强度。
- native不读参数并不授权删除合法托管实参：GC生命周期、调试/工具契约仍可能依赖它。只修复已证明IL类别不相容的来源，依据真实参数元数据和producer签名，防止被后续类型传播的标签蒙蔽。Phi必须每条来路都不相容，合法/未知/循环任一来源都保留。
- 正规化只移除错误的数据依赖，producer调用及其异常、callee及其副作用留在原位置。memory/field/array读取可能fault，ordered和未知定义不能当作可丢弃纯值；byref/pointer、stack/FP和不完整ABI布局需另有证明。
- 固定C import契约只能来自实际import/PLT解析；未声明的寄存器可证明不是输入，但不能据此假定它被覆盖。未知及变参接口不猜。普通基址寄存器、指针类型或ctor同样不能单独证明堆来源。
- 精确跳表需保护比较、范围分支、index、table/base和间接目标。W比较要有高位清零/显式收窄证据；默认分支可以回到前面的出口，但不可进入受保护的中间指令。扩大函数范围包含的未知BR仍是屏障，后续应改进函数/尾调用/可达性划分。
- snap289：1108 Core、40行为组、3×872一致，319→315。四个完整caller+两个实际handler原样执行12000例验证了本次四个sender恢复；Nullable caller缺失W2转发仍不能凭C#包装外形猜测，详见work/next_warning_analysis289.md。


## 90. 地址指向存储身份，SSA版本表示值快照
- `p=&cell; cell=value; Read(p)`应读到后来写入的值，不能因取址时刻绑定旧SSA版本。以frame来源、真实byref/value receiver类型、封闭布局和完整native宽度共同证明的单元保留可变身份；普通寄存器继续SSA。`old=cell`先于store时，old仍是独立值快照；两个地址别名与callee写回应一致。
- 不把所有stack寄存器都取消版本化。partial/ordered/unknown访问、重叠、类型冲突、未知布局或地址逃逸需要更完整的内存模型；address-only区域也要有范围证据。must-alias合流丢弃不一致状态不等于可能别名消失，需保留拒绝证据，防止未知消费者被漏掉。
- call的返回目的不是输入，即使和receiver都叫X0也须按operand位置区分。分析重跑不能复用已移除取址的契约。类型、存储位置、地址与生命周期仍分别建模，不以值类型/指针或ctor单独断定栈/堆。
- 跳表guard可以按真正到达BR的fallthrough片段证明；每条taken edge重新建立证明，不能借用跳过的W定义/CMP。扩大函数范围里的不相关BR无需参与该片段，但实际可达未知BR仍是屏障。
- 变参保存区中的寄存器spill是读取动作，是否构成语义消费需进一步跟踪va_list和真实import契约。常量format可能提供消费范围证据，未知format和复杂格式不能按固定参数数目猜unused，也不能按native helper地址放行。
- snap297：1162 Core、42行为组、3×872一致，保持315条warning但修复Nullable旧值和TryParse回调实参错误。下一步保留LDRSW/X运算/BFI合成步骤/Phi的位宽；末端cast不能修复此前32位溢出或int<<32。证据和后续入口见work/next_warning_analysis297.md。


### 91. 原生整数位宽和路径装箱不得被类型推断抹掉（snap311）
- native整数位宽属于每个ISIL运算，包括一个BFI/SBFX拆出的多条操作。X对W来源零扩展，signed load通过显式Convert表达真正符号扩展；Immediate已是完整常量，不把负mask当作W值。width64 mask与signed bitfield必须覆盖最高位及完整字段，fold x+0等identity前确认不会丢掉截断/扩展。
- typed memory读取仍携带原native transfer的字节数、signed、目标register width证据。只有完整已知scalar读取才能转换；字段布局未知、partial/ordered/floating/raw pointer均不猜。结构体字段识别需同时识别logical和arithmetic shift，不能依赖旧拆解偶然使用的opcode。
- 地址Phi和被取地址的value Phi须区分。Value SSA来源与frame地址来源同时保留；路径相关box将klass与各路径的值配对，必要时复用最新frame store的只读计划，全部路径满足才提交capture。旧typed SSA路径不能被frame来源遮挡；未知别名/写入/宽度、partial/ordered和调用屏障保守拒绝新字节恢复。
- 整值数组写入证明需识别native W比较与显式I4→I8扩展的关系。仅已证明的扩展允许W范围证明，任意I8须全宽比较；保留被检查的快照，成功路径窄化，不重读已经可能变化的_size字段。snap309的无warning回增仍被完整行为验证拦下。
- 验收315→310、Core1219（+57）、43行为组、3×872一致。新Core实际GenerateIl共117008例；完整导出ReadInt64/lookup和明确String.Length投影验证整数宽度。JsonHelper的box类型恢复已原.i64核对，实例receiver污染仍未解决，不能用零warning推断全方法正确。实验304/306/307及309退化已拒绝；未解析MemoryOperand静默Pop的旧发射行为仍需通用审计，零diagnostic不证明全部副作用已恢复；405源码/测试冻结work/full311，禁止重跑accept311.py。


### 92. 通过byref写引用不能退化为地址变量赋值（snap313）
- `Move [p], 0`中p为`T&`且T为已知reference、native写入完整指针宽度时，含义是`*p = null`。必须建立有副作用的WriteMemory，最终ldnull+stind.ref；不能starg/stloc覆盖指针。StringLiteral和同类型/可赋值引用同理，ordered写入保留volatile。
- 对类型与内存位置分别建模：byref能指向局部、对象字段或数组元素，不据此猜栈或堆。零偏移/无索引、明确managed referent和native完整宽度才允许本规则；未约束generic、opaque handle、native pointer、部分/未知宽度和引用不兼容保持未恢复。
- MemoryStoreAudit只记录最终发射的路径、native地址、width、operand shape和定义，不修改程序，也不覆盖早期pass删除。原生零写/packed lane不能按推导后的偶然类型猜宽度；未知写入即使没有ILSpy warning仍是恢复缺口。
- 45处错误byref赋值修复，Core新增25含36000实际写回，完整导出GetDownloadState6000行为例；总1244 Core、44行为组、3×872一致，warning仍310。尚有100 discarded和5未知地址替代赋值，下一步按来源和布局恢复并加诊断。完整方法外部绑定、32-bit仅IR验证等边界见进度6.39和next_warning_analysis313.md。


### 93. 先截断、再符号扩展的高位整数运算（snap315）
- `((x << s) +/- (c << s)) ASR r`在64位native运算、常量对齐、r<=s时可表达为窄位宽wrap后的signed值再左移s-r。s=32/48/56对应Int32/Int16/SByte；显式Convert保留截断和符号扩展，不能直接改成普通I8加减。
- 在原LSL读取点捕获输入，保持后续字段/局部写入前的快照；LSL的其它消费者仍须得到相同bits。只有单一定义和支配成立才提交；native位宽必须来自解码，不能从推导后的type猜测。独立/复合ASR与LSR也要携带IntegerShiftWidth。
- ArrayRecovery可把signed narrow→I8转换当成相同索引，但应保留窄值这个原子，不递归展开其加减而抹掉wrap。最后形成ArrayAccess时才能消去字节缩放，副作用必须有真实stelem。
- MsgDispatcher两个已取证的末尾写入恢复，100→98 discarded，warning仍310。Core新增33（147000实际执行）、完整dispatcher2×6000、总45行为组、3×872一致。尚余5未知地址替代赋值及其它语义缺口，详见6.40/next_warning_analysis315.md。


### 94. 值类型数组的字段区域、原始宽读取与快照（snap318）
- 元素地址与范围检查证明“写哪个元素”，字段元数据及native宽度证明“覆盖哪些字段”。这两类证明分别完成；不能按值类型/指针推定栈/堆，结构体数组的元素通常内嵌在数组存储中。
- 原生8字节读取可能涵盖两个Int32，现有FieldReference可能仅命名第一字段。只有源/目标区域逐字段尺寸、相对偏移、类型完全匹配，才可在原读取位置保存全部字段并恢复各字段store；后续源变化不能重读，多个字段不能漏写。直接完整字段值与跨字段lane分别计划，计划全部成功才修改IR。
- 零初始化须递归证明每个叶字段覆盖，不跳过padding；未知generic/packing、显式或重叠布局、partial字段、native pointer/byref字段、ordered、非支配源、错误stride/guard等拒绝。保留原lane其它用途，不声称已解决其所有消费者。
- 恢复73处raw stores（98→25），最终ISIL对应表recovered-stores.json；37新Core含12000次实际执行，完整ReferencePool6000例、历史45行为组通过。下一阶段可在字段级语义上合成完整值构造；当前只读字段访问声明和异常清理仍有既存缺口。


### 95. 循环索引与数组内部地址的共同归纳（snap320）
- 同一个循环头的两组Phi分别承接初始值和反馈值，才能证明`pointer = array + header + index * sizeof(element) + bias`。还要证明native算术宽度、反馈与访问的支配关系、所有使用不逃逸，以及每轮index范围；单纯看到地址加12/计数加1不够。
- 反馈增量自身受数组范围限制、索引步进±1且用64位算术时，不会在被访问的迭代中发生整数回绕。指向字段末尾的地址可含负memory addend，但最终区域必须完全落在同一元素中。保留原SSA index，即使原生增量发生在store之前。
- 将证明好的地址关系先写回规范MemoryOperand，再复用已有字段区域识别。完整小值的局部快照可按字段匹配填入另一值类型的局部区域；只能在参数/完整aggregate/整元素load/typed值等来源证明后使用，不能重读源数组，也不能把首lane扩成whole value。
- 两个数组转换循环恢复4writes，warning310→300；39新Core含18000次执行、2×6000导出区域回归。后续Nullable<Color>传参仍错，完整业务方法不在已证范围。

### 96. 存储区域、嵌套对齐与任意深度的字段路径（snap323）
- 值类型描述值语义和字段布局，不限定栈分配；指针描述地址，不限定堆。分别传播存储来源与类型证据，尤其不能把大值参数的间接ABI副本当作引用类型。分配返回值、栈帧地址、静态区定位，与签名/元数据/访问宽度联合使用。
- nested alignment取字段要求的最大值并考虑已知packing，不能取min(sizeof(struct),pointerSize)；16bytes四float仍4对齐。Nullable布局遵循目标元数据字段顺序，旧corlib可能value在前，另一些hasValue在前。generic布局未知时保留未知，勿按名字固定。
- 派生字段起点需要基类实际字段占用末端；独立对象instance_size的尾padding可以被派生字段利用。当前基于完整元数据字段范围并验证不超base size，显式/非默认size保守不猜。
- 三层及更深实例值字段：完整访问须落在唯一字段区域内，再逐层构造byref owner与最终FieldReference。native宽度不明/不符、跨字段、ordered、显式或过深布局不改。此新增路径不等于已经修复旧两层解析将宽lane错误缩窄的问题。
- 五处选项写入有原.i64与最终ISIL对应，discarded23→22；1394Core、48行为组、3×872一致。新实际执行覆盖16000递归读写与12000导出写入；前置Nullable/HFA值构建、整个业务方法仍未证明。


### 97. 间接值参数的完整复制、读取快照与合流控制流（snap325）
- 较大by-value参数在ARM64上可通过地址传入；这仍是值语义。先用签名与ABI寄存器定位参数，再证明所有native读属于同一值的相同相对偏移，完整覆盖类型大小。不能把读取到的首个Boolean或float字段当成整个值。
- frame指针的旧SSA版本只代表地址，不代表调用时的内容。按frame offset追踪最近完整写入，跨CFG所有前驱必须一致；重叠窄写、未知写/调用、逃逸、ordered、缺lane一律拒绝。多次frame复制分别在各读取时点验证到达写入。
- 值快照放在第一条native读取处，期间无改变源值的操作。先前的native参数寄存器拷贝可能是地址别名，因此要先排除所有别名上的写入/逃逸；后来的源修改不影响已捕获值。不能靠在call处重新读取源来省略副本。
- 删除空块会使条件两条边合并。CFG剩唯一后继且等于true目标时，false也要到同一后继；IL发射顺序不能代替false边证明。此次测试在完成SSA删除与简化后真实执行，捕获了仅看中间IR会漏掉的控制流错误。
- 新pass当前仅处理闭合、非HFA、>16且≤4096bytes的by-value参数完整副本，不证明任意指针/别名或循环快照。29Core含16000执行，四处原native完整复制和导出调用24000例验证；Newobj IR与外部构造观测有明确边界，整个方法未证明。


### 98. 参数类型、ABI载体与存储区域分别识别（snap334）
- C#值类型不等于栈，指针不等于堆。分别记录元数据类型、地址来源、访问范围与值/地址传递；寄存器对可以承载同一个完整值，栈上的HFA也可以由多个scalar stores组成。alloc仅给出存储来源，不自动给出托管类型。
- 参数局部集合会因无读者而缩短，不能再用局部列表位置推断签名位置。给holder保存ParameterIndex，结合ABI映射查低/高lane；高lane独用仍需从真实参数载入全值owner。
- 9–16bytes非HFA参数：在验证字段布局后，完整低8bytes+尾部store恢复whole-value copy。mask/byte-aligned shift仅可选完整的对应整数叶字段，按native W/X截断与零扩展恢复位模式；padding和部分字段不猜。
- StackAnalyzer规范化后的stack_N寄存器仍代表原frame偏移。incoming scalar projection须native宽度/descriptor一致且非ordered；未知/宽读取不能只拿首字段。普通float/double首字段访问同样需要准确native宽度及浮点属性。
- callee未唯一解析不一定意味着调用布局未知。共享地址所有候选的形参类型、receiver及返回ABI一致时可保留其完整stack HFA输入，但不把某个候选设为最终callee；候选冲突继续保守。必须在SSA和DCE之前让每个scalar槽成为显式source。
- pack合成的值必须来自实际读取快照，不能借LaneAlgebra把旧分量改成对当前owner的重新读取。PreserveAggregateLanes跨idiom与lowering共同执行；源字段后改写、寄存器后覆盖均由真实IL测试验证。
- 332已证明“warning不增加但字段仍丢失”的风险：读YZ被DCE删除，call仅剩X。原.i64三scalar lanes→早期pack→最终XYZ→原样代码执行构成证据链。1513Core和52行为组通过仍不表示所有方法语义已完成；constructor时序与22+3写入缺口继续保留。


### 99. 在ISIL中证明一次对象构造，而非发射时猜配对（snap337）
- 原生托管分配与.ctor通常是两个步骤；CIL newobj合并二者。只有唯一接收者定义、同元数据类型、唯一ctor和可证明的控制流/副作用顺序，才能融合。分配点不能随意搬到ctor点，ctor参数也不能提前读取尚未计算的局部值。
- 先在analysis中建立ConstructObject(dest, ctor, args...)，参数是显式sources，构造有不可删除的副作用。纯标量依赖可按原定义/使用时点递归复制到分配点；保留native位宽，不能把旧局部快照替换为当前字段重读。原region中未知call、memory read/write、byref/pointer/IntPtr参数、除法、未知branch或loop均保守拒绝。
- 分配空检查只能沿证明的非空边配对，另一边须仅抛异常；其它block必须受分配block支配。指令跳转目标必须是block入口，额外后继和其它入口拒绝。别名不等于新对象，保持receiver身份。
- CFG入口决定执行入口，物理block列表顺序不构成语义证据。发射结构entry被跳过时，需要显式连接到其唯一可执行后继；逆序block真实IL执行能暴露此类问题。
- 行为harness也必须遵循C# new会执行ctor这一事实。把new当成纯分配、显式_ctor才初始化，会让重复构造错误通过测试。本轮task-info-array纠正绑定，保持完整方法与原有数据断言，新绑定能使旧导出失败。
- 值类型不是栈标签，指针不是堆标签。元数据类型、地址来源、读写范围、别名和副作用分别记录，再合成C#语义。memset只证明范围填充，calloc/alloc只证明存储来源；托管类型仍需元数据/使用链证据。
- 新路径有明确证明边界；旧FindConstructorCall发射期兜底仍存在，不能将未融合路径称为正确。1543Core/53行为组与286warning并存，继续检查不产生warning的语义缺口。


### 100. 浮点数值与浮点存储位模式是两种语义（snap338）
- FMOV跨寄存器文件传送位模式；SCVTF/FCVT等才进行数值转换。S/D寄存器也能暂存整数bits，不能仅凭寄存器名把所有FMOV定成float。
- 当native整数consumer的W/X宽度明确、其输入有等宽Single/Double类型时，先BitCast到Int32/Int64，再做整数运算。源float仍保留原身份，消费时点的capture不能重读更晚字段。缺宽度、异宽、原生地址、混合未知来源均不猜。
- LiteralWidthInferrer对真正浮点运算可处理常量，但native整数mask必须保持整数；NaN字面量本身也携带payload，恢复时按位读取，不能数值cast。BitCast与Convert独立，sources必须显式，DCE/SSA不能把它当无源节点。
- 指数/尾数掩码判断必须按native比较精确还原：绝对值bits==Infinity只匹配两种Infinity，不匹配NaN；直接替换IsFinite会改变NaN的后续路径。本轮未加入这种高层合并。
- 标准BitConverter表达相同宽度的位重解释，实际生成IL需测试NaN payload、负零、符号位、32/64位溢出/shift、双来源和反向转换。已验证102000次GenerateIl执行与两个导出区域各12000例，不能推出后续大整数计算正确。


### 101. 合成局部的身份不能依赖与参数冲突的显示名字（snap339）
- IR局部有对象身份，但当前CIL发射按参数名选择ldarg/starg；因此合成临时的显示名也会影响执行，不能一律命名为floatBits等常见标识符。必须避开所有局部及完整签名参数，编号候选也要检查冲突。
- 参数局部列表可能省略未使用形参，单独检查ParameterLocals不充分。名字隔离是当前发射器的必要约束；未来可改为显式参数身份绑定，但不能只在个别业务方法特判。
- 同名输入的真实GenerateIl执行和冻结旧Core负向验证能检出此类静默错误；全量样本输出不变不能代替该验证。新4项12000执行通过，旧Core恰好2项失败。


### 102. 分离ABI值快照与真实内存存储区域（snap341）
- X0:X1返回9–16byte结构体时，整个托管返回值有独立定义。不能发明固定栈偏移来中转，更不能按单条指令局部计数分配“不同”位置；否则多个调用甚至真实栈数据会互相覆盖。
- 当前ISIL把X0暂作完整值供后续ABI恢复，X1读取返回值+8。每个call使用唯一语义寄存器，先捕获值再取址投影高lane，避免既有SSA取址规则生成没有定义的新版本。显示native地址会在内联中重复，不能充当唯一存储身份。
- 值类型与堆/栈正交：值可在寄存器、真实frame、堆字段、数组或装箱中；指针可指任一存储区域。分别追踪来源、类型、偏移/访问宽度和当前值版本，不从指针推出堆，不从struct推出栈。
- 真实运行比warning统计更能检验此类问题：31组93000执行覆盖12/16bytes、嵌套/引用、三次结果保留、重复地址和frame隔离；旧Core15组失败。按元数据选择首lane字段、一般多写入指针折叠和取址副作用仍需独立证明。


### 103. 区分完整值、ABI lane、存储位置，并保留证明边界（snap346）
- 值类型/引用/指针与栈/堆/静态存储正交。先记录地址或值的来源，再用调用签名、布局、偏移和访问宽度确定被读写对象；寄存器不代表对象已在堆分配，struct也不代表必须落栈。
- 整数对返回的低寄存器暂承载完整managed值时，只能对已证明的reference消费者投影metadata首8byte引用字段。整值传递继续取整值；字段快照必须在原值仍有效的定义点捕获，不能把后来的字段读取当作早先返回的快照。嵌套值字段按值取出，避免人为AddressOf将owner变为可变存储。
- 证明和拒绝条件必须跨轮有效。Move/Phi传播的may-origin并不证明lane完整；32bit、未知宽度或内存传递不能经复制消除重新变成完整引用。保留来源和不完整copy，在同槽合并固定两端，避免经其他copy绕过。
- 用完整cleanup链同时验证正负两面：64bit合法复制仍可投影，不完整复制仍不投影，且来源标记不能通过被删掉来伪造负向通过。比较冻结旧Core和当前Core，验证是真正语义差异。一般低lane数值语义和pointer-store多写入仍另行处理。


### 104. 存储单元不是单次赋值的值；类型不决定栈或堆（snap351）
- 地址来源（frame、分配结果、静态区域、外部或未知）、存储布局类型、某次读取的值必须分开。struct也能是堆对象字段、数组元素或装箱内容；pointer/byref也能指栈或静态区域。SP/FP/分配/静态来源证据决定位置，元数据/调用签名/宽度决定访问内容，不能以类型代替来源。
- 完整`*(&local)`访问提升为ReadLocal(value, storage)/WriteLocal(storage, value)，读产生快照，写保留副作用而无SSA Destination。存储初始化不能作为其以后所有读取的定义；copy forwarding、coalescing和模式匹配都须守住这一边界。普通byref调用仍可修改该存储。
- 复制宽度和来源不明时保留拒绝证据；禁用来源替换进入不完整复制，避免下一轮误认为直接取址。取址本身可以传播给已知消费者；过度阻止所有AddressOf转发会阻断构造/字段恢复。
- 新IL写入语义需要审查所有按旧操作码识别副作用的pass。350的全量/既有行为通过仍漏掉装箱旧值，新增局部/frame、直线/分支真实执行才暴露；351同时修MatchContext定义及装箱屏障。审计数量增加要区分覆盖扩大与缺口减少，不能把零warning当作完整正确。


### 105. 先分清地址与读取值，再做Phi合流（snap356）
- `p = phi(&slot, array + offset); value = *p`中的Phi选择地址。metadata把`&slot`提前替换成slot值会使Phi混合地址和值，最终出现数组加偏移强转字符串。应在地址事实仍完整时，把读取放到各入边的新块，再对loaded values建立Phi；关键边不能直接把load插在分支之前，否则未选中路径也会读取或抛异常。
- 地址递推Phi留给数组stride/runtime table识别：若输入的地址计算经Move/Add/Sub/Phi依赖同一被合流指针，不能在此前拆开。普通回边重算独立元素地址仍支持。只移动原块开头、无其它call/read/write之前的load；要求Phi及输入支配、前驱和Phi位置一致、native访问描述自洽。读取clone保留byte offset、宽度、符号、浮点和native地址。回边执行测试需在上一轮写入后核对下一轮读取，不能只测试不变值。
- 数学上等价的CFG变换可能破坏尚未成熟的识别器。356要求明确AddressOf、native64地址计算、metadata GOT事实或完整支配复制；任意对象引用/加载指针不提前拆分。CSEL展开复制须保留native宽度，未知/32bit复制不能冒充完整地址。来源类别仍独立于值/指针类型及栈/堆位置。
- CLR的I4栈类别不区分Int32/UInt32。传入I8存储或参数时必须根据源类型显式conv.i8/conv.u8，否则0xFFFFFFFF可能变成-1；目标Int64/UInt64本身不足以决定扩展。native W读取的零扩展要先在读取语义中表达，不能套用源C#变量名或目的类型猜测。
- 验证要结合真实IL执行、拒绝边界、native→ISIL→C#链和完整导出回归。354的1794Core通过未保证识别成熟度；全量和旧行为提取器揭露退化后才收紧来源条件。异常类别、类初始化、未覆盖的写入和构造兜底应单独保留未知。


### 106. 多层选择地址必须逐层合流读取值（snap357）
- 单层地址Phi修复不足以覆盖`phi(phi(arrayAddress, staticSlotA), staticSlotB)`。先确认原生确实存在最终load；不能仅凭C#里array+offset强转就假定应读元素。metadata抹除slot address之前，逐层生成读取值Phi，保持各个fallback的区别。
- 内层Phi与原读取之间只允许无工作、无条件且入口唯一的连接路径。把读取越过普通Move也不安全：Move可能改变被取址的局部存储。只证明不会观察变化的路径才移动，读写/call/算术/分支等保持原流程；不能为了匹配外观放宽。
- 根Phi与所有祖先Phi都参与地址递推检查，避免嵌套地址把数组stride或runtime table扫描误拆开。新增读取加入同一工作队列，读取快照的Phi移到其真实合流块，而不是把多入边Phi留在仅单入边的克隆块。
- 执行测试需要区分两层/三层的每种选择组合、多个不同fallback、无效但未选中的数组以及引用身份/全部整数和浮点bits。旧版本在Run/表示断言处失败时，不能把它计作旧IL真实执行结果错误；原样C#编译负向与正向执行是另一条独立证据。


## 107. Metadata accessor values and selected literal slots (snap360)
- **已验收并同步 snap360：252→182 warnings，逐文件无增**。25份C#变化、847份未变，3×872逐字节一致。Core **1886/1886**（+44）、**60行为组**（+1）全部通过；actual Note0/definition1/helper0/THREW0，probe7/build13。目标仍active。
- 原.i64单进程IDA核对三条异常构造路径、两个对象池创建方法及runtime helper调用链：B9EF24→BB0B34→BF6304。底层原子读取usage槽，按metadata kind解码并写回解析值，返回的是槽内容，不能把输入槽地址原样当返回值。普通初始化包装函数另带DMB，不能仅凭调用形状把所有初始化函数都当成同一语义。
- 新MetadataAccessorRecovery在ResolveCalls命名后、普通metadata替换前运行。只接受已识别的value-returning inline metadata accessor，从第一个真实参数追溯唯一、支配的定义；支持直接槽常量、完整pointer宽度复制、元数据确认的GOT槽读取。检查native宽度/有序性/整数读等证据；未知调用、错误参数位置、未知槽、截断/不支配/多定义/循环来源保留调用。
- 直接取值共享ResolveUsageValue，保留string/type/method/field四类元数据。遇到literal地址Phi，先证明全部入边、输入支配和叶子槽，再添加独立的string值Phi；支持嵌套选择，原地址Phi不在此pass中改写。未知叶子或混合metadata kind整条拒绝，不部分改写；runtime class/method handle的一般合流尚未支持。
- 删除旧ResolveStringLiteralAccessors“任意调用中任何参数像literal地址就替换整个调用”的规则；这条规则会吞掉String.Format等真实调用。删除inline accessor的identity Move降级。当前真实对象池/FSM输出也恢复了格式化参数；没有业务名字、字符串内容或native地址作为生产识别条件。
- +44Core包含 **11组×3000=33000次真实GenerateIl执行**：四种地址路径×两个字符串（含空串/NUL/Unicode）及一至三层选择；其余33项覆盖metadata种类、未知调用/地址/宽度/支配/CFG边/循环/混合kind与真实metadata槽作为普通调用参数。两次新增夹具编译错误已修正；一次3项执行失败源于分支夹具未完整设置参数/CFG块信息，补齐后1886通过。失败日志保留，不记为通过。
- 新行为组原样编译完整DestroyObjectPool(ObjectPoolBase)和UpdateInterval成员，各12000例：native分支/调用顺序、null路径、实际异常消息、原样字段写入、外部调用失败时机、随机float位模式及NaN/infinity/正负零。旧357同样提取有2个CS0030，360通过。外部方法体用观察桩，native分配/metadata初始化失败及其它改变成员的完整语义未证明。
- memory audit **339rows**（240explicit-memory、22discarded、3unknown local-substitution、74local-storage）逐项与357相同，25写入缺口未减少。值类型/引用类型与栈/堆区域独立：不能按struct/pointer类型判断分配区域。一般memory SSA、frame别名/重叠、未知复制、SsaForm取址clobber、旧FindConstructorCall及普通metadata-init identity行为仍待推进。
- 冻结440源码/测试、3源码变化及脚本/工具/证据于work/full360；先备份正式357至work/export-before360、work/GFRunning-before360.dll再同步，DLL SHA `68b2ed892b59dfa605a802076c4cc0507d19aa88651ec083286e1dd25c98f7dd`。202保护归档不变。358/359只作直接路径实验，未同步正式输出；359新增诊断揭示literal-slot Phi未支持，360补齐。**accept360.py已成功执行一次，禁止重跑所有旧accept**。下一入口work/next_warning_analysis360.md。


## 108. frame视图的生命周期与地址先于字段写入
- 类型（struct/reference/pointer）、存储区域（register/frame/managed heap/native heap/global/unknown）和生命周期是三个维度；任何类型本身都不能证明栈或堆。
- 结构体frame view需要支配关系与无覆盖路径证据；追溯每条入边，整值区间重叠也会使旧view失效。确定的覆盖以instruction/root/field-offset记录，避免clobber或较新view消费后旧view复活。未知宽度不被当作确定的可安全投影。
- declared nested整值更新：未覆盖sibling仍归外层，child读取归新child版本。完整aggregate store不先降为旧布局的scalar字段；Phi不作为native读写处理。
- 内部cell Phi的活性要连带保留同块已知覆盖范围的整体aggregate Phi，直到field recovery显式表示依赖；这只是DCE依赖，不是完整memory SSA。
- ARM64可先AddressOf(frame)准备调用接收者，再STP/STR填充分量。新root-cell SSA为scalar不表示referent整体类型丢失；同块既有typed地址 + 首字段layout/type + 非ordered native宽度/表示 + 已知源类型/HFA extraction支持首字段写恢复。宽度/类型未知时拒绝猜测。
- snap368：42新增Core（57000次IL执行）、5完整collector（15000次）、61行为组和3次全量；旧360新增断言25失败，366/367 Rect退化被保留并修复。完整alias/writeback、unknown copy、fake-box自身宽度证明及其它未覆盖成员仍待处理。


## 109. 空receiver尾调用的直接返回与边事实
- ARM64的LDR X0,[receiver+field] / CBZ X0,RET / virtual BR序列可在空分支直接返回原X0；此时64bit CBZ已经证明全部位为零。应恢复声明返回类型的false/整数零/枚举零/null，不能从receiver类型推导非零返回值，也不能套用另一个方法的默认枚举成员。
- 对直接Return沿Move/Phi依赖建立边事实，在全部可达incoming edge求交并等待固定点；循环重执行定义时旧事实必须失效。条件/比较值定义唯一且支配，取址/显式本地存储/字段写排除。引用仅接受零，float/struct/byref/pointer另行处理。
- 复制传播遵循W寄存器低32bit零扩展、完整64bit与语义Move身份；memory Move不是SSA值复制。没有宽度/存储稳定证据时保留返回操作数。
- 返回证明读取Phi而不改写Phi，单独在旧Phi specialization之前运行。改动其它Phi的可变存储行为可能暴露ref初始化丢失，必须作为另一项存储语义工作验证；369实验被拒绝，370仅接受已证明的直接返回。
- snap370：37新增Core（69000次IL执行）、12完整getter（36000例）、62行为组和三次全量。旧368 Core22个新增识别断言失败（不是执行错误）；339存储审计行不变，一般memory SSA、原Phi可变存储与其它未覆盖成员仍未证明。


## 110. 先修改字段再复制间接值参数
- ABI中的大非HFA值参数可以经地址传入；完整pointer宽度Move保存的是地址，后续对同一存储的字段写必须被整值复制看见。类型为struct不证明地址在栈上，指针也不证明地址在堆上。
- 将native lane→临时frame→参数frame恢复为整值前，先证明每个字节区间由相同参数的对应offset读取，全部incoming paths到达写一致，读取之间没有可能改变源的操作。未知/重叠/窄复制及逃逸保留原语义，不用首字段代替整个值。
- 复制前字段写仅在metadata给出唯一完整字段路径、native宽度和表示匹配、源值兼容时准入；嵌套值字段逐级取址，managed引用与原始地址位严格分开。窄地址/分量复制必须在后续SSA和copy cleanup中保留证据。
- AggregateStoreSize明确的managed值捕获是独立存储，不是地址别名。将native别名归一到参数时不能重定向旧副本的字段读取；副本在原始读取时刻保存逻辑字段值，之后的参数修改不改变它。
- snap372：25组真实IL各3000例与25边界测试，七个完整导出setter共21000例；全量142→135，只有目标文件改变。原生FCSEL GT的equal/unordered分支选择第二值，不能用Math.Max猜测。339审计行与25写入缺口不变，一般memory SSA未完成。


## 111. 运行时元数据实参与加法NZCV
- RuntimeMethodInfo/FieldInfo/Class/RGCTX/static-storage等synthetic context的IsValueType=false不代表GC引用。分类必须依据其运行时角色；隐藏MethodInfo的身份来自真实ParameterLocal，不根据本地变量后来被传播的类型猜测。
- native寄存器被前一次调用或metadata加载复用后，下一callee若在全部路径及跨调用图上都不观察它，该载荷不必成为托管实参。仅当载荷与managed reference形状不兼容、来源有证据且无额外求值副作用时恢复typed default；已有生产者仍执行。普通参数按原signature ordinal定位，不能将缩短的ParameterLocals下标当ordinal。
- ADDS/CMN需要有限位宽的sum、N、Z、carry和signed overflow。先计算flags再覆写Rd，防止读到更新后的源；CCMN未选择加法时仍使用其NZCV立即数。CMN减去负数的替换在零/min-signed等边界不保留全部标志，C/V固定零会造成实际分支错误。
- snap374以48组native解码真实IL×3000检查flags/结果及14种CSET条件在32/64bit下的消费，用更宽数学整数作oracle；另20组metadata恢复真实IL×3000、18边界，加五个完整调用者30000例。373目标零warning仍因CMN溢出反例拒绝。更高级的flag→单比较归约、SP取址等其它标志路径和全套ARM64语义仍需独立证明。


## 112. 用完整初始化语义证明被内联的构造函数
- 分配类型与实际被调用的基类ctor类型不能混为一谈。具体对象分配→基类ctor→字段写，可能是派生ctor内联；不能因为最近遇到Object.ctor就把对象变成new object。
- 在最初ISIL上提取完整、有限的初始化摘要，保留所有native效果。参数经足宽寄存器/栈复制传播，调用清除易失寄存器；精确字段范围/类型/宽度与访问描述决定字段写。未知调用/内存、分支、截断、ordered、逃逸、未平衡栈及未结束路径不能被简化掉再拿来证明ctor。
- 调用点需逐项匹配base调用与完整字段序列，反推全部实参且排除候选歧义，再复用分配位置和参数就绪证明。只有整个证明成功才消费初始化，不生成默认实参来填空。Native32bit复制不能当完整对象地址别名，即使后期类型传播把它标成同一class。
- snap376原样执行3个工厂和整个实际iterator，验证具体类型、构造字段、Current身份和状态转换；其它变化整方法仍有独立证明范围。210处错误plain object输出消失但warning仍127，说明warning计数不足以衡量真实语义。


## 113. 调用布局是指令的证据，不能由SSA值的寄存器名字反推

- ARM64未知调用携带完整GP/FP banks，明确标记NativeRegisters；已知签名为Signature，Unspecified仅用于旧输入兼容。复制/Phi改变值，不改变ABI位置。只有全部真实参数及aggregate lanes可映射才原子消费；缺栈参数继续保留证据。只有隐藏MethodInfo可以不在寄存器中。
- 接口/内部方法解析完成后，先通过RawHfaArgumentRecovery组装HFA/pair再裁去隐藏参数。原.i64 setter的X1为MethodInfo、V0为float零；Rect调用是V0–V3的四分量，V4另载后续float。按普通参数数量直接截GP/FP列表都会错。
- 拆分共享dispatch时，clone携带CallArgumentLayout与Address。插入mirror Phi会移动原call，必须重新定位下标；先安装完整新CFG再做aggregate来源恢复。否则既可能丢掉目标选择器，也可能在还不存在于图中的call前找不到lane。
- 2178Core中新增33项：42000实际IL执行、19边界；冻结376有30表示/识别失败，中间未修split Core有2实际返回值错误。66行为组包含完整setter12000例和原样Rect调用分支6000例；旧Rect导出CS0030，旧setter C#因ILSpy显示0f而仍能通过，需结合final ISIL证据。三次872一致，127→125warnings，339memory rows不变。
- 边界：NativeRegisters的trimmer保护尚不覆盖每个签名下标消费者。ShowAdsStatic原生栈上传actionColor仍缺失；旧null/new default数组语义等价但都未恢复真实输入，type inference还会把V0错标为该数组。不能从缺warning推断完整ABI语义正确；下一步应以通用出参栈到达定义、宽度和位置映射修复。一般内存SSA、metadata identity、复杂构造及完整AppUserManager行为未完成。


## 114. 完整调用位置映射：栈快照也要先证明来源，不能把局部上下文当出参

- 类型与存储位置正交：值类型可以存放在寄存器、栈、堆中对象/数组或装箱；指针可以指向栈、堆、全局。ctor提供类型/初始化线索，memset只证明清零。需要地址来源、metadata布局和生命周期共同约束字段恢复。
- 未知ARM64 call保留GP8+FP8和带SP相对偏移/访问宽度的栈快照。到达写入按控制流前驱求交，排除缺路、重叠和未知副作用；快照必须参与SSA活性。只在call SP起点有已证明单元时采集候选，否则较高局部context会因假出参触发错误地址逃逸。
- Arm64RawArgumentMap统一消费寄存器与栈位置，HFA用实际成员offset，整数pair保留全部lane；真实实参必须全部可映射，隐藏MethodInfo才允许缺失。GP spill后不再复用余下寄存器（AAPCS64 C.13）；非HFA metadata extent>16证明间接传递，内部显式布局/未知alignment不影响其单指针位置。特殊ABI对齐变体及更复杂aggregate仍须另证。
- NativeRegisters不能作为签名下标type inference的输入；已完成语义重写必须写Signature。最终仍raw的托管调用应报告未映射位置，不能用默认实参伪装完成。此轮不是所有消费者的穷尽审计。
- 2222Core（+44）包含90000新真实IL执行和14边界，68行为组含完整栈调用者12000例与两个租用数组区域12000例。旧378栈调用者可编译却传错最后数组；中间380虽然原测试/三次125warning都通过，仍有两个default(Array)回退。最终新增6个真实IL返回身份反例及旧C#行为反例捕获它，381仅一份C#改变，恢复actionColor；871份不变，339memory语义不变（128行打印局部id变化）。
- 不足：现有SsaForm取址clobber不是完整memory SSA。SP起点约束排除本轮已证伪的局部上下文捕获，不代表全部stack ref/out、跨调用frame别名或逃逸都正确。继续以原native证据、真实IL执行、旧版负对照和完整导出差异识别这些边界。


## 115. 一个机器写入可以对应多个字段赋值

字段偏移命中不等于整个native访问只覆盖该字段。在把MemoryOperand替换为FieldReference之前，以native访问宽度与metadata字段区间求完整覆盖；连续、无重叠且无未说明padding时，才能把2/4/8byte拆为多个scalar字段。先保存源位模式，再按字节偏移提取；FP寄存器可能只是搬运整数或多个float。对象引用、ref值类型和ref引用槽不能混为一谈，存储区域也独立于值/引用类型。

未定型寄存器不等于未知常量。可沿同block、唯一且先于使用的Move链取常量，但每一步都要保留宽度，排除取址、重复定义、参数、调用、窄/有序内存及指针/引用伪来源。Boolean byte还须证明0/1；未知情况保留待分析，不用非零猜canonical表示。此规则不使用业务名称或样本地址。

只在显式类型与位宽下折叠常量表示。保留NaN的sign/payload；当前CLR的常量intrinsic路径曾quiet signaling NaN，等宽整数存储重读能够保持位模式。IR中的UInt32常量可大于Int32.MaxValue，但typed CLI边界必须是I4。仅看当前CLR接受非法宽度并得到相同值不足以证明输出IL正确。

snap385以2365Core/70行为/三次872份验证，125→123warning；6个完整初始化/重置方法使用原.i64为oracle。memory audit25缺口不变，宽写入并发原子性及未支持布局的旧下游回退仍未证明，不能据此宣称所有方法已恢复。


## 116. 存储区域、字段锚点和访问范围分别建模

实例、声明类型自己的static_fields、基类static_fields和thread-static是不同区域，即使偏移相同也不能互相匹配。恢复普通静态packed store必须使用正确区域内完整的连续字段范围，忽略Literal及其它区域，拒绝未知布局/位宽/Boolean表示。

尚未定型的寄存器可以是已知参数的值复制。沿唯一、同block、无逃逸且无调用的等宽Move链追踪，参数的精确标量类型可作为来源证据；捕获一次后按位拆解。不能把所有参数或未知复制都当常量，也不能据类型推断栈/堆。

严格拒绝跨字段访问还不足以形成可用的完整分析流程。386实验表明，现有SIMD、Span和padding识别依赖首字段锚点；在提供能同时承载字段锚点、完整native范围及成熟状态的表示之前，直接移除锚点会让后续恢复丢失输入。该实验失败被保留，387仅接受已验证的静态范围恢复和源参数证明；一般宽访问仍未证明安全。

## 117. Integer ABI scalar selection and core-library value readers (snap389)
- Keep type, address provenance and lifetime independent. Incoming small value types can occupy GP lanes without stack allocation. A constructor or memset is not a heap-allocation proof.
- For little-endian ARM64 integer aggregates, use one/two-lane ABI classification, metadata layout, unique dominating width-preserving copies, byte-aligned selection and native FMOV width. Capture the incoming aggregate once; descend to scalar leaves even when a nested member fills the complete range. Reject HFA, missing widths, narrowing, padding, redefinitions and incomplete coverage.
- GP-to-FP FMOV is a bit transfer. Ordinary Move alone does not prove reinterpretation. Same-address shift-lifter conversions require matching signedness and native width.
- Nullable public-reader recovery requires actual core-library/metadata identity, closed arguments, exact field identity/layout/range and public zero-argument signatures. Support Mono value/has_value and newer hasValue/value layouts. Use HasValue and GetValueOrDefault(), never throwing Value. Writes, addresses, pointer owners, phis and ordered/incomplete loads remain untouched.
- Parameters have implicit entry definitions: one explicit write can already invalidate forwarding of a pre-write snapshot, even if MultiplyDefined is false. Packed source forwarding must reject explicit parameter definitions.
- 2486 Core (+58,44512 emitted-IL executions),73 behavior groups,3x872 identical exports,119 warnings. Frozen387:2 actual field-value failures+35 assertions; frozen388:16 assertions. The exported timeout selection/cache expression executes12000 cases; whole Send/locking/serialization and native exception mapping are excluded. Audit339 unchanged,25 write gaps unresolved. Intermediate388 private fields failed C# compilation and were not accepted. See work/full389/aggregate-proof.json and progress6.64; never rerun accept389.

## 118. Deferred pair-return provenance and core-library pair readers (snap391)
- Keep value type, address provenance, access width and lifetime independent. ARM64 pair returns are captured values; neither struct typing nor a pointer proves stack/heap residence.
- Preserve an explicit link from the synthetic low-lane snapshot to its producing call even when shared generic candidates disagree. Keep the definite type marker unset in that case. Copy cleanup preserves tentative origins; it does not certify their types.
- Recheck the current resolved call: closed 9..16-byte non-HFA managed return, signature argument layout, exact source/destination and unique definition, immediate same-block snapshot with no intervening effects. Reject stale calls/types, changed destinations, parameters, frame cells and redefinitions. Clear the link on opcode changes.
- Scalar low-lane recovery requires exact nested first-leaf layout, Boolean/integer type identity, native copy and consumer widths; snapshot immediately after the aggregate copy. Whole-value readers remain independent of later producer storage mutations. Unknown/partial/ordered/FP stores, enums and incomplete layouts remain unsupported.
- Lift actual core-library KeyValuePair<K,V> field reads to public Key/Value only with real metadata identity, closed arguments, concrete field identity/layout/range and public no-argument getter signatures. Do not generalize field names across user types, or consume writes/address/phi/pointer accesses.
- 2713 Core (+227;194000 emitted-IL executions),74 behavior groups,3x872 identical exports,118 warnings. Frozen389/390 yield186/91 recognition/refusal assertions, not runtime-value errors. Complete exported SetBigNumSymbol executes12000 cases with actual CLR Dictionary/List/LINQ; other changed methods and native allocation/class-init/exception mapping are not fully proved. Audit339 exactly unchanged,25 write gaps unresolved. Intermediate390 was not accepted. See progress6.65 and work/full391/aggregate-proof.json; never rerun accept391.

## 119. Native field representations, word results and FP domains (snap396)
- Keep type, storage provenance, access width and lifetime independent. A value type may live in registers, stack cells, heap fields/arrays or boxed objects; a pointer alone does not identify heap storage.
- Ordinary exact 4/8-byte GP field transfers preserve float/double representations. Recover the metadata-proved nested first leaf, emit BitCast and retain W zero extension. Reject unknown/partial/ordered transfers, pointer owners and mutable/redefined results. Do not relax the existing FP-bank rule to guess a scalar field.
- Retype a proven independent W arithmetic result without invalidating other result/Phi types. Invalidating an entire dependent region per operation makes loop results erase one another and prevents fixed-point convergence. Preserve signed I4 consumers and explicit conversions.
- A signed/unsigned 32/64-bit integer pair has identical stored bits only for a proved complete ordinary GP store with matching width/register facts. Keep the original array bounds, field-layout coverage and source-stability proof. Do not infer FP casts, enum conversions or partial fields from equal sizes.
- Retain scalar native FP width through FADD/FSUB/FMUL/FDIV/FNEG. Do not apply integer identities to FP operations; x+0 changes negative zero and arithmetic can quiet signaling NaNs. Load integer-held FP operands as representations, including unary zero, and clear domain metadata on opcode changes.
- 2844 Core (+131;156002 emitted-IL executions),75 behavior groups,3x872 identical exports,117 warnings. Complete Update executes12000 cases with real CLR Stack and explicit clock/curve/callback bindings. Other methods, native allocation/class-init/exception mapping and general memory SSA are not all proved. Audit339 has11 source Int32-to-UInt32 annotation changes only; identities/targets/native widths unchanged;25 write gaps remain.392/394/395 were not accepted. Explicit-preheader loop tests do not prove the separately observed same-block back-edge CFG splitting case. See progress6.66 and work/full396/aggregate-proof.json; never rerun accept396.


### 120. CFG拆块后的分支归属与前驱唯一性（snap397）
- 分支指向自身块内部时，SplitAndCreate会移动terminator和原有后继。taken边必须从含terminator的新尾块发出，旧前缀块只顺序进入尾块。不能用拆块前保存的source对象接边，否则前缀重复进入导致Phi中混入未定义入口值。
- CFG前驱集合以块为单位；taken和fallthrough到同一块时不重复添加。末尾条件分支有taken与离开指令范围的fallthrough；局部无条件跳转只有taken，不凭位置添加Exit。
- 12组/1800种分支组合与32000次循环执行（其中24000新增）验证内部/跨块/自回边、多次拆块、分支目标相同与W/X结果；冻结396同一测试20失败（8实际值、12图结构）。合成native fixture必须设置方法起点/字节范围，避免内部B按外部尾调用解释。
- 两个原样完整导出表方法6000调用、76行为组、Core2868、3×872一致；117→111warning，memory339原始stores无变化。一般不可达SCC dominator、别名/memory SSA和其余变化方法完整语义未证明。类型与地址来源不能互相替代：struct≠stack，pointer≠heap。


### 121. frame内部字段别名必须与值快照分开（snap400）
- 值类型/指针种类不决定栈/堆归属；分别追踪地址来源、metadata类型、范围、生命周期和别名。同一精确字段的内部地址与父对象地址必须在调用中共享存储；普通赋值仍是快照。
- 64位frame地址OR只能依据入口对齐的已知低位规范化，offset|mask不能换成offset+mask。AAPCS64入口对齐依据：[ARM aapcs64](https://github.com/ARM-software/abi-aa/blob/main/aapcs64/aapcs64.rst) §6.4.5.1/2；未知调用约定不猜16。
- MethodInfo可细化Envelope<object>这类嵌套值类型中的引用实参，但必须核对相同容器定义、全部类型和方法实参、参数owner与wrapper形状；接收者类型不能补全method泛型实参，隐藏metadata未解析时延迟传播。值类型替换object不是共享引用体细化。
- 后SSA的frame父/子统一要求同次签名调用的取址合同、精确偏移/字段类型、完整非重叠布局和支配的生命周期。隐式父初始化只接受已证明且无人读取的早期清零区域，未知/非零/有序/旧活跃版本拒绝。泛型字段大小需引用约束或具体布局证据。
- Q传输被拆为多个8byte ISIL后，仍需保存原16/32byte范围与lane偏移。NativeMemoryLane与NativeMemoryAccess分开；前者不能触发标量GP/FP恢复。改变opcode清除来源。零存储不提供托管类型，只提供字节值与范围。
- 3002Core/77行为/三次872一致；新68000实际IL、两完整导出方法12000调用。旧398/399虽然89warning仍有真实别名错误，400才通过新增观察。一般memory SSA、未知逃逸、框架异步调度/native异常与其它完整方法仍未证明。


## 122. Metadata usage格式验证先于类型解释（snap401）
- Usage token是32位编码；64位槽不能仅截取低位就认成类型/字符串/方法。拒绝高32位污染；全局槽必须带未初始化tag，且整个指针读取在文件范围内。tag是槽状态，不能加到也供vtable使用的共同解码器中。
- 不按数值大小、业务方法名、类型名、地址或字符串内容识别。确认存储内容满足格式只能排除伪token，不意味着任意Immediate已证明是地址；一般地址/值来源仍是独立待解问题。
- 原i64证明普通MOV参数49/55/125；相同小整数作为文件地址读到ELF头，截断后曾误判metadata。运行时TBZ bit0和UBFX bits1..28确认全局槽tag/index含义。
- +70 Core，24个合成native MOV样例×1000次真实IL返回；两个完整导出方法24000调用核对常量、身份、null、顺序和外部异常。旧400负对照66为断言失败（24执行前guard），不是66次IL值失败。旧无warning方法将125输出为0，执行验证能抓住。
- 全量74warnings/3072Core/78行为/3×872一致，memory339及25证明缺口不变。删除所有Immediate解析的早期方案导致138warnings，已回退，不属于正式规则。
