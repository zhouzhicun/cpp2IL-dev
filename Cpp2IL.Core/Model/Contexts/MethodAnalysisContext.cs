using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Utils;
using LibCpp2IL;
using LibCpp2IL.Metadata;
using StableNameDotNet.Providers;

namespace Cpp2IL.Core.Model.Contexts;

/// <summary>
/// Represents one method within the application. Can be analyzed to attempt to reconstruct the function body.
/// </summary>
public class MethodAnalysisContext : HasGenericParameters, IMethodInfoProvider, ISIL.IOperand
{
    /// <summary>
    /// The underlying metadata for the method.
    ///
    /// Nullable iff this is a subclass.
    /// </summary>
    public readonly Il2CppMethodDefinition? Definition;

    /// <summary>
    /// The analysis context for the declaring type of this method.
    /// </summary>
    public readonly TypeAnalysisContext? DeclaringType;

    /// <summary>
    /// The address of this method as defined in the underlying metadata.
    /// </summary>
    public virtual ulong UnderlyingPointer => Definition?.MethodPointer ?? throw new("Subclasses of MethodAnalysisContext should override UnderlyingPointer");

    public ulong Rva => UnderlyingPointer == 0 ? 0 : AppContext.Binary.GetRva(UnderlyingPointer);

    /// <summary>
    /// The raw method body as machine code in the active instruction set.
    /// </summary>
    public BinarySlice RawBytes = BinarySlice.Empty;

    /// <summary>Native protected intervals and unwind-only entries, retained independently of normal CFG pruning.
    /// This is evidence for EH recovery, not a claim that CIL exception handlers have been reconstructed.</summary>
    public ElfUnwindIndex.Frame? NativeUnwindInfo;
    public string? NativeUnwindIssue;
    internal NativeExceptionFlow? NativeExceptionFlow { get; set; }

    /// <summary>
    /// The first-stage-analyzed Instruction-Set-Independent Language Instructions.
    /// </summary>
    public List<Instruction>? ConvertedIsil;

    /// <summary>Opt-in immutable instruction evidence; never used as the emitted working graph.</summary>
    public Analysis.Pipeline.InstructionEvidenceArchive? InstructionEvidence { get; internal set; }

    /// <summary>
    /// All ISIL local variables.
    /// </summary>
    public List<LocalVariable> Locals = [];

    /// <summary>
    /// Operands used as parameters.
    /// </summary>
    public List<ISIL.IOperand> ParameterOperands = [];

    /// <summary>
    /// The control flow graph for this method, if one is built.
    /// </summary>
    public ISILControlFlowGraph? ControlFlowGraph;

    /// <summary>
    /// Dominance info for the control flow graph.
    /// </summary>
    public DominatorInfo? DominatorInfo;

    public List<string> AnalysisWarnings = [];

    public static int MaxMethodSizeBytes = 30000; // 30KB

    public List<ParameterAnalysisContext> Parameters = [];

    public List<LocalVariable> ParameterLocals = [];

    /// <summary>
    /// Does this method return void?
    /// </summary>
    public bool IsVoid => ReturnType == AppContext.SystemTypes.SystemVoidType;

    public bool IsStatic => (Attributes & MethodAttributes.Static) != 0;

    public bool IsVirtual => (Attributes & MethodAttributes.Virtual) != 0;

    public bool IsAbstract => (Attributes & MethodAttributes.Abstract) != 0;

    public bool IsNewSlot => (Attributes & MethodAttributes.NewSlot) != 0;

    public bool IsFinal => (Attributes & MethodAttributes.Final) != 0;

    protected override int CustomAttributeIndex => Definition?.customAttributeIndex ?? throw new("Subclasses of MethodAnalysisContext should override CustomAttributeIndex if they have custom attributes");

    public override AssemblyAnalysisContext CustomAttributeAssembly => DeclaringType?.DeclaringAssembly ?? throw new("Subclasses of MethodAnalysisContext should override CustomAttributeAssembly if they have custom attributes");

    public override string DefaultName => Definition?.Name ?? throw new("Subclasses of MethodAnalysisContext should override DefaultName");

    public string FullName => DeclaringType == null ? Name : $"{DeclaringType.FullName}::{Name}";

    public string FullNameWithSignature => $"{ReturnType.FullName} {FullName}({string.Join(", ", Parameters.Select(p => p.HumanReadableSignature))})";

    public virtual MethodAttributes DefaultAttributes => Definition?.Attributes ?? throw new($"Subclasses of MethodAnalysisContext should override {nameof(DefaultAttributes)}");

    public virtual MethodAttributes? OverrideAttributes { get; set; }

    public MethodAttributes Attributes
    {
        get => OverrideAttributes ?? DefaultAttributes;
        set => OverrideAttributes = value;
    }

    public virtual MethodImplAttributes DefaultImplAttributes => Definition?.MethodImplAttributes ?? throw new($"Subclasses of MethodAnalysisContext should override {nameof(DefaultImplAttributes)}");

    public virtual MethodImplAttributes? OverrideImplAttributes { get; set; }

    public MethodImplAttributes ImplAttributes
    {
        get => OverrideImplAttributes ?? DefaultImplAttributes;
        set => OverrideImplAttributes = value;
    }

    public MethodAttributes Visibility
    {
        get
        {
            return Attributes & MethodAttributes.MemberAccessMask;
        }
        set
        {
            Attributes = (Attributes & ~MethodAttributes.MemberAccessMask) | (value & MethodAttributes.MemberAccessMask);
        }
    }

    private List<GenericParameterTypeAnalysisContext>? _genericParameters;
    public override List<GenericParameterTypeAnalysisContext> GenericParameters
    {
        get
        {
            // Lazy load the generic parameters
            _genericParameters ??= Definition?.GenericContainer?.GenericParameters.Select(p => new GenericParameterTypeAnalysisContext(p, this)).ToList() ?? [];
            return _genericParameters;
        }
    }

    private ushort Slot => Definition?.slot ?? ushort.MaxValue;

    public virtual TypeAnalysisContext DefaultReturnType => AppContext.ResolveIl2CppType(Definition?.RawReturnType) ?? throw new($"Subclasses of MethodAnalysisContext should override {nameof(DefaultReturnType)}");

    public TypeAnalysisContext? OverrideReturnType { get; set; }

    //TODO Support custom attributes on return types (v31 feature)
    public TypeAnalysisContext ReturnType
    {
        get => OverrideReturnType ?? DefaultReturnType;
        set => OverrideReturnType = value;
    }

    public MethodAnalysisContext? BaseMethod
    {
        get
        {
            if (Definition == null)
                return null;

            var vtable = DeclaringType?.Definition?.VTable;
            if (vtable == null)
                return null;

            for (var i = 0; i < vtable.Length; ++i)
            {
                var vtableEntry = vtable[i];
                if (vtableEntry is null or { Type: not MetadataUsageType.MethodDef } || vtableEntry.AsMethod() != Definition)
                    continue;

                if (IsInterfaceSlot(this, i))
                {
                    continue;
                }

                var baseType = DeclaringType?.DefaultBaseType;
                while (baseType is not null)
                {
                    if (TryGetMethodForSlot(baseType, i, out var method))
                    {
                        return method;
                    }
                    baseType = baseType.DefaultBaseType;
                }
            }
            return null;
        }
    }

    private List<MethodAnalysisContext>? _overrides;

    /// <summary>
    /// The set of interface methods which this method explicitly overrides.
    /// </summary>
    public List<MethodAnalysisContext> Overrides
    {
        get
        {
            // Lazy load the overrides
            return _overrides ??= GetOverrides().ToList();
        }
    }

    private IEnumerable<MethodAnalysisContext> GetOverrides()
    {
        if (Definition == null)
            return [];

        var declaringTypeDefinition = DeclaringType?.Definition;
        if (declaringTypeDefinition == null)
            return [];

        var vtable = declaringTypeDefinition.VTable;
        if (vtable == null)
            return [];

        return GetOverriddenMethods(declaringTypeDefinition, vtable);

        IEnumerable<MethodAnalysisContext> GetOverriddenMethods(Il2CppTypeDefinition declaringTypeDefinition, MetadataUsage?[] vtable)
        {
            for (var i = 0; i < vtable.Length; ++i)
            {
                var vtableEntry = vtable[i];
                if (vtableEntry is null or { Type: not MetadataUsageType.MethodDef })
                    continue;

                if (vtableEntry.AsMethod() != Definition)
                    continue;

                // Interface inheritance
                foreach (var interfaceOffset in declaringTypeDefinition.InterfaceOffsets)
                {
                    if (i >= interfaceOffset.offset)
                    {
                        var interfaceTypeContext = AppContext.ResolveIl2CppType(interfaceOffset.Type);
                        var slot = i - interfaceOffset.offset;
                        if (TryGetMethodForSlot(interfaceTypeContext, slot, out var method) && !IsInterfaceSlot(method, slot))
                        {
                            yield return method;
                        }
                    }
                }
            }
        }
    }

    private static bool IsInterfaceSlot(MethodAnalysisContext method, int slot)
    {
        var declaringTypeDefinition = method.DeclaringType?.Definition;
        if (declaringTypeDefinition == null)
            return false;

        foreach (var interfaceOffset in declaringTypeDefinition.InterfaceOffsets)
        {
            if (slot >= interfaceOffset.offset)
            {
                var interfaceTypeContext = method.AppContext.ResolveIl2CppType(interfaceOffset.Type);
                if (HasMethodForSlot(interfaceTypeContext, slot - interfaceOffset.offset))
                {
                    return true;
                }
            }
        }
        return false;
    }

    private static bool HasMethodForSlot(TypeAnalysisContext declaringType, int slot)
    {
        if (declaringType is GenericInstanceTypeAnalysisContext genericInstanceType)
        {
            return genericInstanceType.GenericType.Methods.Any(m => m.Slot == slot);
        }
        else
        {
            return declaringType.Methods.Any(m => m.Slot == slot);
        }
    }

    private static bool TryGetMethodForSlot(TypeAnalysisContext declaringType, int slot, [NotNullWhen(true)] out MethodAnalysisContext? method)
    {
        if (declaringType is GenericInstanceTypeAnalysisContext genericInstanceType)
        {
            var genericMethod = genericInstanceType.GenericType.Methods.FirstOrDefault(m => m.Slot == slot);
            if (genericMethod is not null)
            {
                method = new ConcreteGenericMethodAnalysisContext(genericMethod, genericInstanceType.GenericArguments, []);
                return true;
            }
        }
        else
        {
            var baseMethod = declaringType.Methods.FirstOrDefault(m => m.Slot == slot);
            if (baseMethod is not null)
            {
                method = baseMethod;
                return true;
            }
        }

        method = null;
        return false;
    }

    public MethodAnalysisContext(Il2CppMethodDefinition? definition, TypeAnalysisContext parent) : base(definition?.token ?? 0, parent.AppContext)
    {
        DeclaringType = parent;
        Definition = definition;

        if (Definition != null)
        {
            InitCustomAttributeData();

            for (var i = 0; i < Definition.InternalParameterData!.Length; i++)
            {
                var parameterDefinition = Definition.InternalParameterData![i];
                Parameters.Add(new(parameterDefinition, i, this));
            }
        }
    }

    public void EnsureRawBytes()
    {
        //Some abstract methods (on interfaces, no less) apparently have a body? Unity doesn't support default interface methods so idk what's going on here.
        //E.g. UnityEngine.Purchasing.AppleCore.dll: UnityEngine.Purchasing.INativeAppleStore::SetUnityPurchasingCallback on among us (itch.io build)
        if (UnderlyingPointer != 0 && !DefaultAttributes.HasFlag(MethodAttributes.Abstract))
        {
            RawBytes = AppContext.InstructionSet.GetRawBytesForMethod(this, this is AttributeGeneratorMethodAnalysisContext);

            if (RawBytes.Length == 0)
            {
                Logger.VerboseNewline("\t\t\tUnexpectedly got 0-byte method body for " + this + $". Pointer was 0x{UnderlyingPointer:X}", "MAC");
            }
        }
    }

    protected MethodAnalysisContext(ApplicationAnalysisContext context) : base(0, context)
    { }

    [MemberNotNull(nameof(ConvertedIsil))]
    public void Analyze()
    {
        if (MaxMethodSizeBytes != -1 && RawBytes.Length > MaxMethodSizeBytes)
        {
            Logger.WarnNewline($"Method {FullName} is too big ({RawBytes.Length} bytes), skipping analysis.");
            ConvertedIsil = [];
            return;
        }

        if (ConvertedIsil != null)
            return;

        if (UnderlyingPointer == 0)
        {
            ConvertedIsil = [];
            return;
        }

        TypeMemoryLayoutIndex.GetOrCreate(AppContext).EnsurePrepared();
        ConvertedIsil = AppContext.InstructionSet.GetIsilFromMethod(this);
        ParameterOperands = AppContext.InstructionSet.GetParameterOperandsFromMethod(this);

        if (ConvertedIsil.Count == 0)
            return; //Nothing to do, empty function

        // Evidence is an input to recognition, not a debug mode. Only verbose rewrite
        // history is optional; no later pass can erase the initial native/ISIL snapshot.
        InstructionEvidence = new(ConvertedIsil, RawBytes.ToArray(),
            recordHistory: Environment.GetEnvironmentVariable("CPP2IL_PRESERVE_INSTRUCTION_EVIDENCE") == "1"
                || !string.IsNullOrEmpty(Environment.GetEnvironmentVariable("CPP2IL_EVIDENCE_DIRECTORY")));
        ManagedCatchRecovery.Prepare(this);
        ControlFlowGraph = new ISILControlFlowGraph(ConvertedIsil);

        // Exception landing pads are only entered by the unwinder, so nothing in the graph reaches them. IL has no
        // handler table to hang them on, and lifted they only contribute C++ EH runtime calls, so drop them.
        ControlFlowGraph.RemoveUnreachableBlocks();

        // The pads that are guarded from the normal path (cbnz exception-pointer) go too
        ExceptionLandingPadRemover.Run(this);
        Analysis.LocalVariables.Watch(this, "ExceptionLandingPadRemover.Run");


        // Indirect jumps/calls should probably be resolved here before stack analysis

        StackAnalyzer.Analyze(this);
        Analysis.LocalVariables.Watch(this, "StackAnalyzer.Analyze");

        // accesses through a pointer to the frame (an inlined outlined callee's context struct) become frame slots
        FramePointerDereference.Run(this);
        Analysis.LocalVariables.Watch(this, "FramePointerDereference.Run");
        FrameConstructorStorage.Run(this);
        Analysis.LocalVariables.Watch(this, "FrameConstructorStorage.Run");
        FrameStructCopyRecovery.Run(this);
        Analysis.LocalVariables.Watch(this, "FrameStructCopyRecovery.Run");
        FrameIntegerPairCapture.Run(this);
        Analysis.LocalVariables.Watch(this, "FrameIntegerPairCapture.Run");
        StackHfaArgumentCapture.Run(this);
        Analysis.LocalVariables.Watch(this, "StackHfaArgumentCapture.Run");
        FrameBoxValueCapture.Run(this);
        Analysis.LocalVariables.Watch(this, "FrameBoxValueCapture.Run");

        // Dominator info must be computed after stack analysis, which removes unreachable/empty
        // blocks and would otherwise leave the dominator tree out of sync with the graph SSA sees.
        DominatorInfo = new DominatorInfo(ControlFlowGraph);

        // Create locals
        SsaForm.Build(this);
        Analysis.LocalVariables.Watch(this, "SsaForm.Build");
        FramePhiAddressRecovery.Run(this);
        Analysis.LocalVariables.Watch(this, "FramePhiAddressRecovery.Run");
        LocalVariables.CreateAll(this);
        if (AppContext.InstructionSet.CallingConventionResolver is Arm64CallingConventionResolver arm64Convention)
            HfaParameterRecovery.Run(this, arm64Convention);
        Analysis.LocalVariables.Watch(this, "LocalVariables.CreateAll");

        PhiMemoryLoadRecovery.Run(this);
        Analysis.LocalVariables.Watch(this, "PhiMemoryLoadRecovery.Run");

        if (DumpMethod != 0 && DumpMethod >= UnderlyingPointer && DumpMethod < UnderlyingPointer + (ulong)RawBytes.Length)
            foreach (var block in ControlFlowGraph!.Blocks)
                foreach (var instruction in block.Instructions)
                    Logger.VerboseNewline($"[ssa] b{block.ID} {instruction}", "Dump");

        // the SSA phase runs to a fixed point: a type found late resolves fields and calls the earlier rounds could not
        Analysis.Pipeline.PassManager.Run(this, "ssa", SsaPasses.Value);

        SsaForm.Remove(this);
        Analysis.LocalVariables.Watch(this, "SsaForm.Remove");

        // Phi removal leaves a copy per merged version, most of which can share one local
        CopyCoalescer.Run(this);
        Analysis.LocalVariables.Watch(this, "CopyCoalescer.Run");
        ScopedValueRecovery.Run(this);
        Analysis.LocalVariables.Watch(this, "ScopedValueRecovery.Run");

        // Now out of SSA: clean up the per-edge copies that phi removal introduced (a local can have
        // several definitions merging at a join here, so this pass propagates conservatively), then
        // drop dead locals.
        Simplifier.Simplify(this);
        Analysis.LocalVariables.Watch(this, "Simplifier.Simplify");

        RunPostSsaAnalysis();

        if (DumpMethod != 0 && DumpMethod >= UnderlyingPointer && DumpMethod < UnderlyingPointer + (ulong)RawBytes.Length)
        {
            foreach (var block in ControlFlowGraph!.Blocks)
            {
                Logger.VerboseNewline($"block {block.ID} type={block.BlockType} succ=[{string.Join(",", block.Successors.Select(b => b.ID))}]", "Dump");
                foreach (var instruction in block.Instructions)
                    Logger.VerboseNewline($"    {instruction}", "Dump");
            }
        }

        if (UntypedArgCensus)
            ReportUntypedCallArguments();
    }

    // Keep the production tail callable as one unit: native fallback must run outside
    // every managed fixed point, after the last producer and dead-code cleanup.
    internal void RunPostSsaAnalysis()
    {
        Analysis.Pipeline.PassManager.Run(this, "post-ssa", PostSsaPasses.Value);

        // Near-last, as it depends on the final block layout
        EqualityBranchInverter.Run(this);
        Analysis.LocalVariables.Watch(this, "EqualityBranchInverter.Run");

        DeadCodeEliminator.Run(this);
        Analysis.LocalVariables.Watch(this, "DeadCodeEliminator.Run");

        ObjectConstructionRecovery.Run(this);
        Analysis.LocalVariables.Watch(this, "ObjectConstructionRecovery.Run");
        // These final producers run outside the post-SSA loop. Feed their evidence back
        // into semantic recovery before rendering unresolved helpers or emitting CIL.
        if (System.Environment.GetEnvironmentVariable("CPP2IL_LATE_SEMANTIC_REVIEW") != "0")
            LateSemanticReview.Run(this);
        // Project native metadata selections into managed System.Type only after
        // the final native type propagation; class-pointer seeding must not undo it.
        TypeHandleMergeRecovery.Run(this);
        Analysis.LocalVariables.Watch(this, "TypeHandleMergeRecovery.Run");
        // Keep scalar/aggregate emission separation after the last type inference round.
        PackedStructResultRecovery.Run(this);
        Analysis.LocalVariables.Watch(this, "PackedStructResultRecovery.Run");
        NativeFieldReadRecovery.Run(this);
        Analysis.LocalVariables.Watch(this, "NativeFieldReadRecovery.Run");
        RuntimeHelperCallRendering.Run(this);
        Analysis.LocalVariables.Watch(this, "RuntimeHelperCallRendering.Run");
        InstructionEvidence?.BeginStage(ControlFlowGraph!, "final-control-flow");
        try { ConstantBranchFolder.RunPostSsa(this); }
        finally { InstructionEvidence?.EndStage(); }
        Analysis.LocalVariables.Watch(this, "ConstantBranchFolder.RunPostSsa");
        LateReturnCarrierRecovery.Run(this);
        Analysis.LocalVariables.Watch(this, "LateReturnCarrierRecovery.Run");
        ManagedFieldAccessRecovery.Run(this);
        Analysis.LocalVariables.Watch(this, "ManagedFieldAccessRecovery.Run");
        DeadCodeEliminator.Run(this);
        LocalVariables.RemoveUnused(this);
        Analysis.LocalVariables.Watch(this, "LocalVariables.RemoveUnused");

        InstructionEvidence?.BeginStage(ControlFlowGraph!, "final-native-address-types");
        try { LateNativeAddressTyping.Run(this); }
        finally { InstructionEvidence?.EndStage(); }
        Analysis.LocalVariables.Watch(this, "LateNativeAddressTyping.Run");
    }

    private static readonly bool UntypedArgCensus = System.Environment.GetEnvironmentVariable("CPP2IL_UNTYPED_ARG_CENSUS") == "1";

    // Every call argument that is still an untyped local although the callee's prototype names a type for that slot.
    private void ReportUntypedCallArguments()
    {
        var definitionOf = new Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in ControlFlowGraph!.Instructions)
            if (instruction.Destination is LocalVariable defined)
                definitionOf.TryAdd(defined, instruction);

        // every local the IL generator will have to declare as object, with the instruction that produced it
        foreach (var (local, definition) in definitionOf)
        {
            if (local.Type != null && local.Type.FullName != "System.Object")
                continue;
            var callee = definition.IsCall && definition.Operands.Count > 0 ? " callee=" + (definition.Operands[0] switch
            {
                MethodAnalysisContext target => (target.DeclaringType?.Name ?? "?") + "::" + target.Name + (target is ConcreteGenericMethodAnalysisContext ? "<>" : "") + " ret=" + (target.ReturnType?.FullName ?? "?"),
                Immediate immediate => "0x" + immediate.UnsignedValue.ToString("X"),
                StringLiteral literal => "\"" + literal.Value + "\"",
                var other => other.GetType().Name,
            }) : "";
            var shape = definition.OpCode + callee + (definition.Operands.Count > 1 ? " " + string.Join(",", definition.Operands.Skip(1).Select(o => o switch
            {
                LocalVariable { Type: { } t } => t.FullName == "System.Object" ? "obj" : "typed",
                LocalVariable => "untyped",
                Immediate => "const",
                FieldReference f => "field:" + f.Field.FieldType?.FullName,
                _ => o.GetType().Name,
            })) : "");
            Logger.VerboseNewline($"objlocal | {(local.Type == null ? "null" : "object")} | {shape} | {DeclaringType?.Name}::{Name}", "UntypedArg");
        }

        foreach (var instruction in ControlFlowGraph.Instructions)
        {
            if (!instruction.IsCall || instruction.Operands[0] is not MethodAnalysisContext callee)
                continue;

            var deferred = Analysis.GenericTypePreservation.ShouldDeferSharedGenericTyping(instruction, callee);
            var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
            var paramOffset = firstArg + (callee.IsStatic ? 0 : 1);



            for (var i = paramOffset; i < instruction.Operands.Count; i++)
            {
                var parameterIndex = i - paramOffset;
                if (parameterIndex > callee.Parameters.Count - 1)
                    continue;
                var parameterType = callee.Parameters[parameterIndex].ParameterType;
                if (parameterType == null || parameterType.FullName is "System.Object" or null)
                    continue;

                string shape;
                string actual;
                LocalVariable? subject = null;
                switch (instruction.Operands[i])
                {
                    case LocalVariable argument:
                        subject = argument;
                        actual = argument.Type?.FullName ?? "null";
                        shape = "local";
                        break;
                    case MemoryOperand { Base: LocalVariable pointerBase } memory:
                        subject = pointerBase;
                        actual = pointerBase.Type?.FullName ?? "null";
                        shape = memory.Index == null && memory.Addend == 0 ? "deref" : "deref+off";
                        break;
                    case AddressOf { Target: LocalVariable addressed }:
                        subject = addressed;
                        actual = addressed.Type?.FullName ?? "null";
                        shape = "addrof";
                        break;
                    default:
                        continue;
                }

                if (actual is not ("null" or "System.Object"))
                    continue;

                Logger.VerboseNewline($"argmiss | {shape} | {DeclaringType?.Name}::{Name} | p{parameterIndex} | have={actual} | want={parameterType.FullName} ({parameterType.GetType().Name}) | deferred={deferred} | def={(subject != null && definitionOf.TryGetValue(subject, out var ad) ? ad.ToString() : "?")} | callee={callee.FullName}", "UntypedArg");
            }
        }
    }


    // The SSA-phase passes in their historical order. The manager repeats the whole list until a round changes
    // nothing, which replaces the hand-written second and third runs of the resolvers.
    private static readonly System.Lazy<System.Collections.Generic.IReadOnlyList<Analysis.Pipeline.IAnalysisPass>> SsaPasses = new(BuildSsaPasses);
    private static readonly System.Lazy<System.Collections.Generic.IReadOnlyList<Analysis.Pipeline.IAnalysisPass>> PostSsaPasses = new(BuildPostSsaPasses);

    private static System.Collections.Generic.IReadOnlyList<Analysis.Pipeline.IAnalysisPass> BuildSsaPasses()
    {
        const Analysis.Pipeline.AnalysisPhase P = Analysis.Pipeline.AnalysisPhase.Ssa;
        var passes = new System.Collections.Generic.List<Analysis.Pipeline.IAnalysisPass>
        {
            Analysis.Pipeline.DelegatePass.Of("FiniteIntegerBranchRecovery.Run", P, m => FiniteIntegerBranchRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("PhiEdgeConstantRecovery.Run", P, m => PhiEdgeConstantRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("EarlyCallRecovery.CaptureNativeEvidence", P, m => EarlyCallRecovery.CaptureNativeEvidence(m)),
            Analysis.Pipeline.DelegatePass.Of("UnusedReceiverRecovery.Run", P, m => UnusedReceiverRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("UnusedArgumentRecovery.Run", P, m => UnusedArgumentRecovery.Run(m)),
            // Proven whole accesses through &slot become explicit local storage reads/writes.
            Analysis.Pipeline.DelegatePass.Of("PointerStoreFolding.Run", P, m => PointerStoreFolding.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("SimdZeroStorePropagation.Run", P, m => SimdZeroStorePropagation.Run(m)),
            // per-comparison flag arithmetic back into single relational comparisons, then the dead flag computations
            Analysis.Pipeline.DelegatePass.Of("FlagConditionRecovery.Run", P, m => FlagConditionRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("DeadCodeEliminator.Run", P, m => DeadCodeEliminator.Run(m)),
            // the stack protector around a frame with a by-value struct: not managed code, cut it
            Analysis.Pipeline.DelegatePass.Of("StackProtectorRemover.Run", P, m => StackProtectorRemover.Run(m)),
            // memcpy(&a, &b, n) is a = b
            Analysis.Pipeline.DelegatePass.Of("MemoryCopyRecovery.Run", P, m => MemoryCopyRecovery.Run(m)),
            // p = base + k; [p] is [base + k]
            Analysis.Pipeline.DelegatePass.Of("AddressOffsetFolding.Run", P, m => AddressOffsetFolding.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("ScalarFloatConstantLoadRecovery.Run", P, m => ScalarFloatConstantLoadRecovery.Run(m)),
            // call targets, strings and getters, then the type-propagation and field-resolution fixpoint
            Analysis.Pipeline.DelegatePass.Of("MetadataResolver.ResolveAll", P, m => MetadataResolver.ResolveAll(m)),
            Analysis.Pipeline.DelegatePass.Of("KeyFunctionRecovery.Run", P, m => KeyFunctionRecovery.Run(m)),
            // a resolved void callee has no result register
            Analysis.Pipeline.DelegatePass.Of("VoidCallNormalizer.Run", P, m => VoidCallNormalizer.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("CxxThrowRecovery.Run", P, m => CxxThrowRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("MultiDimArrayRecovery.RecoverAllocations", P, m => MultiDimArrayRecovery.RecoverAllocations(m)),
            // Element types must reach virtual calls and field resolution while SSA identities are intact.
            Analysis.Pipeline.DelegatePass.Of("MultiDimArrayRecovery.Run", P, m => MultiDimArrayRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("ReflectionHelperRecovery.Run", P, m => ReflectionHelperRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("KeyFunctionArgumentTrimmer.Run", P, m => KeyFunctionArgumentTrimmer.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("DeadCodeEliminator.Run", P, m => DeadCodeEliminator.Run(m)),
            // il2cpp_codegen_initialize_runtime_metadata / initialize_method guards
            Analysis.Pipeline.DelegatePass.Of("MetadataInitGuardRemover.Run", P, m => MetadataInitGuardRemover.Run(m)),
            // (T)boxed: the inlined element_class check + throw is the unbox's own type test
            Analysis.Pipeline.DelegatePass.Of("UnboxCheckRecovery.Run", P, m => UnboxCheckRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("WriteBarrierRecovery.Run", P, m => WriteBarrierRecovery.Run(m)),
            // Metadata and ABI remapping may have exposed signatures unavailable in the first call round.
            Analysis.Pipeline.DelegatePass.Of("EarlyCallRecovery.Run(after metadata)", P, m => EarlyCallRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("InterfaceDispatchRecovery.Run", P, m => InterfaceDispatchRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("LocalVariables.ResolveTypesAndFields", P, m => LocalVariables.ResolveTypesAndFields(m)),
            Analysis.Pipeline.DelegatePass.Of("FrameHfaBoxRecovery.Run", P, m => FrameHfaBoxRecovery.Run(m)),
            // Preserve checked array/index snapshots while both SSA identities and
            // the native unsigned bounds guards still exist. Later counter reuse
            // must not change the meaning of a previously computed interior pointer.
            Analysis.Pipeline.DelegatePass.Of("CheckedArrayAccessRecovery.Run(early)", P, m => CheckedArrayAccessRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("AggregateArrayLoadRecovery.Run", P, m => AggregateArrayLoadRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("GenericArrayDefaultStoreRecovery.Run", P, m => GenericArrayDefaultStoreRecovery.Run(m)),
            // Packed/zero stores can span multiple fields. Prove their metadata region while
            // native bounds checks still exist, before element recovery consumes those guards.
            Analysis.Pipeline.DelegatePass.Of("ArrayFieldStoreRecovery.Run(early)", P, m => ArrayFieldStoreRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("ArrayElementAddressRecovery.Run", P, m => ArrayElementAddressRecovery.Run(m)),
            // Retain native range guards long enough to relate separately carried byte offsets
            // to the checked loop index. Field types must reach virtual calls before ABI lowering.
            Analysis.Pipeline.DelegatePass.Of("ArrayByteOffsetInductionRecovery.Run(early)", P, m =>
            {
                var recovered = ArrayByteOffsetInductionRecovery.Run(m);
                recovered |= ArrayFieldStoreRecovery.RecoverScalarElements(m);
                if (recovered)
                {
                    LocalVariables.ResolveTypesAndFields(m);
                }
            }),
            // what the SIMD anchors stand for, now that their operands are typed
            Analysis.Pipeline.DelegatePass.Of("ArrayPointerInductionRecovery.Run", P, m => ArrayPointerInductionRecovery.Run(m)),
            // Element-address recovery needs the native bounds guard as its proof. Only discard
            // the explicit checks after those consumers have seen the typed call/array evidence.
            Analysis.Pipeline.DelegatePass.Of("InjectedCheckRemover.Run", P, m => InjectedCheckRemover.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("IdiomRecovery.Run", P, m => { if (IdiomRecovery.Run(m)) LocalVariables.ResolveTypesAndFields(m); }),
            // "obj is SomeClass" walks the class hierarchy inline; fold it back into isinst
            Analysis.Pipeline.DelegatePass.Of("TypeHierarchyCheckRecovery.Run", P, m => TypeHierarchyCheckRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("TypeHierarchyValueRecovery.Run", P, m => TypeHierarchyValueRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("IdiomRecovery.Run(after type tests)", P, m => { if (IdiomRecovery.Run(m)) LocalVariables.ResolveTypesAndFields(m); }),
            // the element_class comparison shared generic code makes for (T)obj
            Analysis.Pipeline.DelegatePass.Of("ElementClassCheckRecovery.Run", P, m => ElementClassCheckRecovery.Run(m)),
            // the type a test established follows the object into the guarded code
            Analysis.Pipeline.DelegatePass.Of("CastScopeTypePropagation.Run", P, m => { if (CastScopeTypePropagation.Run(m)) LocalVariables.ResolveTypesAndFields(m); }),
            // needs the MethodInfo* receivers typed
            Analysis.Pipeline.DelegatePass.Of("MetadataInitGuardRemover.RunRgctx", P, m => MetadataInitGuardRemover.RunRgctx(m)),
            Analysis.Pipeline.DelegatePass.Of("MetadataInitGuardRemover.RewriteUnguardedInits", P, m => MetadataInitGuardRemover.RewriteUnguardedInits(m)),
            // needs the delegate locals typed
            Analysis.Pipeline.DelegatePass.Of("DelegateInvokeRecovery.Run", P, m => DelegateInvokeRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("BooleanFlagSimplifier.Run", P, m => BooleanFlagSimplifier.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("DeadCodeEliminator.Run", P, m => DeadCodeEliminator.Run(m)),
            // copy/constant propagation in SSA: forwarding a value is an unconditional global substitution
            Analysis.Pipeline.DelegatePass.Of("SsaSimplifier.Run", P, m => SsaSimplifier.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("VectorConstantLoadRecovery.Run", P, m => VectorConstantLoadRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("ConstantFolder+SsaSimplifier", P, m => { for (var i = 0; i < 8 && ConstantFolder.Run(m); i++) SsaSimplifier.Run(m); }),
            Analysis.Pipeline.DelegatePass.Of("ReflectionMethodRecovery.ResolveConstantPaths", P, m => ReflectionMethodRecovery.ResolveConstantPaths(m)),
            Analysis.Pipeline.DelegatePass.Of("InternalCallGuardRemover.Run", P, m => InternalCallGuardRemover.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("KeyFunctionRecovery.Run", P, m => KeyFunctionRecovery.Run(m)),
            // copies are folded now, so a call through a MethodInfo pointer sees its methodof directly
            Analysis.Pipeline.DelegatePass.Of("MetadataResolver.ResolveMethodInfoPointerCalls", P, m => MetadataResolver.ResolveMethodInfoPointerCalls(m)),
            Analysis.Pipeline.DelegatePass.Of("MemoryCopyRecovery.Run(late)", P, m => MemoryCopyRecovery.Run(m, late: true)),
            // &struct + k interior pointers exposed by copy propagation resolve into fields
            Analysis.Pipeline.DelegatePass.Of("MetadataResolver.ResolveFieldOffsets", P, m => MetadataResolver.ResolveFieldOffsets(m)),
            // an unbox whose class check the compiler dropped is typed by where the value visibly lands
            Analysis.Pipeline.DelegatePass.Of("BoxValueRecovery.Run", P, m => BoxValueRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("FrameScalarBoxRecovery.Run", P, m => FrameScalarBoxRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("SsaPathDependentBoxRecovery.Run", P, m => SsaPathDependentBoxRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("UncheckedUnboxRecovery.Run", P, m => UncheckedUnboxRecovery.Run(m)),
            // every call has resolved by now: drop their stale argument registers
            Analysis.Pipeline.DelegatePass.Of("CallArgumentTrimmer.Run", P, m => CallArgumentTrimmer.Run(m)),
        };
        if (LatePasses)
        {
            // a tail-merged virtual call (one indirect call fed by several vtable entries through a phi)
            passes.Add(Analysis.Pipeline.DelegatePass.Of("MultiTargetVirtualCall", P, m => MultiTargetVirtualCall.Run(m)));
            passes.Add(Analysis.Pipeline.DelegatePass.Of("DelegateInvokeRecovery.Run", P, m => DelegateInvokeRecovery.Run(m)));
            passes.Add(Analysis.Pipeline.DelegatePass.Of("MetadataResolver.ResolveMethodInfoPointerCalls", P, m => MetadataResolver.ResolveMethodInfoPointerCalls(m)));
            passes.Add(Analysis.Pipeline.DelegatePass.Of("InterfaceDispatchRecovery.Run", P, m => InterfaceDispatchRecovery.Run(m)));
            passes.Add(Analysis.Pipeline.DelegatePass.Of("CallArgumentTrimmer.Run", P, m => CallArgumentTrimmer.Run(m)));
        }
        // the calls the late passes resolved type their results and arguments like any other
        passes.Add(Analysis.Pipeline.DelegatePass.Of("LocalVariables.ResolveTypesAndFields", P, m => LocalVariables.ResolveTypesAndFields(m)));
        // A scalar W argument can consume the low field of an X-register value-type return.
        passes.Add(Analysis.Pipeline.DelegatePass.Of("IntegerAggregateWordArgumentRecovery.Run", P,
            m => IntegerAggregateWordArgumentRecovery.Run(m)));
        passes.Add(Analysis.Pipeline.DelegatePass.Of("IntegerPairArgumentRecovery.LowerPacks", P, m => IntegerPairArgumentRecovery.LowerPacks(m)));
        passes.Add(Analysis.Pipeline.DelegatePass.Of("HfaValueRecovery.Run", P, m => HfaValueRecovery.Run(m)));
        passes.Add(Analysis.Pipeline.DelegatePass.Of("ScalarFloatAggregateRecovery.Run", P, m => ScalarFloatAggregateRecovery.Run(m)));
        passes.Add(Analysis.Pipeline.DelegatePass.Of("PackedFloatSnapshotRecovery.Run", P, m => PackedFloatSnapshotRecovery.Run(m)));
        passes.Add(Analysis.Pipeline.DelegatePass.Of("AggregateLaneStoreRecovery.Run", P, m => AggregateLaneStoreRecovery.Run(m)));
        passes.Add(Analysis.Pipeline.DelegatePass.Of("AggregateArrayStoreRecovery.Run", P, m => AggregateArrayStoreRecovery.Run(m)));
        passes.Add(Analysis.Pipeline.DelegatePass.Of("ArrayInductionAddressRecovery.Run", P, m => ArrayInductionAddressRecovery.Run(m)));
        passes.Add(Analysis.Pipeline.DelegatePass.Of("ArrayFieldStoreRecovery.Run", P, m => ArrayFieldStoreRecovery.Run(m)));
        // Exact metadata handles can meet in a phi. Pair the constructor while that
        // incoming-value evidence still exists, before SSA removal turns it into writes.
        passes.Add(Analysis.Pipeline.DelegatePass.Of("ObjectConstructionRecovery.Run(SSA)", P, m => ObjectConstructionRecovery.Run(m)));
        if (LatePasses)
            passes.Add(Analysis.Pipeline.DelegatePass.Of("CallArgumentTrimmer.Run", P, m => CallArgumentTrimmer.Run(m)));
        // the deferred interface lookup excisions, once nothing else reads their values
        passes.Add(Analysis.Pipeline.DelegatePass.Of("SpanSemanticRecovery.RecoverSlices", P, m => SpanSemanticRecovery.RecoverSlices(m)));
        passes.Add(Analysis.Pipeline.DelegatePass.Of("InterfaceDispatchRecovery.RetryExcisions", P, m => InterfaceDispatchRecovery.RetryExcisions(m)));
        passes.Add(Analysis.Pipeline.DelegatePass.Of("SsaPathDependentBoxRecovery.Run", P, m => SsaPathDependentBoxRecovery.Run(m)));
        passes.Add(Analysis.Pipeline.DelegatePass.Of("UncheckedUnboxRecovery.Run", P, m => UncheckedUnboxRecovery.Run(m)));
        if (LatePasses)
            passes.Add(Analysis.Pipeline.DelegatePass.Of("DelegateInvokeRecovery.Run", P, m => DelegateInvokeRecovery.Run(m)));
        return passes;
    }

    private static System.Collections.Generic.IReadOnlyList<Analysis.Pipeline.IAnalysisPass> BuildPostSsaPasses()
    {
        const Analysis.Pipeline.AnalysisPhase P = Analysis.Pipeline.AnalysisPhase.PostSsa;
        return new System.Collections.Generic.List<Analysis.Pipeline.IAnalysisPass>
        {
            // a MethodInfo-pointer call whose pointer load only just got folded into it
            Analysis.Pipeline.DelegatePass.Of("MetadataResolver.ResolveMethodInfoPointerCalls", P, m => MetadataResolver.ResolveMethodInfoPointerCalls(m)),
            Analysis.Pipeline.DelegatePass.Of("VoidCallNormalizer.Run", P, m => VoidCallNormalizer.Run(m)),
            // slot-by-slot struct copies read as one assignment now that the copies through registers are folded
            Analysis.Pipeline.DelegatePass.Of("StructSlotFieldTyping.CoalesceCopies", P, m => StructSlotFieldTyping.CoalesceCopies(m)),
            Analysis.Pipeline.DelegatePass.Of("FloatLiteralRecovery.Run", P, m => FloatLiteralRecovery.Run(m)),
            // the array type and length reach the allocation call as operands after copy propagation has inlined them
            Analysis.Pipeline.DelegatePass.Of("ArrayRecovery.Run", P, m => ArrayRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("MultiDimArrayRecovery.Run", P, m => MultiDimArrayRecovery.Run(m)),
            // inlined List<T> members back into calls, now that _items/_size/_version and the element accesses are visible
            Analysis.Pipeline.DelegatePass.Of("CollectionIdiomRecovery.Run", P, m => CollectionIdiomRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("SpanSemanticRecovery.RecoverLengths", P, m => SpanSemanticRecovery.RecoverLengths(m)),
            Analysis.Pipeline.DelegatePass.Of("NullableSemanticRecovery.Run", P, m => NullableSemanticRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("CoreLibraryKeyValuePairReaders", P, m => NullableSemanticRecovery.RunKeyValuePairs(m)),
            Analysis.Pipeline.DelegatePass.Of("LocalVariables.TypeAddressedLocals", P, m => LocalVariables.TypeAddressedLocals(m)),
            // temporaries the metadata cannot name: bool/int from their definitions rather than object
            Analysis.Pipeline.DelegatePass.Of("UntypedLocalFallback.Run", P, m => UntypedLocalFallback.Run(m)),
            // the types those passes established flow through the remaining copies and phis, into fields and calls
            Analysis.Pipeline.DelegatePass.Of("LocalVariables.PropagateTypes", P, m => LocalVariables.PropagateTypes(m)),
            Analysis.Pipeline.DelegatePass.Of("LocalVariables.ResolveTypesAndFields", P, m => LocalVariables.ResolveTypesAndFields(m)),
            Analysis.Pipeline.DelegatePass.Of("FrameInteriorAliasRecovery.Run", P, m => FrameInteriorAliasRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("UncheckedUnboxRecovery.Run", P, m => UncheckedUnboxRecovery.Run(m)),
            // a box whose class each predecessor chose is sunk into them
            Analysis.Pipeline.DelegatePass.Of("PathDependentBoxRecovery.Run", P, m => PathDependentBoxRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("ArrayRecovery.Run", P, m => ArrayRecovery.Run(m)),
            // delegates whose receiver (an out-parameter stack slot, a phi of field loads) was typed only now
            Analysis.Pipeline.DelegatePass.Of("DelegateInvokeRecovery.Run(late)", P, m => DelegateInvokeRecovery.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("ConstantBranchFolder.Run", P, m => ConstantBranchFolder.Run(m)),
            // any argument registers a resolved call ended up not using are just keeping their definitions alive
            Analysis.Pipeline.DelegatePass.Of("CallArgumentTrimmer.Run", P, m => CallArgumentTrimmer.Run(m)),
            // idioms whose operand types only settled in the late rounds (and the fields their typing now resolves)
            Analysis.Pipeline.DelegatePass.Of("IdiomRecovery.Run(late)", P, m => { if (IdiomRecovery.Run(m)) LocalVariables.ResolveTypesAndFields(m); }),
            // a register local's write that nothing reads before the next write (block liveness, out of SSA)
            Analysis.Pipeline.DelegatePass.Of("DeadCodeEliminator.RunWithLocalStores", P, m => DeadCodeEliminator.RunWithLocalStores(m)),
            Analysis.Pipeline.DelegatePass.Of("DeadStoreSweep.Run", P, m => DeadStoreSweep.Run(m)),
            // a pure loop whose results nobody reads (a dispatch scan left behind by an earlier resolution of its call)
            Analysis.Pipeline.DelegatePass.Of("DeadLoopElimination.Run", P, m => DeadLoopElimination.Run(m)),
            Analysis.Pipeline.DelegatePass.Of("DeadCodeEliminator.Run", P, m => DeadCodeEliminator.Run(m)),
        };
    }

    private static readonly ulong DumpMethod = ulong.TryParse((System.Environment.GetEnvironmentVariable("CPP2IL_DUMP_METHOD") ?? "").Replace("0x", ""), System.Globalization.NumberStyles.HexNumber, null, out var dumpAt) ? dumpAt : 0;

    private static readonly bool LatePasses = System.Environment.GetEnvironmentVariable("CPP2IL_LATE_PASSES") != "0";

    public void AddWarning(string warning) => AnalysisWarnings.Add(warning);

    public void ReleaseAnalysisData()
    {
        ConvertedIsil = null;
        ControlFlowGraph = null;
        DominatorInfo = null;
        // Exporters consume the graph and requested evidence before releasing this method.
        // The archive's instruction/recognition dictionaries otherwise retain the entire
        // working graph even after ControlFlowGraph is cleared. Keep native input, signature
        // metadata, emitted-method bindings and diagnostics available for later inspection.
        InstructionEvidence = null;
        Locals = [];
        ParameterLocals = [];
        ParameterOperands = [];
    }

    public ConcreteGenericMethodAnalysisContext MakeGenericInstanceMethod(params IEnumerable<TypeAnalysisContext> methodGenericParameters)
    {
        if (this is ConcreteGenericMethodAnalysisContext methodOnGenericInstanceType)
        {
            return new ConcreteGenericMethodAnalysisContext(methodOnGenericInstanceType.BaseMethodContext, methodOnGenericInstanceType.TypeGenericParameters, methodGenericParameters);
        }
        else
        {
            return new ConcreteGenericMethodAnalysisContext(this, [], methodGenericParameters);
        }
    }

    public ConcreteGenericMethodAnalysisContext MakeConcreteGenericMethod(IEnumerable<TypeAnalysisContext> typeGenericParameters, IEnumerable<TypeAnalysisContext> methodGenericParameters)
    {
        if (this is ConcreteGenericMethodAnalysisContext)
        {
            throw new InvalidOperationException($"Attempted to make a {nameof(ConcreteGenericMethodAnalysisContext)} concrete: {this}");
        }
        else
        {
            return new ConcreteGenericMethodAnalysisContext(this, typeGenericParameters, methodGenericParameters);
        }
    }

    public override string ToString() => $"Method: {FullName}";

    #region StableNameDot implementation

    ITypeInfoProvider IMethodInfoProvider.ReturnType =>
        Definition!.RawReturnType!.ThisOrElementIsGenericParam()
            ? new GenericParameterTypeInfoProviderWrapper(Definition.RawReturnType!.GetGenericParamName())
            : TypeAnalysisContext.GetSndnProviderForType(AppContext, Definition!.RawReturnType);

    IEnumerable<IParameterInfoProvider> IMethodInfoProvider.ParameterInfoProviders => Parameters;

    string IMethodInfoProvider.MethodName => Name;

    MethodAttributes IMethodInfoProvider.MethodAttributes => Attributes;

    MethodSemantics IMethodInfoProvider.MethodSemantics
    {
        get
        {
            if (DeclaringType != null)
            {
                //This one is a bit trickier, as il2cpp doesn't use semantics.
                foreach (var prop in DeclaringType.Properties)
                {
                    if (prop.Getter == this)
                        return MethodSemantics.Getter;
                    if (prop.Setter == this)
                        return MethodSemantics.Setter;
                }

                foreach (var evt in DeclaringType.Events)
                {
                    if (evt.Adder == this)
                        return MethodSemantics.AddOn;
                    if (evt.Remover == this)
                        return MethodSemantics.RemoveOn;
                    if (evt.Invoker == this)
                        return MethodSemantics.Fire;
                }
            }

            return 0;
        }
    }

    #endregion
}
