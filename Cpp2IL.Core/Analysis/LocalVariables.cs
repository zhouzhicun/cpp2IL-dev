using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Logging;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

public static class LocalVariables
{
    // Per invocation, including its final unchanged sweep; not the sum of all pipeline invocations.
    public static int MaxTypePropagationLoopCount = IterationDiagnostics.Limit("CPP2IL_TYPE_FIELD_ROUNDS", 30);

    private const long StaticFieldsOffset64 = 0xB8;
    private const long StaticFieldsOffset32 = 0x5C;

    public static void CreateAll(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var instructions = cfg.Instructions;

        // Get all registers
        var registers = new List<Register>();
        foreach (var instruction in instructions)
            registers.AddRange(GetRegisters(instruction));

        // Remove duplicates
        registers = registers.Distinct().ToList();

        // Map those to locals
        var locals = new Dictionary<Register, LocalVariable>();
        for (var i = 0; i < registers.Count; i++)
        {
            var register = registers[i];
            locals.Add(register, new LocalVariable($"v{i}", register));
        }

        // Replace registers with locals
        foreach (var instruction in instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                var operand = instruction.Operands[i];

                if (operand is Register register)
                    instruction.SetOperand(i, locals[register]);

                if (operand is AddressOf { Target: Register addressed })
                    instruction.SetOperand(i, new AddressOf(locals[addressed]));

                if (operand is MemoryOperand memory)
                {
                    if (memory.Base != null)
                    {
                        var baseRegister = (Register)memory.Base;
                        memory.Base = locals[baseRegister];
                    }

                    if (memory.Index != null)
                    {
                        var index = (Register)memory.Index;
                        memory.Index = locals[index];
                    }

                    instruction.SetOperand(i, memory);
                }
            }
        }

        method.Locals = locals.Select(kv => kv.Value).ToList();

        // Return local names
        var retValIndex = 0;
        foreach (var instruction in instructions)
        {
            if (instruction.OpCode != OpCode.Return || instruction.Operands.Count != 1) continue;

            var returnLocal = (LocalVariable)instruction.Sources[0];

            returnLocal.Name = $"returnVal{retValIndex + 1}";
            returnLocal.IsReturn = true;
            retValIndex++;
        }

        // Add parameter names
        var paramLocals = new List<LocalVariable>();

        var operandOffset = method.IsStatic ? 0 : 1; // 'this'

        // 'this' param
        if (!method.IsStatic && method.Locals.Count > 0 && method.ParameterOperands.Count > 0)
        {
            var thisOperand = (Register)method.ParameterOperands[0];
            var thisLocal = method.Locals.FirstOrDefault(l => l.Register.Number == thisOperand.Number && l.Register.Version == -1);

            if (thisLocal != null)
            {
                thisLocal.Name = "this";
                thisLocal.IsThis = true;
                paramLocals.Add(thisLocal);
            }
            else
            {
                // the method never reads its receiver (or only reuses the register), which is not a problem for the output
                Logger.VerboseNewline($"'this' local not found for {method.FullName} (operand: {thisOperand})", "Locals");
            }
        }

        // Check if method has MethodInfo*
        var hasMethodInfo = (method.ParameterOperands.Count - operandOffset) > method.Parameters.Count;
        var methodInfoIndex = method.ParameterOperands.Count - 1;

        // Add normal parameter names
        for (var i = 0; i < method.Parameters.Count; i++)
        {
            var operandIndex = i + operandOffset;
            if (hasMethodInfo && operandIndex == methodInfoIndex)
                break; // Skip MethodInfo*

            if (operandIndex >= method.ParameterOperands.Count)
                break;

            if (method.ParameterOperands[operandIndex] is not Register reg)
                continue;

            var local = method.Locals.FirstOrDefault(l => l.Register.Number == reg.Number && l.Register.Version == -1);
            if (local == null)
                continue;

            local.Name = method.Parameters[i].ParameterName;
            local.ParameterIndex = i;
            paramLocals.Add(local);
        }

        // Add MethodInfo*
        if (hasMethodInfo && method.ParameterOperands[methodInfoIndex] is Register methodInfoOperand)
        {
            var methodInfoLocal = method.Locals.FirstOrDefault(l => l.Register.Number == methodInfoOperand.Number && l.Register.Version == -1);

            if (methodInfoLocal != null)
            {
                methodInfoLocal.Name = "methodInfo";
                methodInfoLocal.IsMethodInfo = true;
                paramLocals.Add(methodInfoLocal);
            }
        }

        method.ParameterLocals = paramLocals;

        // The ABI's hidden buffer location names return storage. Fully shared bodies use
        // a GP argument/stack slot before MethodInfo; AAPCS64 oversized aggregates use X8.
        // Direct
        // field accesses use the struct local; a saved native pointer must take its address,
        // not copy the struct value or lose its layout at the next block.
        var bodyBuffer = method.AppContext.InstructionSet.CallingConventionResolver?.NativeBodyReturnBuffer(method);
        Register? bufferRegister = bodyBuffer is Register nativeRegister ? nativeRegister : null;
        if (bodyBuffer is StackOffset bufferSlot)
            bufferRegister = new Register(null, bufferSlot.Offset < 0 ? $"stack_-{-bufferSlot.Offset:X}" : $"stack_{bufferSlot.Offset:X}");
        if (method.AppContext.Binary.PointerSizeBytes == 8 && bufferRegister is { } bufferLocation
            && method.Locals.FirstOrDefault(l => l.Register.Number == bufferLocation.Number && l.Register.Version == -1) is { } bufferLocal)
        {
            bufferLocal.Name = "returnBuffer";
            bufferLocal.Type = method.ReturnType;
            // This local now denotes managed storage, not the physical ABI register.
            // Escaped-slot coalescing must not join later scratch versions of X8 to it.
            bufferLocal.Register = new Register(null, "RETURN_BUFFER_STORAGE");
            foreach (var instruction in cfg.Instructions)
            {
                // The result lives in the incoming hidden storage, not in whichever value
                // occupies its ABI register at RET. Model the same return used by CIL emission
                // before liveness/escape analysis, especially when memcpy reuses X1/X8.
                if (instruction.OpCode == OpCode.Return)
                {
                    if (instruction.Operands.Count == 1 && instruction.Operands[0] is LocalVariable scratch)
                        scratch.IsReturn = false;
                    instruction.SetOperands(bufferLocal);
                }
                if (instruction is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null,
                        IntegerMoveWidth: 64, FloatingMoveWidth: 0, IntegerToFloatBitMoveWidth: 0,
                        Operands: [LocalVariable saved, LocalVariable source] }
                    && ReferenceEquals(source, bufferLocal) && !ReferenceEquals(saved, bufferLocal))
                {
                    instruction.SetOperand(1, new AddressOf(bufferLocal));
                    saved.Type = new ByRefTypeAnalysisContext(method.ReturnType);
                }
            }
            bufferLocal.IsReturn = true;
        }
    }

    public static void RemoveUnused(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        cfg.BuildUseDefLists();

        var usedLocals = new HashSet<LocalVariable>();

        foreach (var block in cfg.Blocks)
        {
            foreach (var local in block.Instructions.SelectMany(i => i.Operands).SelectMany(OperandLocals.Read))
                usedLocals.Add(local);
            foreach (var usedVar in block.Use.OfType<LocalVariable>())
                usedLocals.Add(usedVar);

            foreach (var definedVar in block.Def.OfType<LocalVariable>())
                usedLocals.Add(definedVar);
        }

        method.Locals.RemoveAll(x => !usedLocals.Contains(x));
    }

    private static List<Register> GetRegisters(Instruction instruction)
    {
        var registers = new List<Register>();

        foreach (var operand in instruction.Operands)
        {
            if (operand is AddressOf { Target: Register addressed })
            {
                if (!registers.Contains(addressed))
                    registers.Add(addressed);
            }

            if (operand is Register register)
            {
                if (!registers.Contains(register))
                    registers.Add(register);
            }

            if (operand is MemoryOperand memory)
            {
                if (memory.Base != null)
                {
                    var baseRegister = (Register)memory.Base;
                    if (!registers.Contains(baseRegister))
                        registers.Add(baseRegister);
                }

                if (memory.Index != null)
                {
                    var index = (Register)memory.Index;
                    if (!registers.Contains(index))
                        registers.Add(index);
                }
            }
        }

        return registers;
    }

    /// <summary>
    /// Resolves field accesses and propagates types together, to a fixpoint, while the method is
    /// still in SSA form (every local has a single, version-stable definition).
    ///
    /// The two are mutually enabling and so cannot be ordered as separate passes: a typed base lets
    /// <see cref="MetadataResolver.ResolveFieldOffsets"/> turn <c>[base + offset]</c> into a
    /// <see cref="FieldReference"/>, a resolved field load types its result with the field's type,
    /// and that result is in turn the base of the next access (directly, or after flowing through
    /// moves/phis). Reference constraints are collected together before choosing types; weak consumer bounds
    /// with an unresolved producer are held back until its field/call source can participate.
    /// </summary>
    public static void ResolveTypesAndFields(MethodAnalysisContext method)
    {
        // Seed types from fixed ground truth - the method's own signature, and type-metadata global
        // loads. The reference solver preserves these producer facts independently of consumer scan order.
        SeedSourceTypes(method);
        IntegerAggregateParameterRecovery.Run(method);
        Watch(method, "IntegerAggregateParameterRecovery");
        FrameValueArgumentCopyRecovery.Run(method);
        Watch(method, "FrameValueArgumentCopyRecovery");
        // Complete frame copies need the original native lane chains first. Only then
        // expose remaining implicit parameter/receiver addresses as managed references.
        ValueTypeReceiverAliasRecovery.Run(method);
        // Everywhere there's a CallVoid after a Newobj, we can resolve the constructor call.
        MetadataResolver.ResolveConstructorCalls(method);

        // Everything else is mutually enabling and so runs to a fixpoint: a typed receiver lets an
        // ambiguous call resolve, a resolved call types its return value and arguments, a typed base
        // lets a field offset resolve, a field load types its result, and any of those can be the
        // receiver/base of the next step. Reference choices can become more precise as producer evidence arrives;
        // pending sources cannot bind members using a provisional consumer guess.
        var changed = true;
        using (var iterations = new IterationDiagnostics(method, "type-fields", MaxTypePropagationLoopCount))
        while (changed)
        {
            iterations.BeginRound();
            changed = false;
            bool Step(bool result, string name) { iterations.Rule(result, name); Watch(method, name); return result; }
            changed |= Step(MetadataResolver.RefineSharedGenericCalls(method), "RefineSharedGenericCalls");
            changed |= Step(Inference.ReferenceTypeConstraints.Run(method), "ReferenceTypeConstraints");
            changed |= Step(RefreshRuntimeClassLoads(method), "RefreshRuntimeClassLoads");
            changed |= Step(ReflectionMethodRecovery.Run(method), "ReflectionMethodRecovery");
            changed |= Step(MetadataResolver.ResolveCallsViaMethodInfo(method), "ResolveCallsViaMethodInfo");
            changed |= Step(MetadataResolver.ResolveMethodInfoPointerCalls(method), "ResolveMethodInfoPointerCalls");
            changed |= Step(MetadataResolver.ResolveAmbiguousCalls(method), "ResolveAmbiguousCalls");
            changed |= Step(MetadataResolver.ResolveVirtualCalls(method), "ResolveVirtualCalls");
            changed |= Step(CallResultRecovery.Run(method), "CallResultRecovery");
            // Prove whole-value copies while native frame lanes are still intact. Resolving
            // individual stack offsets first can erase their shared aggregate provenance.
            changed |= Step(AggregateArrayLoadRecovery.Run(method), "AggregateArrayLoadRecovery(early)");
            changed |= Step(FrameStructArgumentRecovery.Run(method), "FrameStructArgumentRecovery");
            changed |= Step(FrameByRefArgumentRecovery.Run(method), "FrameByRefArgumentRecovery");
            // Field offsets first: a field-typed receiver lets a shared generic call be retargeted to the precise
            // instantiation before the call's parameter types are stamped onto locals (types are set once)
            changed |= Step(MetadataResolver.ResolveFieldOffsets(method), "ResolveFieldOffsets");
            changed |= Step(InstanceFieldAddressRecovery.Run(method), "InstanceFieldAddressRecovery");
            changed |= Step(MetadataResolver.RefineSharedGenericCalls(method), "RefineSharedGenericCalls2");
            changed |= Step(PropagateFromCallParameters(method), "PropagateFromCallParameters");
            changed |= Step(RgctxResolver.Run(method), "Rgctx");
            changed |= Step(RuntimeTypeSizeRecovery.Run(method), "RuntimeTypeSize");
            changed |= Step(FullySharedParameterAddressRecovery.Run(method), "FullySharedParameterAddress");
            changed |= Step(RuntimeFieldMetadataRecovery.Run(method), "RuntimeFieldMetadata");
            changed |= Step(RuntimeInvokerRecovery.Run(method), "RuntimeInvoker");
            changed |= Step(RuntimeSizedCopyRecovery.Run(method), "RuntimeSizedCopy");
            changed |= Step(PropagateStaticFieldStorage(method), "PropagateStaticFieldStorage");
            changed |= Step(StaticFieldSelectionRecovery.Run(method), "StaticFieldSelectionRecovery");
            changed |= Step(FrameScalarStoreRecovery.Run(method), "FrameScalarStoreRecovery");
            // Split proved vector snapshots before a Q spill's first eight bytes inherit
            // the entire Vector4 type and collapse its independent second stack slot.
            changed |= Step(PackedFloatSnapshotRecovery.Run(method), "PackedFloatSnapshotRecovery(early)");
            changed |= Step(StructSlotFieldTyping.Run(method), "StructSlotFieldTyping");
            changed |= Step(NativeFieldBitTransferRecovery.Run(method), "NativeFieldBitTransferRecovery");
            changed |= Step(TypeAddressedLocals(method), "TypeAddressedLocals");
            changed |= Step(ExplicitAddressCopyRecovery.Run(method), "ExplicitAddressCopyRecovery");
            changed |= Step(ReferenceSnapshotTyping.Run(method), "ReferenceSnapshotTyping");
            changed |= Step(IntegerAggregateReferenceProjection.Run(method), "IntegerAggregateReferenceProjection");
            changed |= Step(PackedIntegerOperandRecovery.Run(method), "PackedIntegerOperandRecovery");
            changed |= Step(PropagateTypesOnce(method), "PropagateTypesOnce");
            // Keep the original complete-load width while projecting packed Nullable
            // fields; later copy propagation may inline the captured value into its uses.
            changed |= Step(NullablePackedFieldRecovery.Run(method), "NullablePackedFieldRecovery");
            changed |= Step(IntegerWordExtractionRecovery.Run(method), "IntegerWordExtractionRecovery");
            iterations.EndRound(changed);
        }

        // The return type is the weakest evidence: a register returned on one path may carry something else on
        // another (the field that was null-checked, before the call whose result is really returned), so it only
        // types what nothing else did, and the consequences get one more round
        if (PropagateFromReturn(method))
        {
            using var iterations = new IterationDiagnostics(method, "return-types", ReturnTypeRounds);
            var again = true;
            for (var round = 0; again && round < ReturnTypeRounds; round++)
            {
                iterations.BeginRound();
                again = iterations.Rule(PropagateTypesOnce(method), "PropagateTypesOnce")
                    | iterations.Rule(MetadataResolver.ResolveFieldOffsets(method), "ResolveFieldOffsets")
                    | iterations.Rule(MetadataResolver.ResolveVirtualCalls(method), "ResolveVirtualCalls");
                iterations.EndRound(again);
            }
            if (again) iterations.AtExistingCap();
        }

    }

    private static readonly int ReturnTypeRounds = IterationDiagnostics.Limit("CPP2IL_RETURN_TYPE_ROUNDS", 8);

    // Shared by the first call-signature round and subsequent field/layout recovery. A metadata pointer is
    // identified before any consumer can mistake it for a managed receiver; signature locals keep their contract.
    internal static void SeedSourceTypes(MethodAnalysisContext method)
    {
        PropagateFromParameters(method);
        SeedRuntimeClassTypes(method);
        SeedNewobjResults(method);
        SeedMethodInfoTypes(method);
        SeedComparisonResults(method);
        SeedFloatLiterals(method);
    }

    internal static bool RefreshRuntimeClassLoads(MethodAnalysisContext method)
    {
        var changed = false;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable source }] }
                && HasReferenceObjectHeader(source.Type))
                changed |= PropagateMove(instruction, method.AppContext.Binary.PointerSizeBytes);
        return changed;
    }

    // T remains T in the managed signature. A class constraint nevertheless proves that [T + 0]
    // is an object header, so the virtual resolver can consult the bound without erasing the value.
    // An interface-only or System.Object bound does not exclude unboxed value-type instantiations.
    internal static bool HasReferenceObjectHeader(TypeAnalysisContext? type)
    {
        var seen = new HashSet<TypeAnalysisContext>();
        return Check(type);
        bool Check(TypeAnalysisContext? candidate)
        {
            if (candidate is not GenericParameterTypeAnalysisContext parameter)
                return Inference.ReferenceTypeConstraints.IsReference(candidate);
            if (!seen.Add(parameter) || (parameter.Attributes & System.Reflection.GenericParameterAttributes.NotNullableValueTypeConstraint) != 0)
                return false;
            if ((parameter.Attributes & System.Reflection.GenericParameterAttributes.ReferenceTypeConstraint) != 0)
                return true;
            return parameter.ConstraintTypes.Any(bound => bound is GenericParameterTypeAnalysisContext ? Check(bound) :
                !bound.IsInterface && bound.FullName is not ("System.Object" or "System.ValueType" or "System.Enum") && Check(bound));
        }
    }

    internal static readonly string? WatchedRegister = System.Environment.GetEnvironmentVariable("CPP2IL_WATCH_LOCAL");
    private static readonly HashSet<LocalVariable> WatchedSeen = [];

    // debugging aid: reports the pass that first typed the local whose register name is CPP2IL_WATCH_LOCAL
    // debugging aid: CPP2IL_TRACE_METHOD=0x<addr> + CPP2IL_TRACE_DIR=<dir> writes the method's ISIL after every pass
    private static readonly ulong TraceMethod = ulong.TryParse((System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_METHOD") ?? "").Replace("0x", ""), System.Globalization.NumberStyles.HexNumber, null, out var traceAt) ? traceAt : 0;
    private static readonly string? TraceDir = System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_DIR");
    private static readonly int TraceStageLimit = int.TryParse(System.Environment.GetEnvironmentVariable("CPP2IL_TRACE_MAX_STAGES"), out var traceLimit) && traceLimit > 0 ? traceLimit : int.MaxValue;
    [System.ThreadStatic] private static int _traceIndex;
    [System.ThreadStatic] private static int _traceTypeEvents;
    internal static bool TracingTypeChanges(MethodAnalysisContext method) => TraceDir != null && TraceMethod != 0
        && method.UnderlyingPointer == TraceMethod && _traceTypeEvents < 256;
    internal static void TraceTypeChange(MethodAnalysisContext method, string rule, string before, Instruction instruction)
    {
        if (!TracingTypeChanges(method)) return;
        System.IO.Directory.CreateDirectory(TraceDir!);
        System.IO.File.AppendAllText(System.IO.Path.Combine(TraceDir!, "type-transitions.log"),
            $"{_traceTypeEvents++} {rule}: {before}\n  => {instruction}\n");
    }

    public static void Watch(MethodAnalysisContext method, string pass)
    {
        method.InstructionEvidence?.BeginStage(method.ControlFlowGraph!, "after:" + pass);
        method.InstructionEvidence?.EndStage();
        if (TraceMethod != 0 && TraceDir != null && method.UnderlyingPointer == TraceMethod && _traceIndex < TraceStageLimit)
        {
            System.IO.Directory.CreateDirectory(TraceDir);
            var lines = method.ControlFlowGraph!.Blocks.SelectMany(b => b.Instructions.Select(i => $"b{b.ID} {i}"));
            System.IO.File.WriteAllText(System.IO.Path.Combine(TraceDir, $"{_traceIndex++:D3}_{pass.Replace('.', '_')}.txt"), string.Join("\n", lines));
            if (pass == "ReferenceTypeConstraints")
            {
                var facts = method.Locals.Concat(method.ParameterLocals).Distinct()
                    .Where(l => l.ReferenceTypeResolution != null)
                    .SelectMany(l => new[] { $"{l}: candidate={l.ReferenceTypeResolution!.Type?.FullName} conflict={l.ReferenceTypeResolution.HasConflict} pending-source={l.ReferenceTypeResolution.PendingSource}" }
                        .Concat(l.ReferenceTypeResolution.Evidence.OrderByDescending(e => e.Priority)
                            .Select(e => $"  priority={e.Priority} rule={e.Rule} native=0x{e.Address:X} type={e.Type.FullName}")));
                System.IO.File.WriteAllText(System.IO.Path.Combine(TraceDir, $"{_traceIndex - 1:D3}_reference-evidence.txt"), string.Join("\n", facts));
            }
        }

        if (WatchedRegister == null)
            return;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            foreach (var operand in instruction.Operands)
                if (operand is LocalVariable { Type: { } type } local && local.Register.ToString() == WatchedRegister && WatchedSeen.Add(local))
                    Logging.Logger.VerboseNewline($"watch {local} typed {type.FullName}{(type is RuntimeMethodInfoAnalysisContext rmi ? " = methodof(" + rmi.RepresentedMethod.FullName + (rmi.RepresentedMethod is ConcreteGenericMethodAnalysisContext cg ? "<" + string.Join(",", cg.MethodGenericParameters.Select(g => g.FullName)) + ">" : "") + ")" : "")} after {pass} in {method.Name}", "Watch");
    }

    // A type-metadata global load (Move local, typeof(T)) puts the runtime class pointer for T into
    // the local - an Il2CppClass*, not an instance of T. That is known exactly from the instruction,
    // so it is seeded as ground truth (overriding any prior guess) before the inference fixpoint,
    // rather than letting a monotonic pass first mistype the local as T itself.
    private static void SeedRuntimeClassTypes(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is LocalVariable destination
                && destination.Type is not StaticFieldStorageTypeAnalysisContext
                && instruction.Operands[1] is TypeAnalysisContext type and not (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext))
                // RGCTX may already have rewritten this load to a runtime handle. Repeated preprocessing
                // must preserve the handle, not turn Il2CppClass<T> into Il2CppClass<Il2CppClass<T>>.
                destination.Type = IsMetadataHandle(type) ? type : new RuntimeClassTypeAnalysisContext(type, type.DeclaringAssembly);
        }
    }

    private static void SeedNewobjResults(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Newobj || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is LocalVariable destination && InstantiatedType(instruction.Operands[1]) is { } type)
                destination.Type = type;
        }
    }

    private static TypeAnalysisContext? InstantiatedType(IOperand classOperand) =>
        classOperand switch
        {
            LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var t } } => t,
            RuntimeClassTypeAnalysisContext { RepresentedType: var t } => t,
            TypeAnalysisContext type => type, //not sure this is actually valid but for completeness
            _ => null,
        };

    // A method/field-metadata global load (Move local, methodof(M) / fieldof(F)) puts a MethodInfo*
    // or FieldInfo* into the local. MetadataResolver already resolved the address to a context naming
    // the member; that same context is the local's type (a runtime handle, recoverable via its
    // RepresentedMethod/RepresentedField).
    private static void SeedMethodInfoTypes(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is LocalVariable destination
                && instruction.Operands[1] is RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext)
                destination.Type = (TypeAnalysisContext)instruction.Operands[1];
        }
    }

    // A comparison (CheckEqual, CheckLess, ...) writes a 0/1 result into its destination, so that local
    // is a System.Boolean regardless of what the compared operands are.
    private static void SeedComparisonResults(MethodAnalysisContext method)
    {
        var booleanType = method.AppContext.SystemTypes.SystemBooleanType;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode is < OpCode.CheckEqual or > OpCode.CheckLessOrEqual)
                continue;

            if (instruction.Destination is LocalVariable destination)
                destination.Type = booleanType;
        }
    }
    
    private static bool ShouldDeferSharedGenericTyping(Instruction instruction, MethodAnalysisContext calledMethod)
        => GenericTypePreservation.ShouldDeferSharedGenericTyping(instruction, calledMethod);

    internal static bool IsInjectedHelper(MethodAnalysisContext calledMethod)
        => calledMethod.DeclaringType?.FullName == "Cpp2ILInjected.Cpp2ILHelpers";

    //Handles typing of locals for ref/out params. Returns whether anything new was typed
    public static bool TypeAddressedLocals(MethodAnalysisContext method)
    {
        var changed = false;

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.HasSignatureArguments || instruction.Operands[0] is not MethodAnalysisContext calledMethod)
                continue;

            if (ShouldDeferSharedGenericTyping(instruction, calledMethod) || IsInjectedHelper(calledMethod))
                continue;

            var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;

            // the receiver of a value type's instance method is a pointer to the value
            if (!calledMethod.IsStatic && firstArg < instruction.Operands.Count
                && instruction.Operands[firstArg] is AddressOf { Target: LocalVariable receiver }
                && calledMethod.DeclaringType is { IsValueType: true } declaringType)
                changed |= SetTypeIfUnknown(receiver, declaringType);

            var paramOffset = firstArg + (calledMethod.IsStatic ? 0 : 1);

            for (var i = paramOffset; i < instruction.Operands.Count; i++)
            {
                var parameterIndex = i - paramOffset;
                if (parameterIndex > calledMethod.Parameters.Count - 1) // Probably MethodInfo*
                    continue;

                if (instruction.Operands[i] is AddressOf { Target: LocalVariable referenced }
                    && calledMethod.Parameters[parameterIndex].ParameterType is ByRefTypeAnalysisContext { ElementType: { } referencedType })
                    changed |= SetTypeIfUnknown(referenced, referencedType);
            }
        }

        return changed;
    }

    // Fills in a local's type only when it is currently unknown, keeping propagation monotonic (a
    // type, once set, is never changed) so the fixpoint terminates. Returns whether it set anything.
    // A local typed System.Object is an erased value: a shared generic body's T, or an untyped call's result. Where
    // it flows into something of a precise reference type, that type is what the source had. Value types are left
    // alone (the object would be a box, and the unbox must stay visible).
    // The generic arguments a receiver's static type supplies for a method of an open generic declaring type
    internal static IReadOnlyList<TypeAnalysisContext>? ReceiverInstantiation(MethodAnalysisContext calledMethod, IOperand receiver)
    {
        if (calledMethod is ConcreteGenericMethodAnalysisContext || calledMethod.DeclaringType is not { } declaring || declaring.GenericParameters.Count == 0)
            return null;

        var receiverType = receiver switch
        {
            LocalVariable local => local.Type,
            AddressOf { Target: LocalVariable addressed } => addressed.Type,
            FieldReference field => field.Field.FieldType,
            _ => null
        };

        if (receiverType is ByRefTypeAnalysisContext or PointerTypeAnalysisContext && receiverType is WrappedTypeAnalysisContext { ElementType: { } pointee })
            receiverType = pointee;

        if (receiverType is not GenericInstanceTypeAnalysisContext { GenericType: { } genericType, GenericArguments: { } arguments }
            || arguments.Count != declaring.GenericParameters.Count
            || !(ReferenceEquals(genericType, declaring) || genericType.Definition != null && genericType.Definition == declaring.Definition))
            return null;

        return arguments;
    }

    // A local typed as a base class by a call parameter is really the derived type its definition loads: the
    // definition is ground truth, the parameter only a bound
    private static bool Specialize(LocalVariable local, TypeAnalysisContext? type)
    {
        if (!Inference.ReferenceTypeConstraints.Allows(local, type)) return false;
        if (type == null || local.Type is not { } current || ReferenceEquals(current, type) || current.FullName == type.FullName)
            return false;

        if (type.IsValueType || current.IsValueType || type is GenericParameterTypeAnalysisContext
            || type is RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            || current is RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext)
            return false;

        for (var ancestor = type.BaseType; ancestor != null; ancestor = ancestor.BaseType)
        {
            if (ancestor.FullName == current.FullName)
            {
                local.Type = type;
                return true;
            }
        }

        return false;
    }

    // An element loaded from a typed array is that element type; a class the local was typed as earlier that is
    // neither an ancestor nor a descendant of it came from weaker evidence (a dead-argument call) and gives way
    private static bool OverrideUnrelated(LocalVariable local, TypeAnalysisContext type)
    {
        if (!Inference.ReferenceTypeConstraints.Allows(local, type)) return false;
        if (local.Type is not { IsValueType: false, IsInterface: false } current || type.IsValueType || type.IsInterface
            || IsMetadataHandle(current) || IsMetadataHandle(type) || current is GenericParameterTypeAnalysisContext || type is GenericParameterTypeAnalysisContext
            || current.FullName == type.FullName || current.FullName == "System.Object")
            return false;

        for (var ancestor = type.BaseType; ancestor != null; ancestor = ancestor.BaseType)
            if (ancestor.FullName == current.FullName)
                return false; // related: Specialize's business
        for (var ancestor = current.BaseType; ancestor != null; ancestor = ancestor.BaseType)
            if (ancestor.FullName == type.FullName)
                return false;

        local.Type = type;
        return true;
    }

    /// <summary>
    /// An <c>object</c>-typed local passed where a value type is expected holds that value, provided nothing in the
    /// method treats it as a reference: an object local that is dereferenced, addressed, boxed or compared with a
    /// reference may really be a boxed value, and retyping it would drop the unbox.
    /// </summary>
    internal static bool RefineErasedValue(LocalVariable local, TypeAnalysisContext? type, HashSet<LocalVariable> refinable)
    {
        if (!Inference.ReferenceTypeConstraints.Allows(local, type)) return false;
        if (type is not { IsValueType: true } || local.Type?.FullName != "System.Object" || !refinable.Contains(local))
            return false;

        if (type is GenericParameterTypeAnalysisContext or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
            or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
            return false;

        local.Type = type;
        return true;
    }

    internal static bool RefineErased(LocalVariable local, TypeAnalysisContext? type)
    {
        if (!Inference.ReferenceTypeConstraints.Allows(local, type)) return false;
        if (type == null || local.Type is not { } current)
            return false;

        // a local typed as an interface by the parameter it was passed to (IEnumerable<T>) but copied from a class-typed
        // source (a List<T> field): the copy holds exactly that class, whose fields the code then reads directly
        if (current.IsInterface && type is { IsInterface: false, IsValueType: false } && type.FullName != "System.Object"
            && type is not (GenericParameterTypeAnalysisContext or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext))
        {
            local.Type = type;
            return true;
        }

        if (current.FullName != "System.Object")
            return false;

        if (type.IsValueType || type.FullName == "System.Object" || type is GenericParameterTypeAnalysisContext
            || type is RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
            return false;

        local.Type = type;
        return true;
    }

    // the nearest class both derive from (a's chain searched for each of b's ancestors); null when unrelated or unknown
    private static TypeAnalysisContext? CommonBase(TypeAnalysisContext a, TypeAnalysisContext b)
    {
        if (a is not TypeAnalysisContext || a.IsInterface || b.IsInterface || a is GenericParameterTypeAnalysisContext || b is GenericParameterTypeAnalysisContext
            || a is ByRefTypeAnalysisContext or PointerTypeAnalysisContext || b is ByRefTypeAnalysisContext or PointerTypeAnalysisContext)
            return null;

        var ancestors = new List<TypeAnalysisContext>();
        for (var t = a; t != null && ancestors.Count < 32; t = t.BaseType)
            ancestors.Add(t);

        for (var t = b; t != null; t = t.BaseType)
        {
            var match = ancestors.FirstOrDefault(x => x.FullName == t.FullName);
            if (match != null)
                return match.FullName == "System.Object" ? null : match;
        }

        return null;
    }

    internal static bool IsMetadataHandle(TypeAnalysisContext type) =>
        type is RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext
            or RgctxTableTypeAnalysisContext or MethodRgctxTableTypeAnalysisContext;

    private static bool SameHandle(TypeAnalysisContext a, TypeAnalysisContext b) =>
        (a, b) switch
        {
            (RuntimeMethodInfoAnalysisContext ma, RuntimeMethodInfoAnalysisContext mb) => ma.RequiresVirtualDispatch == mb.RequiresVirtualDispatch
                && (!ma.RequiresVirtualDispatch || ReferenceEquals(ma.VirtualDispatchReceiver, mb.VirtualDispatchReceiver))
                && MethodIdentity.Same(ma.RepresentedMethod, mb.RepresentedMethod),
            (RuntimeClassTypeAnalysisContext ca, RuntimeClassTypeAnalysisContext cb) => ca.RepresentedType.FullName == cb.RepresentedType.FullName,
            (StaticFieldStorageTypeAnalysisContext sa, StaticFieldStorageTypeAnalysisContext sb) => sa.GetType() == sb.GetType() && sa.OwnerType.FullName == sb.OwnerType.FullName,
            (RuntimeFieldInfoAnalysisContext fa, RuntimeFieldInfoAnalysisContext fb) => ReferenceEquals(fa, fb),
            (RgctxTableTypeAnalysisContext ra, RgctxTableTypeAnalysisContext rb) => Inference.ReferenceTypeConstraints.Same(ra.OwnerType, rb.OwnerType),
            (MethodRgctxTableTypeAnalysisContext ra, MethodRgctxTableTypeAnalysisContext rb) => ReferenceEquals(ra.OwnerMethod, rb.OwnerMethod),
            _ => false
        };

    // a struct element is only the element when the access starts on an element boundary and is not scaled past
    // it: [points + 0x24] is points[0].y, a float, not a Vector2
    private static bool WholeElement(MemoryOperand access, TypeAnalysisContext elementType, int pointerSize)
    {
        if (!elementType.IsValueType)
            return true;
        var size = ArrayRecovery.ElementSize(elementType, pointerSize);
        if (size <= 0)
            size = ArrayRecovery.MetadataElementSize(elementType, pointerSize);
        if (size <= 0)
            return true;
        var offset = access.Addend - 4L * pointerSize;
        return offset >= 0 && offset % size == 0 && (access.Index == null || access.Scale == 0 || access.Scale == size);
    }

    internal static bool SetTypeIfUnknown(LocalVariable local, TypeAnalysisContext? type)
    {
        if (!Inference.ReferenceTypeConstraints.Allows(local, type)) return false;
        if (type == null || local.Type != null)
            return false;

        if (WatchedRegister != null && local.Register.ToString() == WatchedRegister)
            Logging.Logger.VerboseNewline($"watch {local} := {type.FullName} by {new System.Diagnostics.StackTrace(1, false).GetFrame(0)?.GetMethod()?.Name} <- {new System.Diagnostics.StackTrace(2, false).GetFrame(0)?.GetMethod()?.Name}", "Watch");

        local.Type = type;
        return true;
    }

    private static bool PropagateStaticFieldStorage(MethodAnalysisContext method)
    {
        var staticFieldsOffset = RuntimeLayoutContract.Offset(method.AppContext, "Il2CppClass.static_fields", method.AppContext.Binary.is32Bit ? StaticFieldsOffset32 : StaticFieldsOffset64);
        var changed = false;
        var catalog = Utils.Arm64RuntimeHelperCatalog.GetOrCreate(method.AppContext);

        var fieldIndex = MetadataQueryIndex.GetOrCreate(method.AppContext);
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            // A value-type receiver is an address, just like an explicit ref parameter.
            // The first static field starts at the storage base; do not pass the
            // native Il2CppStaticFields pointer as a managed value or copy the field.
            if (instruction.IsCall
                && instruction.Operands.Any(o => o is LocalVariable { Type: StaticFieldStorageTypeAnalysisContext })
                && Inference.CallSiteSignature.Read(instruction) is { } signature)
            {
                var firstArgument = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
                for (var i = firstArgument; i < instruction.Operands.Count; i++)
                {
                    if (instruction.Operands[i] is not LocalVariable
                        { Type: StaticFieldStorageTypeAnalysisContext callStorage } storageLocal) continue;
                    var ordinal = i - firstArgument;
                    TypeAnalysisContext? expected = !signature.Method.IsStatic && ordinal == 0
                        ? signature.ReceiverType is { IsValueType: true } receiver ? receiver : null
                        : ordinal - (signature.Method.IsStatic ? 0 : 1) is var parameter && parameter >= 0
                            && parameter < signature.Method.Parameters.Count
                            && signature.ParameterType(parameter) is ByRefTypeAnalysisContext byref ? byref.ElementType : null;
                    if (expected == null) continue;
                    var firstField = callStorage is ThreadStaticFieldStorageTypeAnalysisContext threadCallStorage
                        ? threadCallStorage.FindField(0) : fieldIndex.FindFieldAtOffset(callStorage.OwnerType, 0, true);
                    if (firstField == null || !Inference.ReferenceTypeConstraints.Same(firstField.FieldType, expected)) continue;
                    instruction.SetOperand(i, new AddressOf(new FieldReference(firstField, storageLocal, 0)));
                    changed = true;
                }
            }
            // A storage base can itself be the address of its first field. Only project
            // at a typed managed-reference use: other consumers still need the storage
            // layout for nonzero field offsets. This also covers incoming phi edges.
            if (instruction.OpCode is OpCode.Move or OpCode.Phi
                && instruction.Destination is LocalVariable { Type: ByRefTypeAnalysisContext expectedReference })
            {
                for (var i = 1; i < instruction.Operands.Count; i++)
                    if (instruction.Operands[i] is LocalVariable { Type: StaticFieldStorageTypeAnalysisContext projectedStorage } storageBase
                        && (projectedStorage is ThreadStaticFieldStorageTypeAnalysisContext projectedThreadStorage
                            ? projectedThreadStorage.FindField(0) : fieldIndex.FindFieldAtOffset(projectedStorage.OwnerType, 0, true)) is { } first
                        && Inference.ReferenceTypeConstraints.Same(first.FieldType, expectedReference.ElementType))
                    {
                        instruction.SetOperand(i, new AddressOf(new FieldReference(first, storageBase, 0)));
                        changed = true;
                    }
            }

            // &staticField: the static storage pointer plus the field's offset (an Interlocked operand, a ref argument)
            if (instruction is { OpCode: OpCode.Add, Operands: [LocalVariable address, MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var staticOwner } } } storageLoad, Immediate fieldOffset] }
                && storageLoad.Addend == staticFieldsOffset)
            {
                if (fieldIndex.FindFieldAtOffset(staticOwner, fieldOffset.Value, true) is not { } staticField)
                {
                    Logging.Logger.VerboseNewline($"static address in {method.Name}: no static field of {staticOwner.FullName} at {fieldOffset.Value:X}; statics: [{string.Join(", ", staticOwner.Fields.Where(f => f.IsStatic).Select(f => $"{f.Name}@{f.BackingData?.FieldOffset:X}"))}]", "Static");
                    continue;
                }
                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(address, new AddressOf(new FieldReference(staticField, address, (int)fieldOffset.Value)));
                address.Type ??= new ByRefTypeAnalysisContext(staticField.FieldType);
                changed = true;
                continue;
            }

            // the storage pointer itself handed to a call (ref staticFieldAtOffsetZero) or copied for that purpose
            if (instruction.IsCall && instruction.Operands[0] is MethodAnalysisContext)
            {
                for (var i = 1; i < instruction.Operands.Count; i++)
                {
                    if (instruction.Operands[i] is MemoryOperand { Index: null, Scale: 0, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var argumentOwner } } } argumentLoad
                        && argumentLoad.Addend == staticFieldsOffset
                        && fieldIndex.FindFieldAtOffset(argumentOwner, 0, true) is { } firstStatic)
                    {
                        var holder = new LocalVariable("staticRef", new Register(null, "SREF")) { Type = new ByRefTypeAnalysisContext(firstStatic.FieldType) };
                        instruction.SetOperand(i, new AddressOf(new FieldReference(firstStatic, holder, 0)));
                        changed = true;
                    }
                }
            }

            // the same through the storage local the load already defined: p = storage + k
            if (instruction is { OpCode: OpCode.Add, Operands: [LocalVariable storageAddress, LocalVariable { Type: StaticFieldStorageTypeAnalysisContext storageType }, Immediate storageFieldOffset] }
                && (storageType is ThreadStaticFieldStorageTypeAnalysisContext threadStorage
                    ? threadStorage.FindField(storageFieldOffset.Value)
                    : fieldIndex.FindFieldAtOffset(storageType.OwnerType, storageFieldOffset.Value, true)) is { } addressedStatic)
            {
                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(storageAddress, new AddressOf(new FieldReference(addressedStatic, storageAddress, (int)storageFieldOffset.Value)));
                storageAddress.Type ??= new ByRefTypeAnalysisContext(addressedStatic.FieldType);
                changed = true;
                continue;
            }

            // il2cpp_codegen_get_thread_static_data(klass): the thread-static storage of that class, addressed by
            // the fields' offsets like the ordinary static storage is
            if (instruction is { OpCode: OpCode.Call, Operands: [Immediate helper, LocalVariable storage, LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var threadOwner } } klassArgument, ..] }
                && storage.Type is not StaticFieldStorageTypeAnalysisContext
                && catalog.TryGetName(helper.UnsignedValue) == "il2cpp_codegen_get_thread_static_data")
            {
                storage.Type = new ThreadStaticFieldStorageTypeAnalysisContext(threadOwner);
                instruction.OpCode = OpCode.Move;
                instruction.SetOperands(storage, klassArgument);
                changed = true;
                continue;
            }

            if (instruction.OpCode != OpCode.Move || instruction.Operands.Count < 2)
                continue;

            if (instruction.Operands[0] is not LocalVariable destination || destination.Type is StaticFieldStorageTypeAnalysisContext)
                continue;

            if (instruction.Operands[1] is not MemoryOperand { Index: null, Scale: 0 } memory || memory.Addend != staticFieldsOffset)
                continue;

            if (memory.Base is not LocalVariable { Type: RuntimeClassTypeAnalysisContext { RepresentedType: var owner } })
                continue;

            destination.Type = new StaticFieldStorageTypeAnalysisContext(owner, owner.DeclaringAssembly);
            changed = true;
        }

        return changed;
    }

    // A single propagation sweep over every move and phi. Returns whether it filled in any type.
    /// <summary>Copies/phis/arithmetic only, to a fixpoint: for after the late passes that type slots and temporaries.</summary>
    public static bool PropagateTypes(MethodAnalysisContext method) => Inference.TypeInference.Run(method);

    private static bool PropagateTypesOnce(MethodAnalysisContext method) => Inference.TypeInference.RunOnce(method);

    // A local assigned a float/double literal (a lifted rodata constant load) is that float type
    private static void SeedFloatLiterals(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode != OpCode.Move || instruction.Operands[0] is not LocalVariable destination)
                continue;

            destination.Type = instruction.Operands[1] switch
            {
                FloatLiteral => method.AppContext.SystemTypes.SystemSingleType,
                DoubleLiteral => method.AppContext.SystemTypes.SystemDoubleType,
                // a string literal names its own type; without this the local falls back to object and every use
                // of it reads as a cast ((string)obj + path)
                StringLiteral when destination.Type == null => method.AppContext.SystemTypes.SystemStringType,
                _ => destination.Type,
            };
        }
    }

    // Arithmetic on a float operand is float arithmetic, so the result is that float type.
    internal static bool PropagateArithmetic(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands is not [LocalVariable { Type: null } destination, var left, var right])
            return false;

        if ((FloatOperandType(left, method) ?? FloatOperandType(right, method)) is not { } floatType)
            return false;

        return SetTypeIfUnknown(destination, floatType);
    }

    // Logic on booleans (and 0/1 constants) is boolean: !flag, a & b, a | b
    internal static bool PropagateBooleanResult(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands[0] is not LocalVariable { Type: null } destination)
            return false;

        var booleanType = method.AppContext.SystemTypes.SystemBooleanType;
        var sawBoolean = false;
        for (var i = 1; i < instruction.Operands.Count; i++)
        {
            switch (instruction.Operands[i])
            {
                case LocalVariable { Type: { } t } when t == booleanType:
                    sawBoolean = true;
                    continue;
                case Immediate { Value: 0 or 1 }:
                    continue;
                default:
                    return false;
            }
        }

        return sawBoolean && SetTypeIfUnknown(destination, booleanType);
    }

    // Flag logic is inferred first; other operations on booleans use their I4 register representation.
    /// <summary>
    /// <c>a + k</c>, <c>a - k</c>, <c>a * k</c> on integers is an integer. Add and subtract also build array bases and
    /// field addresses, so this only applies when the result is never used as an address and every operand is known
    /// to be an integer already: an operand of unknown type could itself be a pointer.
    /// </summary>
    internal static bool PropagateIntegerArithmetic(Instruction instruction, MethodAnalysisContext method, HashSet<LocalVariable> addressing)
    {
        if (instruction.Operands[0] is not LocalVariable { Type: null } destination || addressing.Contains(destination))
            return false;

        TypeAnalysisContext? result = null;
        for (var i = 1; i < instruction.Operands.Count; i++)
        {
            if (instruction.Operands[i] is Immediate or ArrayLength)
                continue;

            if (IntegerResultType(instruction.Operands[i], method) is not { } operandType)
                return false;

            result = result?.FullName == "System.Int64" ? result : operandType;
        }

        return result != null && SetTypeIfUnknown(destination, instruction.IntegerArithmeticWidth switch
        {
            32 => method.AppContext.SystemTypes.SystemInt32Type,
            64 => method.AppContext.SystemTypes.SystemInt64Type,
            _ => result,
        });
    }

    internal static bool PropagateIntegerResult(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.Operands[0] is not LocalVariable { Type: null } destination)
            return false;

        for (var i = 1; i < instruction.Operands.Count; i++)
            if (IntegerResultType(instruction.Operands[i], method) is { } integerType)
                return SetTypeIfUnknown(destination, (instruction.IntegerShiftWidth != 0 ? instruction.IntegerShiftWidth : instruction.IntegerArithmeticWidth) switch
                {
                    32 => method.AppContext.SystemTypes.SystemInt32Type,
                    64 => method.AppContext.SystemTypes.SystemInt64Type,
                    _ => integerType,
                });

        return false;
    }

    private static TypeAnalysisContext? IntegerResultType(IOperand operand, MethodAnalysisContext method)
    {
        var type = operand switch
        {
            LocalVariable { Type: { } localType } => localType,
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext arrayType } => arrayType.ElementType,
            ArrayLength => method.AppContext.SystemTypes.SystemInt32Type,
            _ => null,
        };

        // an enum operand is its underlying integer ((int)Status - 1 is int arithmetic)
        if (type is { IsEnumType: true })
            type = type.EnumUnderlyingType ?? method.AppContext.SystemTypes.SystemInt32Type;

        return type?.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Char" => method.AppContext.SystemTypes.SystemInt32Type,
            "System.Int64" or "System.UInt64" => method.AppContext.SystemTypes.SystemInt64Type,
            _ => null,
        };
    }

    private static TypeAnalysisContext? FloatOperandType(IOperand operand, MethodAnalysisContext method) =>
        operand switch
        {
            FloatLiteral => method.AppContext.SystemTypes.SystemSingleType,
            DoubleLiteral => method.AppContext.SystemTypes.SystemDoubleType,
            LocalVariable { Type: { FullName: "System.Single" } single } => single,
            LocalVariable { Type: { FullName: "System.Double" } @double } => @double,
            _ => null,
        };

    internal static bool PropagateMove(Instruction move, int pointerSize, HashSet<LocalVariable>? dereferenced = null)
    {
        var destination = move.Operands[0];
        var source = move.Operands[1];

        // Move local, local: copy a known type in whichever direction is missing it; an erased object on one side
        // takes the precise type of the other. A pointer (a local something dereferences) never takes a value type
        // from a copy: out of SSA that copy is a phi input from a path that merged an unrelated struct into the register
        if (destination is LocalVariable sized && source is RuntimeTypeSize sizeOf)
            return SetTypeIfUnknown(sized, sizeOf.Type.AppContext.SystemTypes.SystemUInt32Type);

        if (destination is LocalVariable destLocal && source is LocalVariable sourceLocal)
        {
            // MOV/CSEL Wd, Wn copies only the low word of an integral aggregate
            // carried in an X register. It is not a managed whole-value copy.
            // Establish that width before either branch can seed a whole-struct phi.
            if (move is { IntegerMoveWidth: 32, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    NativeMemoryLane: null, FloatingMoveWidth: 0, IntegerToFloatBitMoveWidth: 0 }
                && sourceLocal.Type is { IsValueType: true } packedSource
                && !ReferenceEquals(destLocal, sourceLocal) && FrameSlots.OffsetOf(destLocal) == null
                && (dereferenced == null || !dereferenced.Contains(destLocal))
                && TypeSizes.UnboxedSize(packedSource, pointerSize) > 4
                && PackedStructValueEmission.Layout(packedSource, packedSource.AppContext.SystemTypes.SystemUInt64Type, false) is { Count: > 0 })
            {
                if (destLocal.Type == null || Inference.ReferenceTypeConstraints.Same(destLocal.Type, packedSource))
                {
                    destLocal.Type = packedSource.AppContext.SystemTypes.SystemUInt32Type;
                    return true;
                }
                return false;
            }
            if (dereferenced != null && destLocal.Type == null && sourceLocal.Type is { IsValueType: true } valueSource && !IsMetadataHandle(valueSource) && dereferenced.Contains(destLocal))
                return false;
            if (dereferenced != null && sourceLocal.Type == null && destLocal.Type is { IsValueType: true } valueDest && !IsMetadataHandle(valueDest) && dereferenced.Contains(sourceLocal))
                return false; // nor backwards: the copy's destination is the garbage-merged register
            if (WatchedRegister != null && (destLocal.Register.ToString() == WatchedRegister || sourceLocal.Register.ToString() == WatchedRegister) && (destLocal.Type == null) != (sourceLocal.Type == null))
                Logging.Logger.VerboseNewline($"watch move {move}", "Watch");
            return SetTypeIfUnknown(destLocal, sourceLocal.Type) || SetTypeIfUnknown(sourceLocal, destLocal.Type)
                || RefineErased(destLocal, sourceLocal.Type) || RefineErased(sourceLocal, destLocal.Type);
        }

        // Move local, field: a field load types its result with the field's type. This is the edge
        // that lets the loaded value go on to be the base of a further field access.
        if (destination is LocalVariable loadDest && source is FieldReference loadField)
            return SetTypeIfUnknown(loadDest, loadField.Field.FieldType) || RefineErased(loadDest, loadField.Field.FieldType) || Specialize(loadDest, loadField.Field.FieldType);

        // Move field, local: a field store types the stored value with the field's type - backwards, and also when
        // the value only carries the erased object type a shared generic body or an untyped call left on it
        if (destination is FieldReference storeField && source is LocalVariable storeSource)
            return SetTypeIfUnknown(storeSource, storeField.Field.FieldType) || RefineErased(storeSource, storeField.Field.FieldType);

        // Move local, [klassAddress]: the usage resolution names the local holding a class usage's address after the
        // class itself; the load through it is that class pointer
        if (destination is LocalVariable { Type: null } klassDerefDest
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: RuntimeClassTypeAnalysisContext klassThroughAddress } })
            return SetTypeIfUnknown(klassDerefDest, klassThroughAddress);

        // Address values keep their pointee type even when the expression cannot be inlined through a
        // spill/copy. Conversely, a known ref/out prototype types an otherwise untyped addressed local.
        if (destination is LocalVariable pointerDest && source is AddressOf address)
        {
            var addressedType = address.Target switch
            {
                LocalVariable addressed => addressed.Type,
                FieldReference field => field.Field.FieldType,
                ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
                _ => null,
            };
            if (addressedType == null && address.Target is LocalVariable addressedLocal
                && pointerDest.Type is ByRefTypeAnalysisContext inferred && !IsMetadataHandle(inferred.ElementType))
                return SetTypeIfUnknown(addressedLocal, inferred.ElementType);
            if (addressedType != null && !IsMetadataHandle(addressedType) && addressedType is not (ByRefTypeAnalysisContext or PointerTypeAnalysisContext))
            {
                // A value-type receiver prototype may have supplied the pointee
                // before its native address expression was resolved. The explicit
                // address proves a ref T, not a T value; never unbox that address.
                if (!pointerDest.IsThis && pointerDest.ParameterIndex < 0
                    && Inference.ReferenceTypeConstraints.Same(pointerDest.Type, addressedType))
                {
                    pointerDest.Type = new ByRefTypeAnalysisContext(addressedType);
                    return true;
                }
                return SetTypeIfUnknown(pointerDest, new ByRefTypeAnalysisContext(addressedType));
            }
        }

        // An element of T[] is a T, whether we loaded it (reference arrays) or only computed its address
        if (destination is LocalVariable elementDest
            && source is MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext { ElementType: { } elementType } } } elementAccess
            && (elementAccess.Index != null || elementAccess.Addend >= 4L * pointerSize)
            && WholeElement(elementAccess, elementType, pointerSize))
            return SetTypeIfUnknown(elementDest, elementType) || Specialize(elementDest, elementType);

        // an element read through the recovered array access: the element type, or a more specific one than a
        // call parameter typed the local as (Button[] elements passed to a Component parameter)
        if (destination is LocalVariable accessDest && source is ArrayAccess { Array.Type: SzArrayTypeAnalysisContext { ElementType: { } accessedType } })
            return SetTypeIfUnknown(accessDest, accessedType) || Specialize(accessDest, accessedType) || OverrideUnrelated(accessDest, accessedType);

        // Move local, [byref]: dereferencing a managed pointer to a reference type yields that referent
        // (a struct byref accesses fields directly with no deref, so this only fires for class referents).
        if (destination is LocalVariable { Type: null } derefDest
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { IsValueType: false } referent } } })
            return SetTypeIfUnknown(derefDest, referent);

        // Move local, [methodInfo + ownerOffset]: the (instantiated) class the method belongs to - the
        // start of every rgctx chain in a shared generic body
        if (destination is LocalVariable { Type: null } klassOfMethod
            && source is MemoryOperand { Index: null, Scale: 0, Addend: var ownerOffset, Base: LocalVariable { Type: RuntimeMethodInfoAnalysisContext { RepresentedMethod.DeclaringType: { } methodOwner } } }
            && ownerOffset == RuntimeLayoutContract.Offset(methodOwner.AppContext, "MethodInfo.klass", pointerSize == 8 ? 0x20 : 0x10))
        {
            // a generic owner is its own open instantiation here, so the rgctx entries inflate with T in place
            var klassType = methodOwner is { GenericParameters.Count: > 0 } && methodOwner is not GenericInstanceTypeAnalysisContext
                ? new GenericInstanceTypeAnalysisContext(methodOwner, methodOwner.GenericParameters)
                : methodOwner;
            return SetTypeIfUnknown(klassOfMethod, new RuntimeClassTypeAnalysisContext(klassType, methodOwner.DeclaringAssembly));
        }

        // Move local, [obj]: offset 0 of a reference-typed value is its klass pointer.
        if (destination is LocalVariable klassDest
            && (klassDest.Type == null || klassDest.Type is RuntimeClassTypeAnalysisContext)
            && source is MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable { Type: { } baseType } }
            && HasReferenceObjectHeader(baseType))
        {
            if (klassDest.Type is RuntimeClassTypeAnalysisContext existing)
            {
                if (baseType.FullName == existing.RepresentedType.FullName) return false;
                // This load is derived from its source, not independent type evidence. A stronger producer
                // may replace an earlier interface/base guess; virtual dispatch must see the updated owner.
                klassDest.Type = new RuntimeClassTypeAnalysisContext(baseType, baseType.DeclaringAssembly);
                return true;
            }
            return SetTypeIfUnknown(klassDest, new RuntimeClassTypeAnalysisContext(baseType, baseType.DeclaringAssembly));
        }

        return false;
    }

    // A phi is a copy from each predecessor's value, so types flow both ways across it - mirroring
    // the bidirectional Move copies it decays into once SSA is destroyed.
    [System.ThreadStatic] internal static HashSet<LocalVariable>? DereferencedLocals;

    internal static bool PropagatePhi(Instruction phi, bool backward = true, bool dereferenced = false)
    {
        if (phi.Operands[0] is not LocalVariable destination)
            return false;

        if (destination.ReferenceTypeResolution != null)
            return false; // The reference solver joins incoming facts without narrowing predecessor paths.

        var changed = false;

        // A late producer can invalidate a MethodInfo selected on an earlier propagation pass.
        if (destination.Type is RuntimeMethodInfoAnalysisContext existingMethodInfo
            && !MethodInfoPhiAgrees(phi, destination, existingMethodInfo))
        {
            destination.Type = null;
            changed = true;
        }

        // Forward: an untyped phi result takes the type of any typed input. A metadata handle (this method's
        // MethodInfo, a klass) names one value, so it only passes when every typed input is that same handle.
        if (destination.Type == null)
        {
            TypeAnalysisContext? chosen = null;
            var agree = true;
            for (var i = 1; i < phi.Operands.Count; i++)
            {
                if (phi.Operands[i] is not LocalVariable { Type: { } inputType })
                    continue;
                if (chosen == null)
                    chosen = inputType;
                else if (IsMetadataHandle(chosen) || IsMetadataHandle(inputType))
                {
                    // an object on one path, a handle on another: the object typing describes the value that is used.
                    // A value type (a bool, an int) on the other path cannot be what a class pointer's readers use:
                    // that path is a garbage merge of the register, and the handle stands
                    if (IsMetadataHandle(chosen) && !IsMetadataHandle(inputType))
                    {
                        if (!inputType.IsValueType)
                            chosen = inputType;
                    }
                    else if (!IsMetadataHandle(chosen) && chosen.IsValueType)
                        chosen = inputType;
                    else
                        agree &= SameHandle(chosen, inputType);
                }
                else if (!chosen.IsValueType && !inputType.IsValueType && chosen.FullName != inputType.FullName)
                    chosen = CommonBase(chosen, inputType) ?? chosen; // two classes merging: what they share
            }
            if (WatchedRegister != null && destination.Register.ToString() == WatchedRegister && chosen != null)
                Logging.Logger.VerboseNewline($"watch phi {destination}: chosen {chosen.FullName} valueType={chosen.IsValueType} dereferenced={dereferenced} agree={agree}", "Watch");
            if (chosen != null && (agree || !IsMetadataHandle(chosen)) && !(dereferenced && chosen.IsValueType && !IsMetadataHandle(chosen))
                && (chosen is not RuntimeMethodInfoAnalysisContext methodInfo || MethodInfoPhiAgrees(phi, destination, methodInfo)))
                changed = SetTypeIfUnknown(destination, chosen);
        }
        // A klass value wins over an object typing: a register that turns out to carry a class pointer on some
        // path (an rgctx entry resolved late) was never the receiver it was typed as through a dead-argument call.
        else if (destination.Type is not (RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext)
            && !destination.Type.IsValueType)
        {
            // ... but only when every typed input is that class pointer: a register that holds an object on one path
            // and an exception's klass on another (a landing pad merging into the exit) keeps the object typing
            RuntimeClassTypeAnalysisContext? klassInput = null;
            var allKlass = true;
            for (var i = 1; i < phi.Operands.Count; i++)
            {
                if (phi.Operands[i] is not LocalVariable { Type: { } inputType })
                    continue;
                if (inputType is RuntimeClassTypeAnalysisContext klass && (klassInput == null || SameHandle(klassInput, klass)))
                    klassInput ??= klass;
                else
                    allKlass = false;
            }
            if (klassInput != null && allKlass)
            {
                destination.Type = klassInput;
                changed = true;
            }
        }

        // A phi typed early as a base class whose inputs all turned out to be one derived class (a cast result
        // merging with null): the derived class is the truth
        if (destination.Type is { IsValueType: false } currentType && !IsMetadataHandle(currentType))
        {
            TypeAnalysisContext? common = null;
            var onlyNullOrTyped = true;
            for (var i = 1; i < phi.Operands.Count; i++)
            {
                switch (phi.Operands[i])
                {
                    case Immediate { Value: 0 }:
                        continue;
                    case LocalVariable { Type: { IsValueType: false } inputType } when !IsMetadataHandle(inputType):
                        common = common == null ? inputType : common.FullName == inputType.FullName ? common : CommonBase(common, inputType);
                        if (common == null)
                            onlyNullOrTyped = false;
                        break;
                    default:
                        onlyNullOrTyped = false;
                        break;
                }
                if (!onlyNullOrTyped)
                    break;
            }
            if (onlyNullOrTyped && common != null && common.FullName != currentType.FullName && Specialize(destination, common))
                changed = true;
        }

        // Backward: a typed phi result types each of its still-untyped inputs (only when the result is live, and
        // never with a metadata handle: the inputs are different handles merging in one register).
        // (a struct-typed phi never types an input something dereferences: that input is a pointer merged in by garbage)
        if (destination.Type != null && backward && !IsMetadataHandle(destination.Type))
        {
            for (var i = 1; i < phi.Operands.Count; i++)
            {
                if (phi.Operands[i] is LocalVariable input && !(destination.Type.IsValueType && DereferencedLocals != null && DereferencedLocals.Contains(input)))
                    changed |= SetTypeIfUnknown(input, destination.Type);
            }
        }

        return changed;
    }

    private static bool MethodInfoPhiAgrees(Instruction phi, LocalVariable destination, RuntimeMethodInfoAnalysisContext candidate)
    {
        var hasSource = false;
        for (var i = 1; i < phi.Operands.Count; i++)
        {
            // A loop can carry the same value back, but it still needs a grounded incoming handle.
            if (ReferenceEquals(phi.Operands[i], destination))
                continue;
            if (phi.Operands[i] is not LocalVariable { Type: RuntimeMethodInfoAnalysisContext input }
                || !SameHandle(candidate, input))
                return false;
            hasSource = true;
        }
        return hasSource;
    }

    private static bool PropagateFromCallParameters(MethodAnalysisContext method) => Inference.CallPrototypeInferrer.Run(method);

    private static void PropagateFromParameters(MethodAnalysisContext method)
    {
        // 'this'
        if (!method.IsStatic)
        {
            var thisLocal = method.ParameterLocals.FirstOrDefault(p => p.IsThis);
            if (thisLocal != null)
                thisLocal.Type = method.DeclaringType is { GenericParameters.Count: > 0 } generic
                    ? new GenericInstanceTypeAnalysisContext(generic, generic.GenericParameters)
                    : method.DeclaringType;
        }

        if (method.ParameterLocals.FirstOrDefault(p => p.IsMethodInfo) is { } methodInfoLocal && method.DeclaringType is { } owner)
            methodInfoLocal.Type = new RuntimeMethodInfoAnalysisContext(method, owner.DeclaringAssembly);

        if (method.Parameters.Count == 0)
            return;

        // Normal params
        var paramIndex = 0;
        foreach (var local in method.ParameterLocals)
        {
            if (local.IsThis || local.IsMethodInfo)
                continue;

            var signatureIndex = local.ParameterIndex >= 0 ? local.ParameterIndex : paramIndex;
            if (signatureIndex >= method.Parameters.Count)
                break;

            local.Type = method.Parameters[signatureIndex].ParameterType;
            paramIndex++;
        }
    }

    // the metadata-init helpers, by name once resolved or by address before that (including their thunks)
    // the metadata-init helpers and the class initializer (Class::Init hands its klass back), by name once resolved
    // or by address before that (including their thunks)
    internal static bool IsMetadataInit(IOperand callee, Il2CppApiFunctions.BaseKeyFunctionAddresses keyFunctions) =>
        callee switch
        {
            StringLiteral { Value: "il2cpp_codegen_initialize_runtime_metadata" or "il2cpp_codegen_initialize_method" or "il2cpp_codegen_initialize_runtime_metadata_inline"
                or "il2cpp_runtime_class_init_export" or "il2cpp_runtime_class_init_actual" or "il2cpp_codegen_runtime_class_init" } => true,
            Immediate immediate => keyFunctions.CanonicalAddress(immediate.UnsignedValue) is var canonical && canonical != 0
                && (canonical == keyFunctions.il2cpp_codegen_initialize_runtime_metadata || canonical == keyFunctions.il2cpp_codegen_initialize_method || canonical == keyFunctions.il2cpp_codegen_initialize_runtime_metadata_inline
                    || canonical == keyFunctions.il2cpp_codegen_runtime_class_init || canonical == keyFunctions.il2cpp_runtime_class_init_actual || canonical == keyFunctions.il2cpp_runtime_class_init_export),
            _ => false
        };

    private static bool PropagateFromReturn(MethodAnalysisContext method)
    {
        // For an indirect ABI return the emitter reads the hidden storage. The native
        // result register may hold its address or unrelated scratch data, not the struct.
        if (method.AppContext.InstructionSet.CallingConventionResolver?.NativeBodyReturnBuffer(method) != null
            && method.Locals.Any(l => l.Name == "returnBuffer"))
            return false;

        var returns = method.ControlFlowGraph!.Instructions.Where(i => i.OpCode == OpCode.Return);
        var changed = false;

        foreach (var instruction in returns)
        {
            if (instruction.Operands.Count == 1 && instruction.Operands[0] is LocalVariable local
                && Inference.ReferenceTypeConstraints.Allows(local, method.ReturnType)
                && (local.Type == null || local.Type.FullName == "System.Object" && !method.ReturnType.IsValueType))
            {
                local.Type = method.ReturnType;
                changed = true;
            }
        }

        return changed;
    }
}
