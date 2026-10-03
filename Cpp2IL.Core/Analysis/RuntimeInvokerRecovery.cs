using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Expand a verified MethodInfo invoker into its managed signature and explicit result storage.</summary>
internal static class RuntimeInvokerRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var layout = RuntimeLayoutContract.Get(method.AppContext);
        if (method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian
            || layout?.InvokerAbi != RuntimeLayoutContract.MethodInvokerAbi.OutputBuffer
            || !layout.Offsets.TryGetValue("MethodInfo.invoker_method", out var invokerOffset)) return false;
        MatchContext? context = null;
        var changed = false;
        foreach (var call in method.ControlFlowGraph!.Instructions.ToArray())
        {
            if (call.OpCode != OpCode.IndirectCall || call.CallArgumentLayout != CallArgumentLayout.NativeRegisters
                || call.Operands.Count < 7 || call.ImplicitDefinition != null || call.AggregateStoreSize != 0
                || call.AggregateFrameDefinitions is { Count: > 0 }) continue;
            context ??= new MatchContext(method);
            var info = MethodInfo(call.Operands[3], call, context);
            if (info == null || info.RepresentedMethod is ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true }
                || !MethodPointer(call.Operands[0], call, invokerOffset, info, context)
                || !MethodPointer(call.Operands[2], call, layout.Offsets["MethodInfo.methodPointer"], info, context)) continue;
            var target = info.RepresentedMethod;
            if (target.ReturnType is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                || target.DeclaringType?.IsValueType == true) continue;
            // The native invoker returns void. Do not reinterpret a used X0 clobber as its managed result.
            if (call.Destination is not LocalVariable nativeResult || context.DistinctReaders(nativeResult).Count != 0) continue;
            var arguments = new List<IOperand>();
            if (!target.IsStatic)
            {
                var receiver = call.Operands[4];
                var type = context.TypeOf(receiver);
                if (type == null || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                    || !ReferenceTypeConstraints.Assignable(type, target.DeclaringType!)) continue;
                if (info.RequiresVirtualDispatch && (info.VirtualDispatchReceiver == null
                    || !context.SameValue(receiver, call, info.VirtualDispatchReceiver, call))) continue;
                arguments.Add(receiver);
            }
            var parameterValues = Arguments(call.Operands[5], target, call, context);
            if (parameterValues == null) continue;
            arguments.AddRange(parameterValues);
            LocalVariable? storage = null;
            DynamicRuntimeBufferProbe.Result? dynamic = null;
            if (!target.IsVoid)
            {
                storage = ManagedStorage(call.Operands[6], call, target.ReturnType, context);
                if (storage == null && (dynamic = DynamicRuntimeBufferProbe.Probe(call.Operands[6], target.ReturnType, call, context)) == null) continue;
            }
            else if (Resolve(call.Operands[6], call, context) is not Immediate { Value: 0 }) continue;

            var block = context.HomeBlock[call];
            var result = target.IsVoid ? null : new LocalVariable("invokerResult", new Register(null, "INVOKER_RESULT_" + method.Locals.Count), target.ReturnType);
            if (result != null) method.Locals.Add(result);
            var operands = new List<IOperand> { target };
            if (result != null) operands.Add(result);
            operands.AddRange(arguments);
            var managedCall = new Instruction(call.Index, result == null ? OpCode.CallVoid : OpCode.Call, operands)
            { Address = call.Address, CallArgumentLayout = CallArgumentLayout.Signature, RequiresVirtualDispatch = info.RequiresVirtualDispatch };
            block.Instructions.Insert(block.Instructions.IndexOf(call), managedCall);
            if (storage != null)
                block.Instructions.Insert(block.Instructions.IndexOf(call), new Instruction(call.Index, OpCode.WriteLocal, storage, result!) { Address = call.Address });
            if (dynamic != null)
                foreach (var copy in dynamic.Copies)
                {
                    var first = copy.OpCode == OpCode.CallVoid ? 1 : 2;
                    var destination = ManagedStorage(copy.Operands[first], copy, target.ReturnType, context)!;
                    copy.OpCode = OpCode.WriteLocal;
                    copy.SetOperands(destination, result!);
                }
            // Keep old call-result captures attached to the retired *native void call*. They must
            // never be reinterpreted as FP/HFA return lanes of the new managed call.
            call.OpCode = OpCode.Nop; call.SetOperands();
            call.EvidenceArchive?.RecordRecognition("RuntimeInvoker", dynamic == null ? [call] : [call, dynamic.Allocation, .. dynamic.Copies], managedCall, context.Cfg);
            changed = true; context = null;
        }
        return changed;
    }

    private static List<IOperand>? Arguments(IOperand array, MethodAnalysisContext target, Instruction call, MatchContext context)
    {
        if (target.Parameters.Count == 0) return [];
        if (Resolve(array, call, context) is not AddressOf { Target: LocalVariable frame }
            || FrameSlots.OffsetOf(frame) is not { } start) return null;
        var values = new List<IOperand>();
        for (var index = 0; index < target.Parameters.Count; index++)
        {
            var slot = FrameValue(start + index * 8L, 8, call, context);
            if (slot == null) return null;
            var expected = target.Parameters[index].ParameterType;
            var value = slot.Value.Value;
            var observed = slot.Value.At;
            if (expected is ByRefTypeAnalysisContext byref)
            {
                var address = Resolve(value, observed, context);
                if (address is not AddressOf { Target: LocalVariable addressed } || FrameSlots.OffsetOf(addressed) != null
                    || addressed.Type == null || !ReferenceTypeConstraints.Same(addressed.Type, byref.ElementType)) return null;
                values.Add(address); continue;
            }
            // Open T has a runtime-dependent representation. Its name alone does not establish
            // whether args[i] holds the value's address or a direct object reference.
            if (expected is GenericParameterTypeAnalysisContext || expected.HasAnyGenericParameters()
                || expected is PointerTypeAnalysisContext) return null;
            if (!expected.IsValueType)
            {
                if (!context.SameValue(value, observed, value, call)
                    || value is not Immediate { Value: 0 } && !ReferenceTypeConstraints.Assignable(context.TypeOf(value), expected)) return null;
                values.Add(value); continue;
            }
            if (Resolve(value, observed, context) is not AddressOf { Target: LocalVariable input }
                || FrameSlots.OffsetOf(input) is not { } offset
                || TypeSizes.SizeAndAlignment(expected, 8)?.Size is not (> 0 and <= 16 and var width)) return null;
            var contents = FrameValue(offset, (int)width, call, context);
            if (contents == null || !context.SameValue(contents.Value.Value, contents.Value.At, contents.Value.Value, call)) return null;
            var actual = context.TypeOf(contents.Value.Value);
            if (contents.Value.Value is not Immediate && (actual == null || !ReferenceTypeConstraints.Same(actual, expected))) return null;
            if (contents.Value.Value is Immediate && !ScalarMemoryRecovery.IsScalar(expected)) return null;
            if (contents.Value.Value is Immediate literal && width < 4 && !FitsSmallScalar(literal.Value, expected)) return null;
            values.Add(contents.Value.Value);
        }
        return values;
    }

    private static bool FitsSmallScalar(long value, TypeAnalysisContext type)
        => (type.IsEnumType ? type.EnumUnderlyingType : type)?.FullName switch
        {
            "System.Boolean" => value is 0 or 1,
            "System.Byte" => value is >= 0 and <= byte.MaxValue,
            "System.SByte" => value is >= sbyte.MinValue and <= sbyte.MaxValue,
            "System.UInt16" or "System.Char" => value is >= 0 and <= ushort.MaxValue,
            "System.Int16" => value is >= short.MinValue and <= short.MaxValue,
            _ => false
        };

    private static (IOperand Value, Instruction At)? FrameValue(long offset, int width, Instruction use, MatchContext context)
    {
        if (context.FrameMemory.ReachingStore(offset, width, use) is not
                { OpCode: OpCode.Move, Operands: [LocalVariable slot, var value] } store
            || FrameSlots.OffsetOf(slot) != offset || context.FrameMemory.ProvenStoreWidth(store, slot) != width
            || store.NativeMemoryAccess is { Ordered: true } || store.NativeMemoryLane is { Ordered: true }) return null;
        return (value, store);
    }

    internal static LocalVariable? ManagedStorage(IOperand address, Instruction use, TypeAnalysisContext type, MatchContext context)
        => Resolve(address, use, context) is AddressOf { Target: LocalVariable storage }
            && FrameSlots.OffsetOf(storage) == null && storage.Type != null && ReferenceTypeConstraints.Same(storage.Type, type) ? storage : null;

    internal static bool PlainPointerMove(Instruction instruction) => instruction is
    { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null,
        IntegerMoveWidth: 0 or 64, FloatingMoveWidth: 0, SimdMoveWidth: 0, IntegerToFloatBitMoveWidth: 0, Operands.Count: 2 };

    internal static IOperand Resolve(IOperand value, Instruction use, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (value is LocalVariable local && seen.Add(local) && !context.MultiplyDefined.Contains(local)
            && context.Definitions.TryGetValue(local, out var definition) && context.Dominates(definition, use) && PlainPointerMove(definition))
        { value = definition.Operands[1]; use = definition; }
        return value;
    }

    private static RuntimeMethodInfoAnalysisContext? MethodInfo(IOperand value, Instruction at, MatchContext context)
    {
        value = Resolve(value, at, context);
        if (value is LocalVariable local)
        {
            if (context.MultiplyDefined.Contains(local)) return null;
            if (context.Definitions.TryGetValue(local, out var definition))
            {
                // A propagated metadata type cannot repair a truncated W-register pointer or an
                // unproved phi. Plain full-width copies were already followed above; the remaining
                // accepted producer is a full native metadata-handle load resolved by earlier passes.
                // MetadataResolver replaces the memory source with methodof(M), while retaining
                // the native load's width/evidence. Follow that proved source, not the destination's
                // propagated type, which can be stale or contradictory.
                if (!context.Dominates(definition, at) || definition is not
                    { OpCode: OpCode.Move, MemoryAccessSize: 8, IntegerMoveWidth: 0 or 64,
                        FloatingMoveWidth: 0, SimdMoveWidth: 0, IntegerToFloatBitMoveWidth: 0,
                        NativeMemoryAccess: { ByteCount: 8, RegisterWidth: 64, Signed: false, Floating: false, Ordered: false },
                        Operands: [_, MemoryOperand or RuntimeMethodInfoAnalysisContext] }) return null;
                if (definition.Operands[1] is RuntimeMethodInfoAnalysisContext resolved) return resolved;
            }
            else if (!local.IsMethodInfo && !context.Method.ParameterLocals.Contains(local)) return null;
            if (local.Type is RuntimeMethodInfoAnalysisContext typed) return typed;
        }
        return value as RuntimeMethodInfoAnalysisContext;
    }

    private static bool MethodPointer(IOperand pointer, Instruction at, int offset, RuntimeMethodInfoAnalysisContext expected, MatchContext context)
    {
        pointer = Resolve(pointer, at, context);
        if (pointer is not LocalVariable local || context.MultiplyDefined.Contains(local)
            || !context.Definitions.TryGetValue(local, out var load) || !context.Dominates(load, at)
            || load is not { OpCode: OpCode.Move, MemoryAccessSize: 8, NativeMemoryAccess: { ByteCount: 8, RegisterWidth: 64, Signed: false, Floating: false, Ordered: false },
                Operands: [_, MemoryOperand { Index: null, Scale: 0 } memory] }
            || memory.Addend != offset || memory.Base == null || MethodInfo(memory.Base, load, context) is not { } actual
            || !context.MemoryUnchangedAfter(load, at)) return false;
        return SameMethod(actual.RepresentedMethod, expected.RepresentedMethod)
            && actual.RequiresVirtualDispatch == expected.RequiresVirtualDispatch
            && (!actual.RequiresVirtualDispatch || actual.VirtualDispatchReceiver != null && expected.VirtualDispatchReceiver != null
                && context.SameValue(actual.VirtualDispatchReceiver, load, expected.VirtualDispatchReceiver, at));
    }

    private static bool SameMethod(MethodAnalysisContext a, MethodAnalysisContext b)
    {
        if (ReferenceEquals(a, b)) return true;
        if (a is not ConcreteGenericMethodAnalysisContext ga || b is not ConcreteGenericMethodAnalysisContext gb
            || !ReferenceEquals(ga.BaseMethodContext, gb.BaseMethodContext)) return false;
        var left = ga.TypeGenericParameters.Concat(ga.MethodGenericParameters).ToArray();
        var right = gb.TypeGenericParameters.Concat(gb.MethodGenericParameters).ToArray();
        return ga.TypeGenericParameters.Count == gb.TypeGenericParameters.Count && left.Length == right.Length
            && left.Zip(right).All(p => ReferenceTypeConstraints.Same(p.First, p.Second));
    }
}
