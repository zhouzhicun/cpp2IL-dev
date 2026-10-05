using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>A sizeof(T) copy of proved managed storage is a whole T assignment, even when T has no constant size.</summary>
internal static class RuntimeSizedCopyRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        MatchContext? context = null;
        var changed = false;
        foreach (var call in method.ControlFlowGraph!.Instructions.ToArray())
        {
            if (!call.IsCall && call.OpCode != OpCode.IndirectCall) continue;
            var name = call.NativePrototype?.Name ?? (call.Operands[0] is Immediate target
                ? Arm64ImportResolver.GetImportName(method.AppContext, target.UnsignedValue) : null);
            // Checked imports additionally need a capacity proof; the symbolic byte count alone is insufficient.
            if (name is not ("memcpy" or "memmove" or "memset")) continue;
            var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
            if (call.Operands.Count <= first + 2 || call.ImplicitDefinition != null || call.AggregateStoreSize != 0
                || call.AggregateFrameDefinitions is { Count: > 0 }) continue;
            context ??= new MatchContext(method);
            var size = ResolveSize(call.Operands[first + 2], call, context);
            if (size == null || size.Type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext) continue;
            var destination = Target(call.Operands[first], call, context, size.Type);
            DynamicRuntimeBufferProbe.Result? dynamic = null;
            if (destination == null && (dynamic = DynamicRuntimeBufferProbe.Probe(call.Operands[first], size.Type, call, context, first, first + 3, true)) == null) continue;
            IOperand? source = null;
            if (name == "memset")
            {
                if (StructRegionCopyRecovery.Resolve(call.Operands[first + 1], call, context) is not Immediate { Value: 0 }) continue;
            }
            else if ((source = Target(call.Operands[first + 1], call, context, size.Type)) == null) continue;
            if (context.Cfg.Instructions.Any(i => i.OpCode == OpCode.ReadCallResult && i.Operands.Contains(call))) continue;
            var returned = call.OpCode == OpCode.CallVoid ? null : call.Operands[1] as LocalVariable;
            if (call.OpCode != OpCode.CallVoid && returned == null) continue;
            var liveReturn = returned != null && context.DistinctReaders(returned).Any();
            if (dynamic != null && liveReturn) continue;
            if (dynamic != null)
            {
                var storage = new LocalVariable("runtimeBuffer", new Register(null, "RUNTIME_BUFFER_" + method.Locals.Count), size.Type);
                method.Locals.Add(storage); destination = storage;
                foreach (var copy in dynamic.Copies)
                {
                    var output = copy.OpCode == OpCode.CallVoid ? 1 : 2;
                    var copiedStorage = FieldOrLocal(copy.Operands[output], copy, context, size.Type)!;
                    copy.OpCode = copiedStorage is LocalVariable ? OpCode.WriteLocal : OpCode.Move;
                    copy.SetOperands(copiedStorage, storage);
                }
            }
            if (destination is ArrayAccess targetArray)
                destination = AggregateArrayStoreRecovery.ManagedIndex(targetArray, call, context);
            if (source is ArrayAccess sourceArray)
                source = AggregateArrayStoreRecovery.ManagedIndex(sourceArray, call, context);
            var block = context.HomeBlock[call];
            var index = block.Instructions.IndexOf(call);
            IOperand value = new Immediate(0);
            if (source != null)
            {
                // Read the storage at the call, not the SSA value that existed when its address was taken.
                var snapshot = new LocalVariable("copiedValue", new Register(null, "RUNTIME_COPY_" + method.Locals.Count), size.Type);
                method.Locals.Add(snapshot);
                block.Instructions.Insert(index, new Instruction(call.Index,
                    source is LocalVariable ? OpCode.ReadLocal : OpCode.Move, snapshot, source) { Address = call.Address });
                value = snapshot;
            }
            call.OpCode = destination is LocalVariable ? OpCode.WriteLocal : OpCode.Move;
            call.SetOperands(destination!, value);
            if (liveReturn)
            {
                returned!.Type = new ByRefTypeAnalysisContext(size.Type);
                block.Instructions.Insert(block.Instructions.IndexOf(call) + 1,
                    new Instruction(call.Index, OpCode.Move, returned, new AddressOf(destination!)) { Address = call.Address });
            }
            changed = true;
            context = null;
        }
        return changed;
    }

    internal static RuntimeTypeSize? ResolveSize(IOperand value, Instruction use, MatchContext context)
    {
        var visited = new HashSet<LocalVariable>();
        while (value is LocalVariable local && visited.Add(local))
        {
            if (context.MultiplyDefined.Contains(local) || !context.Definitions.TryGetValue(local, out var definition)
                || !context.Dominates(definition, use)
                || definition is not { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    NativeMemoryLane: null, IntegerMoveWidth: 0 or 32 or 64, FloatingMoveWidth: 0,
                    SimdMoveWidth: 0, IntegerToFloatBitMoveWidth: 0, Operands: [_, var source] }) return null;
            // The runtime field is uint32_t: W-register copies preserve its complete value.
            value = source; use = definition;
        }
        return value as RuntimeTypeSize;
    }

    private static IOperand? Target(IOperand address, Instruction use, MatchContext context, TypeAnalysisContext type)
        => FieldOrLocal(address, use, context, type) ?? RuntimeArrayElementProbe.Probe(address, use, type, context);

    internal static IOperand? FieldOrLocal(IOperand address, Instruction use, MatchContext context, TypeAnalysisContext type)
    {
        if (StructRegionCopyRecovery.Resolve(address, use, context) is AddressOf { Target: FieldReference field }
            && ReferenceTypeConstraints.Same(field.Field.FieldType, type)) return field;
        if (StructRegionCopyRecovery.Resolve(address, use, context) is not AddressOf { Target: LocalVariable slot }
            || slot.Type == null || !ReferenceTypeConstraints.Same(slot.Type, type))
            return null;
        // A fixed native frame slot may overlap other SSA frame cells. Its type alone does not establish
        // a variable-sized allocation's extent; that case needs the dynamic-stack region proof.
        return FrameSlots.OffsetOf(slot) == null ? slot : null;
    }
}
