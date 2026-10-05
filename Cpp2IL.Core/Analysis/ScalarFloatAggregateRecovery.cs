using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A complete single-lane FP snapshot may denote either a value record or its scalar
/// leaf. Project only a proved scalar consumer; keep the captured record and its
/// whole-value consumers intact, including across calls which change the source field.
/// </summary>
internal static class ScalarFloatAggregateRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian) return false;
        var context = new MatchContext(method);
        HashSet<LocalVariable>? mutable = null;
        var changed = false;
        foreach (var instruction in context.Cfg.Instructions.ToArray())
        {
            var consumers = new List<(int Index, TypeAnalysisContext Type)>();
            if (instruction.OpCode is OpCode.Call or OpCode.CallVoid
                && instruction.HasSignatureArguments && instruction.CallArgumentLayout == CallArgumentLayout.Signature
                && instruction.Operands[0] is MethodAnalysisContext callee)
            {
                var first = (instruction.OpCode == OpCode.Call ? 2 : 1) + (callee.IsStatic ? 0 : 1);
                if (instruction.Operands.Count != first + callee.Parameters.Count) continue;
                for (var p = 0; p < callee.Parameters.Count; p++) consumers.Add((first + p, callee.Parameters[p].ParameterType));
            }
            else if (instruction is { OpCode: OpCode.Move, Operands: [var destination, LocalVariable] })
            {
                var expected = destination switch { LocalVariable local => local.Type, FieldReference field => field.Field.FieldType, _ => null };
                var width = expected?.FullName switch { "System.Single" => 4, "System.Double" => 8, _ => 0 };
                // A native scalar store or FP register copy has a precise lane width.
                // Do not reinterpret arbitrary integer stores or an aggregate copy.
                if (width != 0 && (instruction.FloatingMoveWidth == width * 8 && instruction.MemoryAccessSize == 0
                    || instruction.NativeMemoryAccess is { Floating: true, Ordered: false } native
                        && native.ByteCount == width && native.RegisterWidth == width * 8 && instruction.MemoryAccessSize == width))
                    consumers.Add((1, expected!));
            }
            else if (instruction is { OpCode: OpCode.Return, Operands: [LocalVariable] }) consumers.Add((0, method.ReturnType));
            foreach (var (index, expected) in consumers)
            {
                if (expected.FullName is not ("System.Single" or "System.Double")
                    || instruction.Operands[index] is not LocalVariable { Type: { } type } value
                    || type.HasAnyGenericParameters() || Arm64HfaLayout.Get(type) is not [var leaf]
                    || leaf.Offset != 0 || leaf.Type.FullName != expected.FullName
                    || !Snapshot(value, type, expected.FullName == "System.Single" ? 4 : 8, instruction, [])) continue;
                var inserted = new List<Instruction>();
                var field = HfaValueRecovery.ReadLeaf(method, value, type, leaf, inserted);
                foreach (var setup in inserted)
                {
                    setup.Address = instruction.Address;
                    context.InsertBefore(instruction, setup);
                }
                instruction.SetOperand(index, field);
                context.Rewrote(instruction);
                changed = true;
            }
        }
        return changed;

        bool Snapshot(LocalVariable value, TypeAnalysisContext type, int width, Instruction use, HashSet<LocalVariable> seen)
        {
            if (!seen.Add(value) || seen.Count > 16 || value.IsThis || FrameSlots.OffsetOf(value) != null
                || !ArrayElementAddressRecovery.Stable(value, context)
                || !ConstructorInitializationSummary.SameType(value.Type, type)
                || (mutable ??= MutableValueStorage.Collect(context.Cfg)).Contains(value)
                || !context.Definitions.TryGetValue(value, out var definition) || !context.Dominates(definition, use)) return false;
            if (definition is { OpCode: OpCode.Move, NativeMemoryLane: null,
                    NativeMemoryAccess: { Signed: false, Floating: true, Ordered: false } native,
                    Operands: [_, FieldReference field] }
                && definition.MemoryAccessSize == width && native.ByteCount == width && native.RegisterWidth == width * 8)
                return ConstructorInitializationSummary.SameType(field.Field.FieldType, type)
                    && TypeSizes.UnboxedSize(type, 8) == width;
            if (definition is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext producer, _, ..] }
                && definition.HasSignatureArguments && definition.CallArgumentLayout == CallArgumentLayout.Signature)
                return ConstructorInitializationSummary.SameType(producer.ReturnType, type);
            return definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null,
                    IntegerToFloatBitMoveWidth: 0, IntegerMoveWidth: 0, SimdMoveWidth: 0, Operands: [_, LocalVariable source] }
                && (definition.FloatingMoveWidth == 0 || definition.FloatingMoveWidth == width * 8)
                && Snapshot(source, type, width, definition, seen);
        }
    }
}
