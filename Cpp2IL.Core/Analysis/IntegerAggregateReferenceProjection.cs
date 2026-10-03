using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Project reference and integral consumers of a proven low return lane while retaining whole-value uses.</summary>
internal static class IntegerAggregateReferenceProjection
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian) return false;
        // Most methods have no integer-pair return. Do not rebuild def/use, mutability and dominance facts
        // in every type-inference round when there cannot be an eligible origin.
        if (!method.ControlFlowGraph!.Blocks.Any(b => b.Instructions.Any(i => i.OpCode == OpCode.Move
                && (i.IntegerAggregateLowLaneType != null || i.IntegerAggregateReturnCall != null)))) return false;
        var context = new MatchContext(method);
        var mutable = MutableValueStorage.Collect(context.Cfg);
        var changed = false;
        var captures = new Dictionary<Instruction, LocalVariable>();
        var names = method.Locals.Select(l => l.Name).Concat(method.Parameters.Select(p => p.ParameterName)).ToHashSet();
        foreach (var instruction in context.Cfg.Instructions.ToArray())
        foreach (var (index, expected) in ReferenceOperands(instruction, method).Concat(IntegralOperands(instruction, method)))
        {
            var width = IntegralWidth(expected);
            var integral = width != 0;
            if (!integral) width = 8;
            if (Find(instruction.Operands[index], instruction, [], width) is not { } anchor
                || OriginType(anchor) is not { } type || type.HasAnyGenericParameters()
                || TypeSizes.UnboxedSize(type, 8) is <= 8 or > 16
                || NarrowAggregateFieldAccess.Path(type, width, 8) is not { } path) continue;
            var leaf = path[^1].Field.FieldType;
            if (integral ? !Same(leaf, expected!) : !ReferenceType(leaf) || expected != null && !Compatible(leaf, expected)) continue;
            if (!captures.TryGetValue(anchor, out var captured))
            {
                var owner = (LocalVariable)anchor.Destination!;
                if (owner.Type != null && !Same(owner.Type, type)) continue;
                owner.Type = type;
                var after = anchor;
                foreach (var part in path.Take(path.Count - 1))
                {
                    var member = Local(part.Field.FieldType);
                    var read = new Instruction(-1, OpCode.Move, member, new FieldReference(part.Field, owner, (int)part.Offset))
                        { Address = anchor.Address, AggregateStoreSize = TypeSizes.UnboxedSize(part.Field.FieldType, 8) };
                    context.InsertAfter(after, read); after = read; owner = member;
                }
                captured = Local(path[^1].Field.FieldType);
                var capture = new Instruction(-1, OpCode.Move, captured, new FieldReference(path[^1].Field, owner, (int)path[^1].Offset)) { Address = anchor.Address };
                context.InsertAfter(after, capture); captures.Add(anchor, captured);
            }
            instruction.SetOperand(index, captured); context.Rewrote(instruction); changed = true;
        }
        return changed;

        Instruction? Find(IOperand operand, Instruction use, HashSet<LocalVariable> seen, int width)
        {
            if (operand is not LocalVariable local || !seen.Add(local) || context.MultiplyDefined.Contains(local)
                || mutable.Contains(local) || method.ParameterLocals.Contains(local) || FrameSlots.OffsetOf(local) != null
                || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, use)) return null;
            if (definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, IntegerMoveWidth: 0,
                    Operands: [_, LocalVariable] } && (definition.IntegerAggregateLowLaneType != null || definition.IntegerAggregateReturnCall != null)) return definition;
            // A word copy preserves a complete 1/2/4-byte integer leaf, but cannot carry a reference or I8.
            return definition is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, IntegerMoveWidth: 32 or 64, Operands: [_, var source] }
                && definition.IntegerMoveWidth / 8 >= width ? Find(source, definition, seen, width) : null;
        }
        TypeAnalysisContext? OriginType(Instruction anchor)
        {
            if (anchor.IntegerAggregateReturnCall is not { } call) return anchor.IntegerAggregateLowLaneType;
            // A shared native address is not a managed signature. Recheck the resolved producer each
            // round, rather than trusting the provisional type used when the return lanes were lifted.
            if (call is not { OpCode: OpCode.Call, CallArgumentLayout: CallArgumentLayout.Signature,
                    Operands: [MethodAnalysisContext callee, LocalVariable produced, ..] }
                || !ReferenceEquals(anchor.Operands[1], produced) || method.ParameterLocals.Contains(produced)
                || FrameSlots.OffsetOf(produced) != null || context.MultiplyDefined.Contains(produced)
                || !context.Definitions.TryGetValue(produced, out var definition) || !ReferenceEquals(definition, call)
                || !context.HomeBlock.TryGetValue(call, out var block) || !context.HomeBlock.TryGetValue(anchor, out var anchorBlock)
                || !ReferenceEquals(block, anchorBlock)) return null;
            // Capture before any intervening write, address escape or call can mutate return storage.
            // Later mutations are allowed: the low-lane Move already holds an independent snapshot.
            var before = block.Instructions.IndexOf(call); var after = block.Instructions.IndexOf(anchor);
            if (after <= before || block.Instructions.Skip(before + 1).Take(after - before - 1).Any(i => i.OpCode != OpCode.Nop)
                || callee.ReturnType.HasAnyGenericParameters() || !new Arm64CallingConventionResolver().ReturnsInRegisterPair(callee)) return null;
            return callee.ReturnType;
        }
        LocalVariable Local(TypeAnalysisContext type)
        {
            var index = method.Locals.Count; string name;
            do name = $"RETURN_REFERENCE_{index++}"; while (!names.Add(name));
            var local = new LocalVariable(name, new Register(null, name), type); method.Locals.Add(local); return local;
        }
    }

    private static IEnumerable<(int Index, TypeAnalysisContext? Expected)> ReferenceOperands(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual && instruction.IntegerComparisonWidth == 64
            && instruction.Operands.Count == 3)
        {
            if (instruction.Operands[2] is Immediate { Value: 0 }) yield return (1, null);
            if (instruction.Operands[1] is Immediate { Value: 0 }) yield return (2, null);
        }
        if (instruction is { OpCode: OpCode.Return, Operands.Count: 1 } && ReferenceType(method.ReturnType)) yield return (0, method.ReturnType);
        if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference field, _] } && FullReferenceStore(instruction) && ReferenceType(field.Field.FieldType)) yield return (1, field.Field.FieldType);
        if (instruction is { OpCode: OpCode.Move, Operands: [ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array }, _] }
            && FullReferenceStore(instruction) && ReferenceType(array.ElementType)) yield return (1, array.ElementType);
        MethodAnalysisContext? callee = null; var first = 0; var hasReceiver = false;
        if (instruction.HasSignatureArguments && instruction.Operands[0] is MethodAnalysisContext called)
        { callee = called; first = instruction.OpCode == OpCode.Call ? 2 : 1; hasReceiver = !called.IsStatic; }
        if (instruction is { OpCode: OpCode.ConstructObject, Operands: [_, MethodAnalysisContext constructor, ..] })
        { callee = constructor; first = 2; }
        if (callee == null) yield break;
        var count = first + (hasReceiver ? 1 : 0) + callee.Parameters.Count;
        if (instruction.Operands.Count != count && (instruction.OpCode == OpCode.ConstructObject || instruction.Operands.Count != count + 1)) yield break;
        if (hasReceiver && instruction.Operands.Count > first && ReferenceType(callee.DeclaringType)) yield return (first, callee.DeclaringType);
        var offset = first + (hasReceiver ? 1 : 0);
        for (var p = 0; p < callee.Parameters.Count && offset + p < instruction.Operands.Count; p++)
            if (ReferenceType(callee.Parameters[p].ParameterType)) yield return (offset + p, callee.Parameters[p].ParameterType);
    }

    private static bool FullReferenceStore(Instruction instruction) => instruction.Address == 0 && instruction.MemoryAccessSize == 0 && instruction.NativeMemoryAccess == null
        || instruction.MemoryAccessSize == 8 && instruction.NativeMemoryAccess is { ByteCount: 8, RegisterWidth: 64, Floating: false, Ordered: false };

    private static IEnumerable<(int Index, TypeAnalysisContext? Expected)> IntegralOperands(Instruction instruction, MethodAnalysisContext method)
    {
        if (instruction is { OpCode: OpCode.Return, Operands.Count: 1 } && IntegralWidth(method.ReturnType) != 0)
            yield return (0, method.ReturnType);
        var stored = instruction.Operands.FirstOrDefault() switch
        {
            FieldReference field => field.Field.FieldType,
            ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } => array.ElementType,
            _ => null
        };
        if (instruction is { OpCode: OpCode.Move, Operands.Count: 2 } && IntegralWidth(stored) is > 0 and var width
            && (instruction.Address == 0 && instruction.MemoryAccessSize == 0 && instruction.NativeMemoryAccess == null
                || instruction.MemoryAccessSize == width && instruction.NativeMemoryAccess is { Floating: false, Ordered: false } native
                && native.ByteCount == width && native.RegisterWidth == (width == 8 ? 64 : 32))) yield return (1, stored);
        MethodAnalysisContext? callee = null;var first = 0;
        if (instruction.HasSignatureArguments && instruction.Operands[0] is MethodAnalysisContext called)
        { callee = called;first = (instruction.OpCode == OpCode.Call ? 2 : 1) + (called.IsStatic ? 0 : 1); }
        if (instruction is { OpCode: OpCode.ConstructObject, Operands: [_, MethodAnalysisContext constructor, ..] })
        { callee = constructor;first = 2; }
        if (callee == null || instruction.Operands.Count != first + callee.Parameters.Count
            && (instruction.OpCode == OpCode.ConstructObject || instruction.Operands.Count != first + callee.Parameters.Count + 1)) yield break;
        for (var p = 0; p < callee.Parameters.Count; p++)
            if (IntegralWidth(callee.Parameters[p].ParameterType) != 0) yield return (first + p, callee.Parameters[p].ParameterType);
    }

    private static int IntegralWidth(TypeAnalysisContext? type)
    {
        return type?.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" => 1,
            "System.Char" or "System.Int16" or "System.UInt16" => 2,
            "System.Int32" or "System.UInt32" => 4,
            "System.Int64" or "System.UInt64" => 8,
            _ => 0
        };
    }

    private static bool ReferenceType(TypeAnalysisContext? type) => type is { IsValueType: false }
        and not (GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext);
    private static bool Same(TypeAnalysisContext a, TypeAnalysisContext b) => a.FullName == b.FullName && ReferenceEquals(a.DeclaringAssembly, b.DeclaringAssembly);
    private static bool Compatible(TypeAnalysisContext actual, TypeAnalysisContext expected) => ReferenceType(expected)
        && (expected.FullName == "System.Object" || Same(actual, expected));
}
