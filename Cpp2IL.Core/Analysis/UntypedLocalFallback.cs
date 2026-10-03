using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Types the temporaries the metadata never names. A local that only ever holds a comparison result, a boolean
/// combination or an integer computation is a bool or an int, and saying so keeps the IL generator from falling
/// back to <c>object</c> - which turns <c>!flag</c> into <c>object obj = !flag</c> and makes ILSpy emit
/// "Expected O, but got I4" for every use. Only the definitions decide, so a value that may be a reference
/// (a bare <c>0</c> that is really <c>null</c>) is left alone.
/// </summary>
public static class UntypedLocalFallback
{
    public static void Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var definitions = new Dictionary<LocalVariable, List<Instruction>>();
        var uses = new Dictionary<LocalVariable, List<Instruction>>();

        foreach (var instruction in cfg.Instructions)
        {
            if (instruction.Destination is LocalVariable destination)
            {
                if (!definitions.TryGetValue(destination, out var defs)) definitions[destination] = defs = [];
                defs.Add(instruction);
            }
            for (var i = 0; i < instruction.Operands.Count; i++)
            {
                if (instruction.Operands[i] is not LocalVariable local)
                    continue;
                if (ReferenceEquals(instruction.Destination, local)
                    && i == (instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0)) continue;
                if (!uses.TryGetValue(local, out var list)) uses[local] = list = [];
                list.Add(instruction);
            }
        }

        // a local that addresses memory (a field/array base, a struct whose address is taken) holds a reference or
        // pointer whatever its definitions look like: never an integer
        var addressing = new HashSet<LocalVariable>();
        foreach (var instruction in cfg.Instructions)
            foreach (var operand in instruction.Operands)
                switch (operand)
                {
                    case MemoryOperand { Base: LocalVariable memoryBase }:
                        addressing.Add(memoryBase);
                        break;
                    case FieldReference { Local: { } fieldLocal }:
                        addressing.Add(fieldLocal);
                        break;
                    case ArrayAccess { Array: { } arrayLocal }:
                        addressing.Add(arrayLocal);
                        break;
                    case ArrayLength { Array: { } lengthLocal }:
                        addressing.Add(lengthLocal);
                        break;
                    case AddressOf { Target: LocalVariable addressed }:
                        addressing.Add(addressed);
                        break;
                }
        foreach (var local in addressing)
            definitions.Remove(local);

        var booleanType = method.AppContext.SystemTypes.SystemBooleanType;
        var int32Type = method.AppContext.SystemTypes.SystemInt32Type;
        var int64Type = method.AppContext.SystemTypes.SystemInt64Type;

        // Optimistic pass: a local whose definitions are all integer-shaped and whose operands are constants, integers,
        // or other such locals is an integer, even when the values only reference each other (a loop counter is
        // phi(0, counter - 1): neither side is typed until the other is). Start from every candidate and drop the
        // ones that mention anything else until nothing changes.
        var optimistic = new HashSet<LocalVariable>(definitions.Where(kv => kv.Key.Type == null && kv.Value.Count > 0 && kv.Value.All(d => IsIntegerShaped(d))).Select(kv => kv.Key));
        bool dropped;
        do
        {
            dropped = false;
            foreach (var local in optimistic.ToList())
            {
                if (definitions[local].All(d => d.Operands.Skip(1).All(o => o is Immediate || o is ArrayLength
                        || o is LocalVariable { Type: { } t } && (IsIntegral(t, out _) || t == booleanType && d.OpCode is not OpCode.Move and not OpCode.Phi)
                        || o is FieldReference { Field.FieldType: { } ft } && IsIntegral(ft, out _)
                        || o is LocalVariable { Type: null } other && optimistic.Contains(other))))
                    continue;

                optimistic.Remove(local);
                dropped = true;
            }
        } while (dropped);

        foreach (var local in optimistic)
        {
            if (definitions[local].Any(d => !IsZeroMove(d)) || UsedArithmetically(local, uses))
                local.Type = definitions[local].Any(d => d.IntegerShiftWidth is 32 or 64 ? d.IntegerShiftWidth == 64
                    : d.Operands.Skip(1).Any(o => o is Immediate { Value: < int.MinValue or > int.MaxValue } || o is LocalVariable { Type: { } t } && IsIntegral(t, out var w) && w)) ? int64Type : int32Type;
        }

        bool changed;
        do
        {
            changed = false;
            foreach (var (local, defs) in definitions)
            {
                if (local.Type != null || defs.Count == 0)
                    continue;

                // Only after metadata/field recovery: a surviving byte-address calculation must not fall back to
                // object, but assigning IntPtr earlier would hide opportunities to recognize fields/array elements.
                if (defs.Count == 1 && Inference.PointerArithmeticInferrer.Infer(defs[0], method))
                {
                    changed = true;
                    continue;
                }

                if (defs.All(d => IsBooleanDefinition(d, booleanType)))
                {
                    local.Type = booleanType;
                    changed = true;
                }
                else if (defs.All(d => IsIntegerDefinition(d, booleanType, int64Type, out _)) && (defs.Any(d => !IsZeroMove(d)) || UsedArithmetically(local, uses)))
                {
                    local.Type = defs.Any(d => IsIntegerDefinition(d, booleanType, int64Type, out var wide) && wide) ? int64Type : int32Type;
                    changed = true;
                }
            }
        } while (changed);
    }

    private static bool IsIntegerShaped(Instruction d) =>
        d.OpCode is OpCode.Move or OpCode.Phi or OpCode.Not or OpCode.Negate or OpCode.And or OpCode.Or or OpCode.Xor
            or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo
        && (d.OpCode != OpCode.Move || d.Operands[1] is Immediate or LocalVariable or FieldReference or ArrayLength);

    private static bool IsZeroMove(Instruction d) => d is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] };

    private static bool IsBooleanOperand(IOperand operand, TypeAnalysisContext booleanType) =>
        operand is Immediate { Value: 0 or 1 } || operand is LocalVariable { Type: { } t } && t == booleanType;

    private static bool IsBooleanDefinition(Instruction d, TypeAnalysisContext booleanType) =>
        d.OpCode is >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual
        || d.OpCode is OpCode.Not or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Phi
            && d.Operands.Skip(1).All(o => IsBooleanOperand(o, booleanType))
            && d.Operands.Skip(1).Any(o => o is LocalVariable);

    // An integer computation from integer or constant operands; wide when any operand is 64-bit
    private static bool IsIntegerDefinition(Instruction d, TypeAnalysisContext booleanType, TypeAnalysisContext int64Type, out bool wide)
    {
        wide = false;
        if (d.OpCode is not (OpCode.Move or OpCode.Phi or OpCode.Not or OpCode.Negate or OpCode.And or OpCode.Or or OpCode.Xor
            or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo))
            return false;

        for (var i = 1; i < d.Operands.Count; i++)
        {
            switch (d.Operands[i])
            {
                case Immediate { Value: >= int.MinValue and <= int.MaxValue }:
                    continue;
                case Immediate:
                    wide = true;
                    continue;
                case LocalVariable { Type: { } t } when IsIntegral(t, out var operandWide):
                    wide |= operandWide;
                    continue;
                case FieldReference { Field.FieldType: { } ft } when IsIntegral(ft, out var fieldWide):
                    wide |= fieldWide;
                    continue;
                case ArrayLength:
                    continue;
                case LocalVariable { Type: { } t } when t == booleanType && d.OpCode is not OpCode.Move and not OpCode.Phi:
                    continue; // bool used as 0/1 in arithmetic
                default:
                    return false;
            }
        }

        if (d.IntegerShiftWidth is 32 or 64)
            wide = d.IntegerShiftWidth == 64;
        return d.OpCode is not OpCode.Phi || d.Operands.Count > 1;
    }

    private static bool IsIntegral(string fullName, out bool wide)
    {
        wide = fullName is "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr";
        return wide || fullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" or "System.Char";
    }

    // an enum is its underlying integer: (int)Status - 1 and Flags & 4 are integer arithmetic
    private static bool IsIntegral(Model.Contexts.TypeAnalysisContext type, out bool wide)
        => IsIntegral((type.IsEnumType ? type.EnumUnderlyingType?.FullName ?? "System.Int32" : type.FullName) ?? "", out wide);

    private static bool UsedArithmetically(LocalVariable local, Dictionary<LocalVariable, List<Instruction>> uses) =>
        uses.TryGetValue(local, out var list) && list.Any(u => u.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo
            or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.And or OpCode.Or or OpCode.Xor
            or OpCode.CheckGreater or OpCode.CheckLess or OpCode.CheckGreaterOrEqual or OpCode.CheckLessOrEqual
            or OpCode.CheckGreaterUnsigned or OpCode.CheckLessUnsigned or OpCode.CheckGreaterOrEqualUnsigned or OpCode.CheckLessOrEqualUnsigned);
}
