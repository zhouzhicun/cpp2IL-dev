using System;
using System.Collections.Generic;

namespace Cpp2IL.Core.ISIL;

// Expressions can occur inside an array index or an address. Their owners are
// live dependencies too; a shallow operand scan can silently discard them.
internal static class OperandLocals
{
    internal static IEnumerable<LocalVariable> ReadUses(Instruction instruction)
    {
        var destinationIndex = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
        for (var index = 0; index < instruction.Operands.Count; index++)
        {
            var operand = instruction.Operands[index];
            if (index == destinationIndex && operand is LocalVariable && ReferenceEquals(operand, instruction.Destination)) continue;
            foreach (var local in Read(operand)) yield return local;
        }
    }

    internal static IEnumerable<LocalVariable> Read(IOperand operand)
    {
        switch (operand)
        {
            case LocalVariable local: yield return local; break;
            case FieldReference { Field.IsStatic: false } field: yield return field.Local; break;
            case ArrayLength length: yield return length.Array; break;
            case ArrayAccess array:
                yield return array.Array;
                foreach (var index in Read(array.Index)) yield return index;
                break;
            case AddressOf address:
                foreach (var target in Read(address.Target)) yield return target;
                break;
            case MemoryOperand memory:
                if (memory.Base != null) foreach (var basis in Read(memory.Base)) yield return basis;
                if (memory.Index != null) foreach (var index in Read(memory.Index)) yield return index;
                break;
        }
    }

    internal static IOperand Rewrite(IOperand operand, Func<LocalVariable, LocalVariable> replace) => operand switch
    {
        LocalVariable local => replace(local),
        FieldReference field => new FieldReference(field.Field, replace(field.Local), field.Offset),
        ArrayAccess array => new ArrayAccess(replace(array.Array), Rewrite(array.Index, replace)),
        ArrayLength length => new ArrayLength(replace(length.Array)),
        AddressOf address => new AddressOf(Rewrite(address.Target, replace)),
        MemoryOperand memory => new MemoryOperand(memory.Base == null ? null : Rewrite(memory.Base, replace),
            memory.Index == null ? null : Rewrite(memory.Index, replace), memory.Addend, memory.Scale),
        _ => operand
    };
}
