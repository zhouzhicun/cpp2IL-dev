using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis;

/// <summary>A native vtable invocation names a slot contract, not one observed override.</summary>
internal static class NativeVirtualCallContract
{
    // Preserve the object from which the class header was read. Merely knowing the
    // header's inferred class type does not prove that two objects share a vtable.
    internal static IOperand? ReceiverOfClassHeader(IOperand? value, IReadOnlyDictionary<LocalVariable, Instruction> definitions)
    {
        var seen = new HashSet<LocalVariable>();
        while (value is LocalVariable local && seen.Add(local) && definitions.TryGetValue(local, out var definition))
        {
            if (definition is { OpCode: OpCode.Move, Operands: [_, MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable receiver }] })
            {
                value = receiver;
                while (value is LocalVariable source && seen.Add(source) && definitions.TryGetValue(source, out var copy)
                    && copy is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, IntegerMoveWidth: 0 or 64,
                        Operands: [_, LocalVariable input] }) value = input;
                return value;
            }
            if (definition is not { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null, IntegerMoveWidth: 0 or 64,
                Operands: [_, LocalVariable next] }) return null;
            value = next;
        }
        return null;
    }

    internal static MethodAnalysisContext Declaration(MethodAnalysisContext implementation)
    {
        var current = implementation;
        var seen = new HashSet<MethodAnalysisContext>();
        while (seen.Add(current) && current.IsVirtual && !current.IsStatic && !current.IsNewSlot
            && current.DeclaringType is { IsValueType: false, IsInterface: false }
            && current.BaseMethod is { IsVirtual: true, IsStatic: false, DeclaringType.IsInterface: false } parent
            && parent.Name == current.Name && parent.GenericParameters.Count == current.GenericParameters.Count
            && parent.ReturnType.FullName == current.ReturnType.FullName
            && parent.Parameters.Select(p => p.ParameterType.FullName).SequenceEqual(current.Parameters.Select(p => p.ParameterType.FullName)))
            current = parent;
        return current;
    }
}
