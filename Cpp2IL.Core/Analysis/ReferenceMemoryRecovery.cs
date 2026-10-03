using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>A whole managed reference written through a byref updates its referent, not the address local.</summary>
internal static class ReferenceMemoryRecovery
{
    internal static bool TryLift(Instruction instruction, int pointerSize)
    {
        if (instruction.OpCode != OpCode.Move
            || instruction.Operands is not [MemoryOperand
                { Base: LocalVariable { Type: ByRefTypeAnalysisContext { ElementType: { } target } },
                    Index: null, Addend: 0, Scale: 0 } memory, { } value]
            || !IsReference(target)
            || instruction.NativeMemoryAccess is not { Signed: false, Floating: false } access
            || access.ByteCount != pointerSize || access.RegisterWidth != pointerSize * 8
            || instruction.MemoryAccessSize != 0 && instruction.MemoryAccessSize != pointerSize)
            return false;
        var source = value switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            StringLiteral => target.AppContext.SystemTypes.SystemStringType,
            _ => null,
        };
        if (value is not Immediate { Value: 0 }
            && (source == null || !IsReference(source) || !Assignable(source, target))) return false;
        instruction.OpCode = OpCode.WriteMemory;
        instruction.SetOperands(target, memory, value);
        instruction.NativeMemoryAccess = access;
        instruction.MemoryAccessSize = pointerSize;
        return true;
    }

    internal static bool IsReference(TypeAnalysisContext type) => !type.IsValueType
        && type is not (GenericParameterTypeAnalysisContext or PointerTypeAnalysisContext or ByRefTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext
            or StaticFieldStorageTypeAnalysisContext or RgctxTableTypeAnalysisContext);

    private static bool Assignable(TypeAnalysisContext source, TypeAnalysisContext target)
    {
        if (target == source.AppContext.SystemTypes.SystemObjectType) return true;
        var seen = new HashSet<TypeAnalysisContext>();
        var pending = new Stack<TypeAnalysisContext>();
        pending.Push(source);
        while (pending.Count != 0)
        {
            var current = pending.Pop();
            if (!seen.Add(current)) continue;
            if (current.FullName == target.FullName && ReferenceEquals(current.DeclaringAssembly, target.DeclaringAssembly)) return true;
            if (current.BaseType is { } parent) pending.Push(parent);
            foreach (var implemented in current.InterfaceContexts) pending.Push(implemented);
        }
        return false;
    }
}
