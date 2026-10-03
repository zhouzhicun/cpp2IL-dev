using System.Collections.Generic;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Resolve a proved whole access through &local to a storage operation. Storage can be written many
/// times; a read defines a separate value snapshot. Neither operation is an SSA copy of the storage.
/// </summary>
public static class PointerStoreFolding
{
    public static void Run(MethodAnalysisContext method)
    {
        var context = new MatchContext(method);
        var mutable = MutableValueStorage.Collect(context.Cfg);
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        foreach (var instruction in context.Cfg.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands.Count: 2 }) continue;
            var read = instruction.Operands[1] is MemoryOperand;
            if (instruction.Operands[read ? 1 : 0] is not MemoryOperand { Index: null, Scale: 0, Addend: 0 } memory
                || Resolve(memory.Base, instruction, []) is not { } slot) continue;
            var value = instruction.Operands[read ? 0 : 1];
            if (read && value is not LocalVariable) continue;
            var valueType = ValueType(value, instruction);
            var type = slot.Type ?? valueType;
            if (type == null || type.HasAnyGenericParameters() || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                || !type.IsValueType && !ReferenceMemoryRecovery.IsReference(type)
                || valueType != null && !Same(type, valueType)
                || !read && valueType == null && value is not Immediate { Value: 0 }
                || valueType == null && value is not LocalVariable && value is not Immediate { Value: 0 }
                || !WholeAccess(instruction, type, pointerSize)) continue;
            slot.Type = type;
            if (value is LocalVariable local) local.Type ??= type;
            var access = instruction.NativeMemoryAccess;
            var width = instruction.MemoryAccessSize;
            instruction.OpCode = read ? OpCode.ReadLocal : OpCode.WriteLocal;
            instruction.SetOperands(read ? [value, slot] : [slot, value]);
            instruction.NativeMemoryAccess = access;
            instruction.MemoryAccessSize = width;
        }

        LocalVariable? Resolve(IOperand? operand, Instruction use, HashSet<LocalVariable> seen)
        {
            if (operand is AddressOf { Target: LocalVariable slot }) return slot;
            if (operand is not LocalVariable pointer || !seen.Add(pointer) || mutable.Contains(pointer)
                || context.MultiplyDefined.Contains(pointer) || method.ParameterLocals.Contains(pointer)
                || !context.Definitions.TryGetValue(pointer, out var definition) || !context.Dominates(definition, use)) return null;
            if (definition is { OpCode: OpCode.Move, IntegerMoveWidth: 0, MemoryAccessSize: 0, NativeMemoryAccess: null, Operands: [_, AddressOf address] })
                return Resolve(address, definition, seen);
            return definition is { OpCode: OpCode.Move, IntegerMoveWidth: 64, MemoryAccessSize: 0, NativeMemoryAccess: null, Operands: [_, LocalVariable source] }
                ? Resolve(source, definition, seen) : null;
        }
        TypeAnalysisContext? ValueType(IOperand value, Instruction use)
        {
            if (value is FieldReference field) return field.Field.FieldType;
            if (value is StringLiteral) return method.AppContext.SystemTypes.SystemStringType;
            if (value is not LocalVariable local) return null;
            if (local.Type != null) return local.Type;
            // Hidden-buffer call results can reach this pass before ordinary call type propagation.
            return !context.MultiplyDefined.Contains(local) && context.Definitions.TryGetValue(local, out var definition)
                && context.Dominates(definition, use) && definition is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext callee, ..] }
                ? callee.ReturnType : null;
        }
    }

    private static bool Same(TypeAnalysisContext a, TypeAnalysisContext b) => a.FullName == b.FullName && ReferenceEquals(a.DeclaringAssembly, b.DeclaringAssembly);
    private static bool WholeAccess(Instruction instruction, TypeAnalysisContext type, int pointerSize)
    {
        var size = type.IsValueType ? TypeSizes.UnboxedSize(type, pointerSize) : pointerSize;
        if (size <= 0) return false;
        if (instruction.AggregateStoreSize == size && type.IsValueType && instruction.MemoryAccessSize == 0 && instruction.NativeMemoryAccess == null) return true;
        // Native partial, extending, ordered and SIMD transfers retain their byte/ordering semantics.
        // In particular, a W load's zero-extension is not an ordinary signed Int32 local read.
        return instruction.NativeMemoryAccess is { Ordered: false } access && access.ByteCount == size
            && instruction.MemoryAccessSize == size && access.RegisterWidth == size * 8
            && (access.RegisterWidth == 64 || access.Floating)
            && access.Floating == (type.FullName is "System.Single" or "System.Double")
            && (ScalarMemoryRecovery.IsScalar(type) || ReferenceMemoryRecovery.IsReference(type));
    }
}
