using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>A native static storage address may become a managed field reference only while its uses stay in that field.</summary>
internal static class StaticFieldAddressUseProof
{
    internal static bool PreservesField(MatchContext context, LocalVariable address, TypeAnalysisContext fieldType)
    {
        if (TypeSizes.SizeAndAlignment(fieldType, context.Method.AppContext.Binary.PointerSizeBytes)?.Size is not { } size || size <= 0)
            return false;
        var visited = new HashSet<LocalVariable>();
        var pending = new Queue<LocalVariable>(); pending.Enqueue(address);
        var consumed = false;
        while (pending.TryDequeue(out var current))
        {
            if (!visited.Add(current)) continue;
            if (visited.Count > 2048 || context.MultiplyDefined.Contains(current)) return false;
            if (!context.Readers.TryGetValue(current, out var readers)) continue;
            foreach (var instruction in readers)
            {
                if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable source],
                        NativeMemoryAccess: null, MemoryAccessSize: 0, FloatingMoveWidth: 0, SimdMoveWidth: 0,
                        IntegerToFloatBitMoveWidth: 0 } && ReferenceEquals(source, current)
                    && (instruction.IntegerMoveWidth == 0 || instruction.IntegerMoveWidth == context.Method.AppContext.Binary.PointerSizeBytes * 8))
                {
                    pending.Enqueue(copy); continue;
                }
                if (instruction.OpCode == OpCode.Phi && instruction.Destination is LocalVariable joined
                    && instruction.Operands.Skip(1).Any(o => ReferenceEquals(o, current))
                    && !instruction.Operands.Skip(1).Any(o => !ReferenceEquals(o, current) && OperandLocals.Read(o).Contains(current)))
                {
                    pending.Enqueue(joined); continue;
                }
                if (instruction is { OpCode: OpCode.Return, Operands: [var returned] }
                    && ReferenceEquals(returned, current) && SameReference(context.Method.ReturnType))
                {
                    consumed = true; continue;
                }
                if (instruction.IsCall && CallSiteSignature.Read(instruction) is { } signature)
                {
                    var firstArgument = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
                    var valid = true;
                    for (var index = firstArgument; index < instruction.Operands.Count; index++)
                    {
                        if (!OperandLocals.Read(instruction.Operands[index]).Contains(current)) continue;
                        var ordinal = index - firstArgument;
                        var parameter = ordinal - (signature.Method.IsStatic ? 0 : 1);
                        valid &= ReferenceEquals(instruction.Operands[index], current)
                            && (!signature.Method.IsStatic && ordinal == 0
                                ? fieldType.IsValueType && ReferenceTypeConstraints.Same(signature.ReceiverType, fieldType)
                                : parameter >= 0 && parameter < signature.Method.Parameters.Count && SameReference(signature.ParameterType(parameter)));
                    }
                    if (!valid) return false;
                    consumed = true; continue;
                }
                // Taking a field's address does not make neighboring static fields contiguous
                // in the CLR. Never translate a crossing/unknown-width access through ldsflda.
                var memories = instruction.Operands.OfType<MemoryOperand>().ToArray();
                if (instruction.OpCode is OpCode.Move or OpCode.ReadMemory or OpCode.WriteMemory
                    && instruction.NativeMemoryAccess is { } access
                    && memories.Length == 1 && memories[0] is { Index: null, Scale: 0 } memory
                    && ReferenceEquals(memory.Base, current) && memory.Addend >= 0
                    && access.ByteCount > 0 && access.ByteCount <= size && memory.Addend <= size - access.ByteCount
                    && !instruction.Operands.Any(o => ReferenceEquals(o, current)))
                {
                    // A managed reference slot cannot be reconstructed from a partial integer store/load.
                    if (!fieldType.IsValueType && (memory.Addend != 0 || access.ByteCount != size || access.Floating || access.Signed)) return false;
                    consumed = true; continue;
                }
                return false;
            }
        }
        return consumed;

        bool SameReference(TypeAnalysisContext? type) => type is ByRefTypeAnalysisContext byref
            && ReferenceTypeConstraints.Same(byref.ElementType, fieldType);
    }
}
