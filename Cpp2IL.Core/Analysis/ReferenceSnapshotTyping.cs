using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Correct stale scalar guesses on snapshots of resolved reference fields, only when all uses agree.</summary>
internal static class ReferenceSnapshotTyping
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var context = new MatchContext(method);
        var changed = false;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable snapshot, FieldReference field] }
                || !ReferenceType(field.Field.FieldType) || !ScalarGuess(snapshot.Type)
                || instruction.MemoryAccessSize != 0 && instruction.MemoryAccessSize != method.AppContext.Binary.PointerSizeBytes
                || instruction.NativeMemoryAccess is { } native && native.ByteCount != method.AppContext.Binary.PointerSizeBytes) continue;
            var referenceType = field.Field.FieldType;
            var web = new HashSet<LocalVariable>();
            var pending = new Queue<LocalVariable>(); pending.Enqueue(snapshot);
            var valid = true;
            while (pending.Count != 0 && valid)
            {
                var local = pending.Dequeue();
                if (!web.Add(local)) continue;
                if (context.MultiplyDefined.Contains(local) || method.ParameterLocals.Contains(local)
                    || !ScalarGuess(local.Type) && local.Type?.FullName != referenceType.FullName) { valid = false; break; }
                foreach (var reader in context.DistinctReaders(local))
                {
                    if (reader is { OpCode: OpCode.Move, Operands: [LocalVariable copy, LocalVariable source] } && ReferenceEquals(source, local))
                    { pending.Enqueue(copy); continue; }
                    if (!ReferenceUse(reader, local, method)) { valid = false; break; }
                }
            }
            if (!valid) continue;
            foreach (var local in web)
                if (!ReferenceEquals(local.Type, referenceType)) { local.Type = referenceType; changed = true; }
        }
        return changed;
    }

    private static bool ScalarGuess(TypeAnalysisContext? type) => type == null || type.FullName is
        "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.IntPtr" or "System.UIntPtr" or "System.Boolean" or "System.Object";

    private static bool ReferenceType(TypeAnalysisContext? type) => type is { IsValueType: false }
        and not (GenericParameterTypeAnalysisContext or ByRefTypeAnalysisContext or PointerTypeAnalysisContext
            or RuntimeClassTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext or RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext);

    private static bool ReferenceUse(Instruction instruction, LocalVariable local, MethodAnalysisContext method)
    {
        if (instruction.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual && instruction.Operands.Count == 3)
            return ReferenceEquals(instruction.Operands[1], local) && instruction.Operands[2] is Immediate { Value: 0 }
                || ReferenceEquals(instruction.Operands[2], local) && instruction.Operands[1] is Immediate { Value: 0 };
        if (instruction is { OpCode: OpCode.Return, Operands: [LocalVariable returned] } && ReferenceEquals(returned, local))
            return ReferenceType(method.ReturnType);
        if (instruction.HasSignatureArguments && instruction.Operands[0] is MethodAnalysisContext callee)
        {
            var first = instruction.OpCode == OpCode.Call ? 2 : 1;
            var parameters = first + (callee.IsStatic ? 0 : 1);
            for (var i = first; i < instruction.Operands.Count; i++)
            {
                if (!MatchContext.ReadLocals(new Instruction(-1, OpCode.Return, instruction.Operands[i])).Contains(local)) continue;
                if (!ReferenceEquals(instruction.Operands[i], local)) return false;
                if (!callee.IsStatic && i == first) { if (!ReferenceType(callee.DeclaringType)) return false; }
                else if (i - parameters >= callee.Parameters.Count || !ReferenceType(callee.Parameters[i - parameters].ParameterType)) return false;
            }
            return true;
        }
        if (instruction is { OpCode: OpCode.Move, Operands: [FieldReference target, LocalVariable value] } && ReferenceEquals(value, local))
            return !ReferenceEquals(target.Local, local) && ReferenceType(target.Field.FieldType);
        return false;
    }
}
