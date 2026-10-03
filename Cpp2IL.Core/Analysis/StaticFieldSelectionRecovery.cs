using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Model;

namespace Cpp2IL.Core.Analysis;

/// <summary>Recover a finite metadata field selection, preserving whether the native operation reads or takes an address.</summary>
internal static class StaticFieldSelectionRecovery
{
    public static bool Run(MethodAnalysisContext method)
    {
        var candidates = method.ControlFlowGraph!.Instructions.Where(i => i is
            { OpCode: OpCode.Move, Operands: [LocalVariable, MemoryOperand
                { Base: LocalVariable { Type: StaticFieldStorageTypeAnalysisContext }, Index: LocalVariable }] }
            || i is { OpCode: OpCode.Add, Operands: [LocalVariable, LocalVariable { Type: StaticFieldStorageTypeAnalysisContext }, LocalVariable] }
            || i is { OpCode: OpCode.Add, Operands: [LocalVariable, LocalVariable, LocalVariable { Type: StaticFieldStorageTypeAnalysisContext }] }).ToArray();
        if (candidates.Length == 0) return false;
        var context = new MatchContext(method);
        var index = MetadataQueryIndex.GetOrCreate(method.AppContext);
        var changed = false;
        foreach (var instruction in candidates)
        {
            var address = instruction.OpCode == OpCode.Add;
            var destination = (LocalVariable)instruction.Operands[0];
            var access = instruction.NativeMemoryAccess;
            MemoryOperand memory;
            if (address)
            {
                // Only complete native pointer arithmetic proves a field address. A W-register
                // sum can wrap/truncate the pointer. Dead addresses must not introduce ldsflda.
                if (instruction.IntegerArithmeticWidth != method.AppContext.Binary.PointerSizeBytes * 8
                    || instruction.FloatingArithmeticWidth != 0 || context.MultiplyDefined.Contains(destination)
                    || !context.Readers.ContainsKey(destination)) continue;
                var left = (LocalVariable)instruction.Operands[1];
                var right = (LocalVariable)instruction.Operands[2];
                memory = left.Type is StaticFieldStorageTypeAnalysisContext ? new(left, right) : new(right, left);
            }
            else
            {
                if (access is not { Ordered: false, ByteCount: 4 or 8 }
                    || access.ByteCount * 8 != access.RegisterWidth || instruction.MemoryAccessSize != access.ByteCount) continue;
                memory = (MemoryOperand)instruction.Operands[1];
            }
            if (memory.Scale is not (0 or 1)) continue;
            var storage = (StaticFieldStorageTypeAnalysisContext)((LocalVariable)memory.Base!).Type!;
            if (!FiniteOffsetProof.TryCollect(context, memory.Index!, instruction, out var values)) continue;
            var fields = new List<(long Index, FieldAnalysisContext Field)>();
            TypeAnalysisContext? fieldType = null;
            foreach (var value in values.Order())
            {
                // Offsets are nonnegative, bounded metadata offsets. This also proves
                // W/X copy truncations have no effect on the selected address.
                var offset = value + memory.Addend;
                if (offset < 0 || offset > int.MaxValue) break;
                var field = storage is ThreadStaticFieldStorageTypeAnalysisContext thread
                    ? thread.FindField(offset) : index.FindFieldAtOffset(storage.OwnerType, offset, true);
                if (field == null || !field.IsStatic || (field.Attributes & System.Reflection.FieldAttributes.Literal) != 0
                    || TypeSizes.SizeAndAlignment(field.FieldType, method.AppContext.Binary.PointerSizeBytes)?.Size is not > 0
                    || !address && (TypeSizes.SizeAndAlignment(field.FieldType, method.AppContext.Binary.PointerSizeBytes)?.Size != access!.ByteCount
                        || field.FieldType.IsValueType && !ScalarMemoryRecovery.IsScalar(field.FieldType)
                        || access.Floating != (field.FieldType.FullName is "System.Single" or "System.Double"))
                    || fieldType != null && !ReferenceTypeConstraints.Same(fieldType, field.FieldType)) break;
                fieldType = field.FieldType;
                fields.Add((value, field));
            }
            if (fields.Count != values.Count || fieldType == null) continue;
            if (address && !StaticFieldAddressUseProof.PreservesField(context, destination, fieldType)) continue;
            instruction.OpCode = address ? OpCode.AddressSelectedStaticField : OpCode.ReadSelectedStaticField;
            var resultType = address ? new ByRefTypeAnalysisContext(fieldType)
                : access!.RegisterWidth == 32 && !access.Floating ? method.AppContext.SystemTypes.SystemUInt32Type : fieldType;
            instruction.SetOperands(destination, memory.Index!, new StaticFieldChoices(resultType, fields));
            destination.Type = resultType;
            changed = true;

        }
        return changed;
    }
}
