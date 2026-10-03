using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Integer-bank transfers of floating fields preserve representations, not numeric conversions.</summary>
internal static class NativeFieldBitTransferRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        MatchContext? context = null;
        HashSet<LocalVariable>? mutable = null;
        var changed = false;
        var pointerSize = method.AppContext.Binary.PointerSizeBytes;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction is not { OpCode: OpCode.Move, NativeMemoryAccess: { Floating: false, Ordered: false, Signed: false } native,
                    Operands.Count: 2 } || native.ByteCount is not (4 or 8) || native.RegisterWidth != native.ByteCount * 8
                || instruction.MemoryAccessSize != native.ByteCount) continue;
            var read = instruction.Operands[1] is FieldReference && instruction.Operands[0] is LocalVariable;
            if (instruction.Operands[read ? 1 : 0] is not FieldReference field
                || field.Local?.Type is PointerTypeAnalysisContext
                || field.Local?.Type is ByRefTypeAnalysisContext { ElementType.IsValueType: false }) continue;
            var floating = native.ByteCount == 4 ? method.AppContext.SystemTypes.SystemSingleType : method.AppContext.SystemTypes.SystemDoubleType;
            var signed = native.ByteCount == 4 ? method.AppContext.SystemTypes.SystemInt32Type : method.AppContext.SystemTypes.SystemInt64Type;
            var unsigned = native.ByteCount == 4 ? method.AppContext.SystemTypes.SystemUInt32Type : method.AppContext.SystemTypes.SystemUInt64Type;
            var path = field.Field.FieldType.FullName == floating.FullName ? []
                : NarrowAggregateFieldAccess.Path(field.Field.FieldType, native.ByteCount, pointerSize);
            if (path == null || path.Count > 0 && path[^1].Field.FieldType.FullName != floating.FullName) continue;
            var source = instruction.Operands[1];
            TypeAnalysisContext? sourceType = null;
            if (read)
            {
                var result = (LocalVariable)instruction.Operands[0];
                context ??= new MatchContext(method);
                mutable ??= MutableValueStorage.Collect(method.ControlFlowGraph);
                if (method.ParameterLocals.Contains(result) || context.MultiplyDefined.Contains(result)
                    || mutable.Contains(result) || FrameSlots.OffsetOf(result) != null) continue;
            }
            else
            {
                sourceType = source is LocalVariable local ? local.Type : source is Immediate ? signed : null;
                if (sourceType == null || sourceType.FullName != signed.FullName && sourceType.FullName != unsigned.FullName) continue;
            }
            var replacements = new List<Instruction>();
            var locals = new List<LocalVariable>();
            var names = method.Locals.Select(l => l.Name).Concat(method.Parameters.Select(p => p.ParameterName)).ToHashSet();
            LocalVariable Temp(TypeAnalysisContext type)
            {
                var index = method.Locals.Count + locals.Count; string name;
                do name = "NATIVE_FIELD_BITS_" + index++; while (!names.Add(name));
                var local = new LocalVariable(name, new Register(null, name), type); locals.Add(local); return local;
            }
            Instruction Add(OpCode code, params List<IOperand> operands)
            {
                var added = new Instruction(-1, code, operands) { Address = instruction.Address };
                replacements.Add(added); return added;
            }
            foreach (var part in path)
            {
                var address = Temp(new ByRefTypeAnalysisContext(field.Field.FieldType));
                Add(OpCode.Move, address, new AddressOf(field));
                field = new FieldReference(part.Field, address, (int)part.Offset);
            }
            if (read)
            {
                var bits = Temp(signed);
                var load = Add(OpCode.BitCast, bits, signed, field, floating);
                load.MemoryAccessSize = native.ByteCount; load.NativeMemoryAccess = native;
                // A W load zero-extends into X. Keep the unsigned register value even when the
                // managed leaf is a float with its sign bit set.
                var result = (LocalVariable)instruction.Operands[0];
                Add(OpCode.Convert, result, unsigned, bits, signed);
                IntegerResultRetyping.Set(result, unsigned, context!, propagate: false);
            }
            else
            {
                IOperand bits;
                if (source is Immediate immediate)
                    bits = new Immediate(native.ByteCount == 4 ? unchecked((int)immediate.Value) : immediate.Value);
                else
                {
                    bits = Temp(signed); Add(OpCode.Convert, bits, signed, source, sourceType!);
                }
                var value = Temp(floating); Add(OpCode.BitCast, value, floating, bits, signed);
                var store = Add(OpCode.Move, field, value);
                store.MemoryAccessSize = native.ByteCount; store.NativeMemoryAccess = native;
            }
            method.Locals.AddRange(locals);
            var index = block.Instructions.IndexOf(instruction);
            block.Instructions.RemoveAt(index); block.Instructions.InsertRange(index, replacements);
            foreach (var branch in method.ControlFlowGraph.Instructions.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump))
                if (ReferenceEquals(branch.Operands[0], instruction)) branch.SetOperand(0, replacements[0]);
            changed = true;
        }
        return changed;
    }
}
