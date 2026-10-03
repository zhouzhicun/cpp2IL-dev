using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

internal static class ArrayAlignedOffsetRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8) return false;
        var context = new MatchContext(method);
        var addresses = new ArrayAddressDetector(context.Cfg, 8);
        var changed = false;
        foreach (var instruction in context.Cfg.Instructions.ToArray())
        {
            if (instruction.OpCode != OpCode.Move || instruction.NativeMemoryAccess is not { Ordered: false } native
                || instruction.MemoryAccessSize != native.ByteCount || native.ByteCount <= 0) continue;
            for (var operand = 0; operand < instruction.Operands.Count; operand++)
            {
                if (instruction.Operands[operand] is not MemoryOperand original) continue;
                // Existing affine evidence retains the original checked index and
                // is needed by packed-field writers. Do not replace it with a quotient.
                if (addresses.Probe(original, instruction) != null) continue;
                var resolved = original.Base is LocalVariable { Type: SzArrayTypeAnalysisContext } ? original : addresses.ResolveBase(original, instruction);
                if (resolved is not MemoryOperand { Base: LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array, Index: LocalVariable index } memory) continue;
                var size = arrayType.ElementType.IsValueType ? TypeSizes.UnboxedSize(arrayType.ElementType, 8) : 8;
                var scale = System.Math.Max(1, memory.Scale);
                if (arrayType.ElementType.HasAnyGenericParameters() || size is <= 1 or > 4096 || (size & (size - 1)) != 0
                    || scale >= size || (scale & (scale - 1)) != 0 || memory.Addend < 32
                    || native.ByteCount > size - (memory.Addend - 32) % size) continue;
                var shift = 0; for (var factor = size / scale; factor > 1; factor >>= 1) shift++;
                var proof = new NativeOffsetAlignmentDetector(context);
                // Static scaled expressions belong to the affine/field pipeline.
                // This pass supplies the missing loop-recurrence proof only.
                if (!proof.Prove(index, shift, instruction) || !proof.HasLoopProof) continue;
                foreach (var wide in proof.WideValues) wide.Type = method.AppContext.SystemTypes.SystemUInt64Type;
                IOperand source = index;
                // A W producer contains a zero-extended word in an X address operand.
                if (index.Type?.FullName is "System.Int32" or "System.UInt32")
                {
                    var word = Local(method.AppContext.SystemTypes.SystemUInt32Type);
                    context.InsertBefore(instruction, new(-1, OpCode.Convert, word, word.Type!, source) { Address = instruction.Address }); source = word;
                }
                var bits = Local(method.AppContext.SystemTypes.SystemUInt64Type);
                context.InsertBefore(instruction, new(-1, OpCode.Convert, bits, bits.Type!, source) { Address = instruction.Address });
                var elementIndex = Local(method.AppContext.SystemTypes.SystemInt64Type);
                context.InsertBefore(instruction, new(-1, OpCode.ShiftRight, elementIndex, bits, new Immediate(shift))
                    { Address = instruction.Address, IntegerShiftWidth = 64 });
                instruction.SetOperand(operand, new MemoryOperand(array, elementIndex, memory.Addend, (int)size));
                context.Rewrote(instruction); changed = true;
            }
        }
        return changed;

        LocalVariable Local(TypeAnalysisContext type)
        {
            var result = new LocalVariable("alignedIndex" + method.Locals.Count, new(null, "ALIGNED_INDEX_" + method.Locals.Count), type);
            method.Locals.Add(result); return result;
        }
    }
}
