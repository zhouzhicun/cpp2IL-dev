using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Materialize a proved composite array index at the original access, without moving its snapshots.</summary>
internal static class CompositeArrayAccessRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8) return false;
        var detector = new ArrayAddressDetector(method.ControlFlowGraph!, 8);
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if (instruction is not { OpCode: OpCode.Move, NativeMemoryLane: null,
                NativeMemoryAccess: { Ordered: false } native, Operands.Count: 2 }
                || native.ByteCount != instruction.MemoryAccessSize) continue;
            var read = instruction.Operands[0] is LocalVariable;
            var at = read ? 1 : 0;
            if (instruction.Operands[at] is not MemoryOperand memory
                || detector.ProbeComposite(memory, instruction) is not { } proof
                || proof.Array.Type is not SzArrayTypeAnalysisContext arrayType) continue;
            var scalar = ScalarMemoryRecovery.IsScalar(arrayType.ElementType);
            if (scalar)
            {
                if (Utils.TypeSizes.SizeAndAlignment(arrayType.ElementType, 8)?.Size != native.ByteCount
                    || native.ByteCount is not (1 or 2 or 4 or 8) || native.RegisterWidth is not (32 or 64)) continue;
                if (!read && instruction.Operands[1] is not (LocalVariable or FieldReference or Immediate or FloatLiteral or DoubleLiteral)) continue;
                var storedType = instruction.Operands[1] switch
                { LocalVariable l => l.Type, FieldReference f => f.Field.FieldType, _ => null };
                if (!read && storedType != null && !ScalarMemoryRecovery.IsScalar(storedType)) continue;
                if (!read && storedType?.FullName is "System.Single" or "System.Double"
                    && Utils.TypeSizes.SizeAndAlignment(storedType, 8)?.Size != native.ByteCount) continue;
            }
            else if (arrayType.ElementType.IsValueType || native is not
                { ByteCount: 8, RegisterWidth: 64, Signed: false, Floating: false }) continue;
            // Pointer-width loads/stores of a reference element are exact. Other
            // fields and value-type lanes must still pass their own layout proof.
            if (!scalar && (read ? instruction.Operands[0] is not LocalVariable result
                    || result.Type != null && !Inference.ReferenceTypeConstraints.Same(result.Type, arrayType.ElementType)
                : instruction.Operands[1] is not Immediate { Value: 0 }
                    && (instruction.Operands[1] is not LocalVariable source
                        || !Inference.ReferenceTypeConstraints.Same(source.Type, arrayType.ElementType)))) continue;
            var position = block.Instructions.IndexOf(instruction);
            LocalVariable Temp(TypeAnalysisContext type)
            {
                var local = new LocalVariable("compositeIndex" + method.Locals.Count, new(null, "COMPOSITE_INDEX_" + method.Locals.Count), type);
                method.Locals.Add(local); return local;
            }
            void Add(OpCode code, params IOperand[] operands)
                => block.Instructions.Insert(position++, new Instruction(-1, code, operands.ToList()) { Address = instruction.Address });
            IOperand sum = new Immediate(proof.Delta);
            foreach (var (value, factor) in proof.Terms)
            {
                var wide = Temp(value.Type!.FullName is "System.UInt32" or "System.UInt64"
                    ? method.AppContext.SystemTypes.SystemUInt64Type : method.AppContext.SystemTypes.SystemInt64Type);
                Add(OpCode.Convert, wide, wide.Type!, value, value.Type!);
                IOperand term = wide;
                if (factor != 1) { var product = Temp(wide.Type!); Add(OpCode.Multiply, product, wide, new Immediate(factor)); term = product; }
                var total = Temp(wide.Type!); Add(OpCode.Add, total, sum, term); sum = total;
            }
            // ECMA array opcodes accept native int, not an I8 stack value. Keep
            // all high bits on this 64-bit target instead of truncating to Int32.
            var index = Temp(method.AppContext.SystemTypes.SystemIntPtrType);
            Add(OpCode.Convert, index, index.Type!, sum, method.AppContext.SystemTypes.SystemInt64Type);
            var element = new ArrayAccess(proof.Array, index);
            if (scalar)
            {
                // Use the shared transfer emitter for sign/zero extension, FP bits
                // and truncating stores. An exact element address preserves bounds.
                var address = Temp(new ByRefTypeAnalysisContext(arrayType.ElementType));
                Add(OpCode.Move, address, new AddressOf(element));
                instruction.SetOperand(at, new MemoryOperand(address));
                if (!ScalarMemoryRecovery.TryLift(instruction, 8))
                    throw new System.InvalidOperationException("A proved scalar array transfer could not be lowered.");
            }
            else
            {
                instruction.SetOperand(at, element);
                if (read) ((LocalVariable)instruction.Operands[0]).Type = arrayType.ElementType;
            }
            changed = true;
            detector = new ArrayAddressDetector(method.ControlFlowGraph, 8);
        }
        return changed;
    }
}
