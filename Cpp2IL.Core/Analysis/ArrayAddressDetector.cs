using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Read-only, method-scoped address probe. Consumers decide whether the proved region is
// a field, a whole value, or a lane of an aggregate; this class never rewrites the CFG.
internal sealed class ArrayAddressDetector(ISILControlFlowGraph cfg, int pointerSize)
{
    private readonly StructFieldIndexNormalizer _indices = new(cfg);

    internal sealed record Evidence(LocalVariable Array, TypeAnalysisContext ElementType,
        IOperand Index, long ElementDelta, long FieldOffset, long ElementSize,
        bool ExpandedByteIndex, Instruction Access, MemoryOperand Original);

    internal bool CanReuseHoistedBase(LocalVariable pointer, Instruction access)
        => _indices.CanReuseHoistedBase(pointer, access);

    internal MemoryOperand? ResolveBase(MemoryOperand memory, Instruction access)
        => _indices.ResolveArrayBase(memory, access, pointerSize);

    internal (LocalVariable Array, System.Collections.Generic.List<(LocalVariable Value, long Factor)> Terms, long Delta)?
        ProbeComposite(MemoryOperand memory, Instruction access) => _indices.Composite(memory, access, pointerSize);

    internal Evidence? Probe(MemoryOperand memory, Instruction access)
    {
        var original = memory;
        if (memory.Base is not LocalVariable { Type: SzArrayTypeAnalysisContext })
        {
            if (ResolveBase(memory, access) is not { } resolved) return null;
            memory = resolved;
        }
        if (memory.Base is not LocalVariable { Type: SzArrayTypeAnalysisContext arrayType } array) return null;
        var size = TypeSizes.UnboxedSize(arrayType.ElementType, pointerSize);
        // Reference elements occupy one pointer, independent of their object's instance size.
        if (!arrayType.ElementType.IsValueType) size = pointerSize;
        if (size <= 0) return null;
        var expanded = memory.Index != null && memory.Scale != size;
        if (expanded)
        {
            if (_indices.Normalize(memory, access, size, pointerSize) is not { } normalized) return null;
            memory = normalized;
        }
        var offset = memory.Addend - 4L * pointerSize;
        if (offset < 0) return null;
        if (memory.Index == null && memory.Scale == 0)
            return new(array, arrayType.ElementType, new Immediate(offset / size), 0,
                offset % size, size, expanded, access, original);
        if (memory.Index is not LocalVariable index || memory.Scale != size) return null;
        return new(array, arrayType.ElementType, index, offset / size, offset % size,
            size, expanded, access, original);
    }

    internal static bool IsWholeValueRead(Evidence evidence, int operandIndex)
        => operandIndex == 1 && evidence.FieldOffset == 0 && !evidence.ElementType.HasAnyGenericParameters()
           && evidence.Access is { OpCode: OpCode.Move, Operands: [LocalVariable result, _],
               NativeMemoryAccess: { Ordered: false, Signed: false } native }
           && evidence.Access.MemoryAccessSize == evidence.ElementSize
           && native.ByteCount == evidence.ElementSize && native.RegisterWidth == evidence.ElementSize * 8
           && (result.Type == null || Inference.ReferenceTypeConstraints.Same(result.Type, evidence.ElementType));
}
