using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Read the proved scalar leaf of an addressed frame aggregate without copying its whole value.</summary>
internal static class FrameScalarLoadRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var changed = false;
        var types = method.AppContext.SystemTypes;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var load in block.Instructions.ToArray())
        {
            if (load is not { OpCode: OpCode.Move, Operands: [LocalVariable result, LocalVariable { Type: { } type } slot],
                    NativeMemoryAccess: { Ordered: false } native, NativeMemoryLane: null }
                || ReferenceEquals(result, slot) || FrameSlots.OffsetOf(slot) == null
                || FrameSlots.OffsetOf(result) != null || load.MemoryAccessSize != native.ByteCount
                || native.ByteCount is not (1 or 2 or 4 or 8) || native.RegisterWidth is not (32 or 64)
                || native.ByteCount * 8 > native.RegisterWidth
                || NarrowAggregateFieldAccess.Path(type, native.ByteCount, method.AppContext.Binary.PointerSizeBytes) is not { Count: > 0 } path)
                continue;
            // An exactly covered managed wrapper is itself a complete field value.
            // Keep that field (e.g. an integral identifier struct) instead of erasing
            // its type by descending all the way to its implementation scalar.
            var aggregateLeaf = false;
            if (!native.Floating && !native.Signed && native.ByteCount is 4 or 8 && native.RegisterWidth == native.ByteCount * 8)
            {
                var carrier = native.ByteCount == 4 ? types.SystemUInt32Type : types.SystemUInt64Type;
                var whole = path.FindIndex(p => Utils.TypeSizes.UnboxedSize(p.Field.FieldType, method.AppContext.Binary.PointerSizeBytes) == native.ByteCount
                    && PackedStructValueEmission.Layout(p.Field.FieldType, carrier, false) != null);
                if (whole >= 0) { path = path.Take(whole + 1).ToList(); aggregateLeaf = true; }
            }
            var leaf = path[^1].Field.FieldType;
            if (!aggregateLeaf && (!ScalarMemoryRecovery.IsScalar(leaf) || leaf.IsEnumType)
                || native.Floating != (leaf.FullName is "System.Single" or "System.Double")
                || native.Floating && native.RegisterWidth != native.ByteCount * 8)
                continue;

            var owner = slot;
            FieldReference field = null!;
            foreach (var part in path)
            {
                if (field != null)
                {
                    owner = new LocalVariable("frameReadOwner", new Register(null, "FRAME_READ_OWNER_" + method.Locals.Count),
                        new ByRefTypeAnalysisContext(field.Field.FieldType));
                    method.Locals.Add(owner);
                    block.Instructions.Insert(block.Instructions.IndexOf(load),
                        new(-1, OpCode.Move, owner, new AddressOf(field)) { Address = load.Address });
                }
                field = new(part.Field, owner, (int)part.Offset);
            }
            if (native.Floating || aggregateLeaf)
            {
                result.Type = leaf;
                load.SetOperand(1, field);
            }
            else
            {
                // First interpret the exact loaded bits, then extend to the destination
                // register. Even LDRSB W defines a zero-extended physical X register.
                var bitsType = (native.ByteCount, native.Signed) switch
                {
                    (1, true) => types.SystemSByteType, (1, false) => types.SystemByteType,
                    (2, true) => types.SystemInt16Type, (2, false) => types.SystemUInt16Type,
                    (4, true) => types.SystemInt32Type, (4, false) => types.SystemUInt32Type,
                    (_, true) => types.SystemInt64Type, _ => types.SystemUInt64Type
                };
                var bits = new LocalVariable("frameReadBits", new Register(null, "FRAME_READ_BITS_" + method.Locals.Count), bitsType);
                method.Locals.Add(bits);
                block.Instructions.Insert(block.Instructions.IndexOf(load),
                    new(-1, OpCode.Convert, bits, bitsType, field, leaf) { Address = load.Address });
                result.Type = native.RegisterWidth == 32 ? types.SystemUInt32Type
                    : native.Signed ? types.SystemInt64Type : types.SystemUInt64Type;
                load.OpCode = OpCode.Convert;
                load.SetOperands([result, result.Type, bits, bitsType]);
                load.MemoryAccessSize = 0; load.NativeMemoryAccess = null;
            }
            changed = true;
        }
        return changed;
    }
}
