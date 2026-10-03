using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>A typed frame region and a scalar write at its base are different values, even at offset zero.</summary>
internal static class FrameScalarStoreRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var context = new MatchContext(method);
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var store in block.Instructions.ToArray())
        {
            if (store is not { OpCode: OpCode.Move, Operands: [LocalVariable { Type: { } type } slot, var source],
                    NativeMemoryAccess: { Ordered: false } native }
                || FrameSlots.OffsetOf(slot) == null || !type.IsValueType || ScalarMemoryRecovery.IsScalar(type)
                || store.MemoryAccessSize != native.ByteCount) continue;
            var path = Arm64HfaLayout.Get(type) is { } hfa
                ? hfa[0].Offset == 0 && TypeSizes.SizeAndAlignment(hfa[0].Type, method.AppContext.Binary.PointerSizeBytes)?.Size == native.ByteCount
                    ? hfa[0].Path.ToList() : null
                : NarrowAggregateFieldAccess.Path(type, native.ByteCount, method.AppContext.Binary.PointerSizeBytes);
            if (path is not { Count: > 0 }) continue;
            var leaf = path[^1].Field.FieldType;
            var sourceType = context.TypeOf(source);
            if (sourceType == null && context.Definition(source) is { OpCode: OpCode.ExtractFloatAggregate,
                    Operands: [_, TypeAnalysisContext aggregate, _, Immediate index] }
                && Arm64HfaLayout.Get(aggregate) is { } layout && index.Value >= 0 && index.Value < layout.Count)
                sourceType = layout[(int)index.Value].Type;
            if (sourceType?.FullName != leaf.FullName && !ExactIntegerLiteral(store, leaf) || !ScalarMemoryRecovery.IsScalar(leaf)
                || native.Floating != (leaf.FullName is "System.Single" or "System.Double")) continue;

            var owner = slot;
            for (var i = 0; i < path.Count; i++)
            {
                var field = path[i]; var reference = new FieldReference(field.Field, owner, (int)field.Offset);
                if (i == path.Count - 1) store.SetOperand(0, reference);
                else
                {
                    owner = new LocalVariable("frameMember", new Register(null, "FRAME_MEMBER_" + method.Locals.Count),
                        new ByRefTypeAnalysisContext(field.Field.FieldType));
                    method.Locals.Add(owner);
                    block.Instructions.Insert(block.Instructions.IndexOf(store), new(-1, OpCode.Move, owner, new AddressOf(reference)));
                }
            }
            changed = true;
        }
        return changed;
    }

    // Constants have no managed type until a use constrains them. Native store
    // width and the exact metadata leaf prove which low bits are written here.
    internal static bool ExactIntegerLiteral(Instruction store, TypeAnalysisContext leaf) =>
        store is { OpCode: OpCode.Move, Operands: [_, Immediate],
            NativeMemoryAccess: { Floating: false, Ordered: false, Signed: false } access }
        && access.RegisterWidth == access.ByteCount * 8 && store.MemoryAccessSize == access.ByteCount
        && (access.ByteCount == 4 && leaf.FullName is "System.Int32" or "System.UInt32"
            || access.ByteCount == 8 && leaf.FullName is "System.Int64" or "System.UInt64");
}
