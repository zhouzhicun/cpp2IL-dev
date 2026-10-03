using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// A box reads all members of its declared value type, not the scalar occupying the
// first stack slot. Prove each metadata leaf's reaching write before reconstructing it.
internal static class FrameHfaBoxRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8) return false;
        var changed = false;
        foreach (var box in method.ControlFlowGraph!.Instructions.ToArray())
        {
            var first = box.OpCode == OpCode.Box ? 0 : 1;
            if (box.OpCode != OpCode.Box && box is not { OpCode: OpCode.Call,
                    Operands: [StringLiteral { Value: "il2cpp_vm_object_box" or "il2cpp_object_box" }, _, _, _, ..] }) continue;
            var context = new MatchContext(method);
            if (box.Operands.Count < first + 3 || box.Operands[first] is not LocalVariable result
                || UncheckedUnboxRecovery.ClassOf(box.Operands[first + 1], context.Definitions) is not { } type
                || type.HasAnyGenericParameters() || Arm64HfaLayout.Get(type) is not { Count: > 0 } layout
                || Arm64HfaLayout.Size(layout) != TypeSizes.UnboxedSize(type, 8)
                || FrameAddress(box.Operands[first + 2], box, context) is not { } start) continue;
            var width = layout[0].Type.FullName == "System.Single" ? 4 : 8;
            var writes = new List<Instruction>();
            foreach (var leaf in layout)
            {
                var store = context.FrameMemory.ReachingStore(start + leaf.Offset, width, box);
                if (store is not { OpCode: OpCode.Move, Operands: [LocalVariable slot, var source] }
                    || FrameSlots.OffsetOf(slot) != start + leaf.Offset || store.MemoryAccessSize != width
                    || store.NativeMemoryAccess is { } native && (native.ByteCount != width || native.Ordered || native.Signed || native.RegisterWidth < width * 8)
                    || !context.Dominates(store, box) || context.TypeOf(source)?.FullName != leaf.Type.FullName) break;
                writes.Add(store);
            }
            if (writes.Count != layout.Count) continue;
            // Capture at each actual write. Reading a source field again at the box
            // could observe a newer value, even though the stack bytes are unchanged.
            var parts = new List<IOperand>();
            for (var lane = 0; lane < layout.Count; lane++)
            {
                var value = new LocalVariable("boxedLane", new Register(null, "BOX_LANE_" + method.Locals.Count), layout[lane].Type);
                method.Locals.Add(value); parts.Add(value);
                var store = writes[lane];
                context.InsertBefore(store, new Instruction(-1, OpCode.Move, value, store.Operands[1]) { Address = store.Address });
                store.SetOperand(1, value); context.Rewrote(store);
            }
            var whole = new LocalVariable("boxedValue", new Register(null, "BOX_HFA_" + method.Locals.Count), type);
            method.Locals.Add(whole);
            context.InsertBefore(box, new Instruction(-1, OpCode.PackFloatAggregate, [whole, type, ..parts])
                { Address = box.Address, PreserveAggregateLanes = true });
            box.OpCode = OpCode.Box; box.SetOperands(result, type, whole); context.Rewrote(box);
            result.Type = method.AppContext.SystemTypes.SystemObjectType;
            changed = true;
        }
        return changed;
    }

    private static long? FrameAddress(IOperand operand, Instruction use, MatchContext context)
    {
        var seen = new HashSet<LocalVariable>();
        while (operand is LocalVariable local)
        {
            if (!seen.Add(local) || context.MultiplyDefined.Contains(local)
                || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, use)
                || definition is not { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    IntegerMoveWidth: 0 or 64, Operands: [_, var source] }) return null;
            operand = source; use = definition;
        }
        return operand is AddressOf { Target: LocalVariable slot } ? FrameSlots.OffsetOf(slot) : null;
    }
}
