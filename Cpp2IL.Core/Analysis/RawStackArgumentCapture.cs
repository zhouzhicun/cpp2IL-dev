using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Preserve proven outgoing stack bytes before unknown-call stores become dead in SSA.</summary>
internal static class RawStackArgumentCapture
{
    private sealed record Cell(Register Slot, NativeMemoryAccess Access);

    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver
            || method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian) return false;
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var call in block.Instructions.ToArray())
        {
            if (call.CallArgumentLayout != CallArgumentLayout.NativeRegisters || call.NativeStackArguments.Count != 0
                || call.NativeStackPointerOffset is not { } sp
                || call.Operands.Count != (call.OpCode == OpCode.CallVoid ? 1 : 2) + 16) continue;
            var budget = 256;
            var cells = Scan(block, block.Instructions.IndexOf(call), sp, [], ref budget);
            // AAPCS64 starts the stack argument area at the call's SP. Without the first cell, no complete
            // spilled signature can be proved. Higher local/context stores alone are not outgoing arguments:
            // making their addresses callee-visible would also introduce false escapes before SSA.
            if (!cells.ContainsKey(sp)) continue;
            var captures = new List<Instruction>(); var arguments = new List<NativeStackArgument>(); var operands = new List<IOperand>();
            foreach (var (offset, cell) in cells.OrderBy(p => p.Key))
            {
                var value = new Register(null, $"CALL_STACK_{call.Index}_{arguments.Count}");
                captures.Add(new Instruction(-1, OpCode.Move, value, cell.Slot)
                    { Address = call.Address, MemoryAccessSize = cell.Access.ByteCount, NativeMemoryAccess = cell.Access });
                arguments.Add(new(offset - sp, cell.Access.ByteCount, cell.Access.RegisterWidth, cell.Access.Floating));
                operands.Add(value);
            }
            block.Instructions.InsertRange(block.Instructions.IndexOf(call), captures);
            call.NativeStackArguments = arguments.ToArray(); call.AddOperands(operands); changed = true;
        }
        return changed;
    }

    private static Dictionary<long, Cell> Scan(Block block, int before, int sp, HashSet<Block> visiting, ref int budget)
    {
        var result = new Dictionary<long, Cell>();
        if (--budget < 0 || !visiting.Add(block)) return result;
        var overwritten = new List<(long Offset, int Width)>(); var reachPredecessors = true;
        for (var i = before - 1; i >= 0; i--)
        {
            var instruction = block.Instructions[i];
            if (instruction.OpCode == OpCode.Nop) continue;
            if (instruction.Destination is Register destination && FrameSlots.OffsetOf(destination) is { } offset)
            {
                var width = instruction.MemoryAccessSize;
                if (width <= 0) { reachPredecessors = false; break; }
                if (!overwritten.Any(p => Overlap(offset, width, p.Offset, p.Width)) && offset >= sp
                    && instruction is { OpCode: OpCode.Move, NativeMemoryAccess: { Ordered: false } native }
                    && native.ByteCount == width && width is 1 or 2 or 4 or 8
                    && native.RegisterWidth == (width <= 4 ? 32 : 64))
                    result[offset] = new(destination, native);
                overwritten.Add((offset, width));
                continue;
            }
            if (!Transparent(instruction)) { reachPredecessors = false; break; }
        }
        if (reachPredecessors && block.Predecessors.Count != 0)
        {
            Dictionary<long, Cell>? common = null;
            foreach (var predecessor in block.Predecessors)
            {
                var incoming = Scan(predecessor, predecessor.Instructions.Count, sp, visiting, ref budget);
                if (common == null) common = incoming;
                else foreach (var key in common.Keys.ToArray())
                    if (!incoming.TryGetValue(key, out var cell) || cell.Access != common[key].Access) common.Remove(key);
            }
            if (common != null)
                foreach (var (offset, cell) in common)
                    if (!overwritten.Any(p => Overlap(offset, cell.Access.ByteCount, p.Offset, p.Width))) result[offset] = cell;
        }
        visiting.Remove(block); return result;
    }

    private static bool Overlap(long a, int widthA, long b, int widthB) => a < b + widthB && b < a + widthA;
    private static bool Transparent(Instruction instruction) => instruction.NativeMemoryAccess is not { Ordered: true }
        && !instruction.Operands.Any(o => o is AddressOf)
        && instruction.Operands.FirstOrDefault() is not (MemoryOperand or FieldReference or ArrayAccess)
        && instruction.OpCode is OpCode.Move or OpCode.Convert or OpCode.Add or OpCode.Subtract or OpCode.Multiply
            or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not or OpCode.Negate or OpCode.ShiftLeft or OpCode.ShiftRight
            or OpCode.ShiftRightUnsigned or OpCode.CheckEqual or OpCode.CheckNotEqual or OpCode.CheckLess or OpCode.CheckGreater
            or OpCode.CheckLessUnsigned or OpCode.CheckGreaterUnsigned or OpCode.CheckLessOrEqual or OpCode.CheckGreaterOrEqual
            or OpCode.CheckLessOrEqualUnsigned or OpCode.CheckGreaterOrEqualUnsigned or OpCode.Jump or OpCode.ConditionalJump;
}
