using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Keep a runtime-assigned SP as an ordinary value until CFG alias analysis and SSA can
/// distinguish its successive definitions. A static frame offset must never stand in for a dynamic SP.</summary>
internal static class Arm64SymbolicStackFlow
{
    internal const string RegisterName = "ARM64_SP";
    internal const string ActiveKey = "Arm64SymbolicStackFlow";
    internal const string EntryAnchorKey = "Arm64SymbolicStackFlow.EntryAnchor";
    private const string GraphKey = "Arm64SymbolicStackFlow.Graph";

    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        if (!cfg.Instructions.Any(i => i.Destination is Register { Name: RegisterName }))
        {
            if (method.GetExtraData<object>(ActiveKey) is true) method.PutExtraData<object>(ActiveKey, false);
            return false;
        }
        if (ReferenceEquals(method.GetExtraData<Graphs.ISILControlFlowGraph>(GraphKey), cfg)) return true;
        method.PutExtraData<object>(ActiveKey, true);
        method.PutExtraData(GraphKey, cfg);
        var sp = new Register(null, RegisterName);
        var initial = new Instruction(-1, OpCode.Move, sp, new AddressOf(new Register(null, "stack_0")))
        { IntegerMoveWidth = 64 };
        // This is a virtual address origin, not a native address-take which may
        // write an incoming stack parameter. Preserve that distinction through SSA.
        method.PutExtraData(EntryAnchorKey, initial);
        cfg.EntryBlock.Instructions.Insert(0, initial);
        var serial = 0;
        var recognized = new List<Instruction>();
        foreach (var block in cfg.Blocks)
        {
            var rewritten = new List<Instruction>(block.Instructions.Count);
            foreach (var instruction in block.Instructions)
            {
                if (instruction.CallArgumentLayout == CallArgumentLayout.NativeRegisters)
                    instruction.NativeStackPointerOffset = null;
                if (instruction is { OpCode: OpCode.ShiftStack, Operands: [Immediate displacement] })
                {
                    // Static prologue/epilogue deltas and pre/post-index writeback update the
                    // same value as register assignments to SP. Keep their native instruction identity.
                    instruction.OpCode = OpCode.Add;
                    instruction.SetOperands(sp, sp, displacement);
                    instruction.IntegerArithmeticWidth = 64;
                    recognized.Add(instruction);
                }
                for (var index = 0; index < instruction.Operands.Count; index++)
                {
                    switch (instruction.Operands[index])
                    {
                        case StackOffset slot:
                            instruction.SetOperand(index, new MemoryOperand(sp, addend: slot.Offset));
                            break;
                        case AddressOf { Target: StackOffset slot }:
                            if (slot.Offset == 0) instruction.SetOperand(index, sp);
                            else
                            {
                                // Evaluate the address before the original operation. In particular,
                                // a destination SP must read the pre-instruction SP for its address operand.
                                var address = new Register(null, "ARM64_STACK_ADDRESS_" + serial++);
                                rewritten.Add(new Instruction(-1, OpCode.Add, address, sp, new Immediate(slot.Offset))
                                    { Address = instruction.Address, IntegerArithmeticWidth = 64 });
                                instruction.SetOperand(index, address);
                            }
                            break;
                    }
                }
                rewritten.Add(instruction);
            }
            block.Instructions = rewritten;
        }
        // One recognition record avoids re-hashing the whole graph for each stack adjustment.
        if (recognized.Count > 0)
            recognized[0].EvidenceArchive?.RecordRecognition("Arm64SymbolicStack", recognized, initial, cfg);
        return true;
    }
}
