using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Boxing reads the frame at call time, not the SSA version current when its address was computed.</summary>
internal static class FrameBoxValueCapture
{
    public static bool Run(MethodAnalysisContext method)
    {
        var addresses = method.AppContext.GetOrCreateKeyFunctionAddresses();
        return Run(method, target => addresses.CanonicalAddress(target) is var canonical
            && canonical != 0 && canonical == addresses.il2cpp_vm_object_box);
    }

    internal static bool Run(MethodAnalysisContext method, System.Func<ulong, bool> isBox)
    {
        var nonClobbering = method.GetExtraData<HashSet<Instruction>>(FramePointerDereference.NonClobberingTakesKey) ?? [];
        var frameArguments = method.GetExtraData<Dictionary<Instruction, long>>(FramePointerDereference.CallFrameValueArgumentKey);
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        {
            var held = new Dictionary<string, Register>();
            foreach (var instruction in block.Instructions)
            {
                if (instruction.IsCall)
                {
                    var valueIndex = instruction.OpCode == OpCode.Call ? 3 : 2;
                    if (instruction.Operands.Count > valueIndex && instruction.Operands[0] is Immediate target && isBox(target.UnsignedValue))
                    {
                        if (instruction.Operands[valueIndex] is Register { Name: "X1" } && frameArguments != null
                            && frameArguments.TryGetValue(instruction, out var offset))
                        {
                            instruction.SetOperand(valueIndex, new AddressOf(new Register(null, offset < 0 ? $"stack_-{-offset:X}" : $"stack_{offset:X}")));
                            changed = true;
                        }
                        else if (instruction.Operands[valueIndex] is Register pointer && held.TryGetValue(pointer.Name, out var boxedSlot))
                        {
                            instruction.SetOperand(valueIndex, new AddressOf(boxedSlot));
                            changed = true;
                        }
                        if (instruction.Operands[valueIndex] is AddressOf) nonClobbering.Add(instruction);
                    }
                    held.Clear();
                    continue;
                }
                if (instruction.OpCode == OpCode.IndirectCall) { held.Clear(); continue; }
                if (instruction.Destination is not Register destination) continue;
                if (instruction is { OpCode: OpCode.Move, Operands: [_, AddressOf { Target: Register slot }] }
                    && slot.Name.StartsWith("stack_", System.StringComparison.Ordinal)) held[destination.Name] = slot;
                else if (instruction is { OpCode: OpCode.Move, Operands: [_, Register source] } && held.TryGetValue(source.Name, out var copied)) held[destination.Name] = copied;
                else held.Remove(destination.Name);
            }
        }
        method.PutExtraData(FramePointerDereference.NonClobberingTakesKey, nonClobbering);
        return changed;
    }
}
