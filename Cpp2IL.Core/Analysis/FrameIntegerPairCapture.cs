using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Capture a complete integer STP into typed frame storage before SSA can confuse its first lane with the whole value.</summary>
internal static class FrameIntegerPairCapture
{
    public static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver convention) return false;
        return Run(method, convention);
    }

    internal static bool Run(MethodAnalysisContext method, Arm64CallingConventionResolver convention)
    {
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        for (var index = 0; index + 1 < block.Instructions.Count; index++)
        {
            var low = block.Instructions[index]; var high = block.Instructions[index + 1];
            if (low is not { OpCode: OpCode.Move, MemoryAccessSize: 8, Address: not 0, Operands: [Register slot, var left] }
                || high is not { OpCode: OpCode.Move, MemoryAccessSize: 8, Operands: [Register next, var right] }
                || low.Address != high.Address || !IntegerLane(left) || !IntegerLane(right)
                || FrameSlots.OffsetOf(slot) is not { } offset || FrameSlots.OffsetOf(next) != offset + 8) continue;
            var addresses = new Dictionary<string, long>();
            long? Address(IOperand operand) => operand switch
            {
                AddressOf { Target: Register addressed } => FrameSlots.OffsetOf(addressed),
                Register r when addresses.TryGetValue(r.Name, out var value) => value,
                _ => null,
            };
            for (var cursor = index + 2; cursor < block.Instructions.Count; cursor++)
            {
                var instruction = block.Instructions[cursor];
                if (instruction.IsCall)
                {
                    var callee = instruction.Operands[0] as MethodAnalysisContext ?? instruction.PreResolvedMethod;
                    if (callee == null || convention.HasRawArgumentLayout(instruction, method.AppContext)) break;
                    var first = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
                    var types = new List<TypeAnalysisContext>();
                    var invalid = false;
                    for (var argument = first; argument < instruction.Operands.Count; argument++)
                    {
                        if (Address(instruction.Operands[argument]) is not { } address || address < offset || address >= offset + 16) continue;
                        var parameterIndex = argument - first - (callee.IsStatic ? 0 : 1);
                        var type = parameterIndex < 0 ? callee.DeclaringType
                            : parameterIndex < callee.Parameters.Count && callee.Parameters[parameterIndex].ParameterType is ByRefTypeAnalysisContext byref
                                ? byref.ElementType : null;
                        if (address != offset || type == null || IntegerPairArgumentRecovery.Layout(type) == null) { invalid = true; break; }
                        types.Add(type);
                    }
                    if (!invalid && types.Count != 0 && types.All(t => t.FullName == types[0].FullName && ReferenceEquals(t.DeclaringAssembly, types[0].DeclaringAssembly)))
                    {
                        low.OpCode = OpCode.PackIntegerPair;
                        low.SetOperands(slot, types[0], left, right);
                        changed = true;
                    }
                    break; // a call ends this local proof, regardless of whether it supplied a usable signature
                }
                // No intervening memory mutation, raw slot read/write, address escape or control transfer is allowed.
                if (!instruction.IsFallThrough || instruction.OpCode == OpCode.IndirectCall
                    || instruction.Destination is MemoryOperand
                    || instruction.Operands.Any(o => o is Register r && FrameSlots.OffsetOf(r) is { } s && s >= offset && s < offset + 16)) break;
                if (instruction.Operands.Any(o => o is Register frame && FrameSlots.OffsetOf(frame) is { } start
                    && (instruction.MemoryAccessSize == 0 || start < offset + 16 && start + instruction.MemoryAccessSize > offset))) break;
                if (instruction is { OpCode: OpCode.Move, Operands: [Register destination, var source] } && Address(source) is { } copied)
                {
                    if (FrameSlots.OffsetOf(destination) != null) break; // storing an alias escapes this proof
                    addresses[destination.Name] = copied;
                    continue;
                }
                if (instruction.SourcesAndConstants.Any(o => Address(o) is { } a && a >= offset && a < offset + 16)
                    || instruction.Operands.Any(o => o is MemoryOperand { Base: { } b } && Address(b) is { } a && a >= offset && a < offset + 16)) break;
                if (instruction.Destination is Register clobbered) addresses.Remove(clobbered.Name);
            }
        }
        return changed;
    }

    private static bool IntegerLane(IOperand operand) => operand is Immediate
        || operand is Register { Name: var name } && name.StartsWith("X") && int.TryParse(name[1..], out var number) && number is >= 0 and <= 30;
}
