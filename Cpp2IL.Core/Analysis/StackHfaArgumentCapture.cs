using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Keep every ABI lane of a stacked aggregate alive before SSA can retain only its first slot.</summary>
internal static class StackHfaArgumentCapture
{
    internal static bool Run(MethodAnalysisContext method) => method.AppContext.InstructionSet.CallingConventionResolver is Arm64CallingConventionResolver convention
        && Run(method, convention);

    internal static bool Run(MethodAnalysisContext method, Arm64CallingConventionResolver convention)
    {
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var call in block.Instructions.ToArray())
        {
            if (!call.IsCall || convention.HasRawArgumentLayout(call, method.AppContext)
                || ArgumentSignature(call, method.AppContext, convention) is not { } target) continue;
            var registers = convention.ResolveForManaged(target);
            var first = (call.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
            for (var p = 0; p < target.Parameters.Count && first + p < call.Operands.Count; p++)
            {
                if (registers[p + (target.IsStatic ? 0 : 1)] is not StackOffset
                    || call.Operands[first + p] is not Register slot || FrameSlots.OffsetOf(slot) is not { } start) continue;
                var type = target.Parameters[p].ParameterType;
                var layout = Arm64HfaLayout.Get(type);
                var integerPair = layout == null && TypeSizes.UnboxedSize(type, 8) == 16
                    && IntegerPairArgumentRecovery.Layout(type) != null;
                if (layout == null && !integerPair) continue;
                var spans = integerPair ? new[] { (Offset: 0L, Width: 8), (Offset: 8L, Width: 8) }
                    : layout!.Select(leaf => (leaf.Offset, Width: leaf.Type.FullName == "System.Single" ? 4 : 8)).ToArray();
                var inputs = new List<IOperand>();
                foreach (var leaf in spans)
                {
                    var width = leaf.Width;
                    var offset = start + leaf.Offset;
                    Register? found = null;
                    for (var i = block.Instructions.IndexOf(call) - 1; i >= 0; i--)
                    {
                        var instruction = block.Instructions[i];
                        if (instruction.OpCode is OpCode.Nop or OpCode.PackFloatAggregate or OpCode.PackIntegerPair) continue;
                        if (instruction.OpCode is not (OpCode.Move or OpCode.Convert or OpCode.Add or OpCode.Subtract
                                or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Not or OpCode.Negate
                                or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned)
                            || instruction.Operands.FirstOrDefault() is MemoryOperand or FieldReference or ArrayAccess
                            || instruction.Operands.Any(o => o is AddressOf)) break;
                        if (instruction.Destination is not Register written || FrameSlots.OffsetOf(written) is not { } at) continue;
                        if (instruction.MemoryAccessSize <= 0) break;
                        if (at >= offset + width || offset >= at + instruction.MemoryAccessSize) continue;
                        var exactScalar = instruction.NativeMemoryAccess is { Ordered: false } native && native.ByteCount == width
                            && (!integerPair || !native.Floating && native.RegisterWidth == 64);
                        var exactSlice = integerPair && width == 8
                            && instruction.NativeMemoryLane is { TransferByteCount: 16 or 32, ByteCount: 8, Ordered: false } slice
                            && slice.Offset >= 0 && slice.Offset % 8 == 0 && slice.Offset + 8 <= slice.TransferByteCount;
                        if (at == offset && instruction.MemoryAccessSize == width && instruction.OpCode == OpCode.Move
                            && (exactScalar || exactSlice)) found = written;
                        break;
                    }
                    if (found == null) break;
                    inputs.Add(found);
                }
                if (inputs.Count != spans.Length) continue;
                var value = new Register(null, $"STACK_AGGREGATE_{call.Index}_{p}");
                var pack = new Instruction(-1, integerPair ? OpCode.PackIntegerPair : OpCode.PackFloatAggregate,
                    new List<IOperand> { value, type }.Concat(inputs).ToList())
                    { Address = call.Address, PreserveAggregateLanes = true };
                block.Instructions.Insert(block.Instructions.IndexOf(call), pack);
                call.SetOperand(first + p, value); changed = true;
            }
        }
        return changed;
    }

    // Folded/shared bodies need not identify one managed method to establish their argument layout.
    // Require agreement across every candidate; this supplies only a signature, never a call target.
    private static MethodAnalysisContext? ArgumentSignature(Instruction call, ApplicationAnalysisContext app,
        Arm64CallingConventionResolver convention)
    {
        if ((call.Operands[0] as MethodAnalysisContext ?? call.PreResolvedMethod) is { } known) return known;
        if (call.Operands[0] is not Immediate address || !app.MethodsByAddress.TryGetValue(address.UnsignedValue, out var candidates)
            || candidates.Count == 0) return null;
        var first = candidates[0];
        var argumentBase = call.OpCode == OpCode.Call ? 2 : 1;
        var count = first.Parameters.Count + (first.IsStatic ? 0 : 1);
        if (call.Operands.Count < argumentBase + count || call.Operands.Count > argumentBase + count + 1) return null;
        foreach (var candidate in candidates)
        {
            if (candidate.IsStatic != first.IsStatic || candidate.IsVoid != first.IsVoid
                || candidate.Parameters.Count != first.Parameters.Count
                || convention.ReturnsViaHiddenBuffer(candidate) != convention.ReturnsViaHiddenBuffer(first)
                || convention.ReturnsInRegisterPair(candidate) != convention.ReturnsInRegisterPair(first)
                || convention.ReturnRegister(candidate).Name != convention.ReturnRegister(first).Name) return null;
            for (var p = 0; p < first.Parameters.Count; p++)
            {
                var a = first.Parameters[p].ParameterType; var b = candidate.Parameters[p].ParameterType;
                if (a.FullName != b.FullName || !ReferenceEquals(a.DeclaringAssembly, b.DeclaringAssembly)) return null;
            }
        }
        return first;
    }
}
