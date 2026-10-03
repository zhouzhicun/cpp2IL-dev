using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Incoming homogeneous floating aggregates occupy one scalar component per FP register. The first register is
/// also the managed parameter's holder, but a scalar use of that register reads its first field, not the struct.
/// Run just after SSA locals are created: version -1 is the incoming value, so later writes are never replaced.
/// </summary>
internal static class HfaParameterRecovery
{
    public static void Run(MethodAnalysisContext method, Arm64CallingConventionResolver convention)
    {
        var graph = method.ControlFlowGraph!;
        // The structural entry is not emitted. Put address definitions on an executable entry edge,
        // including before copies from incoming lanes into a loop-header phi.
        var prelude = new List<Instruction>();
        var parametersOffset = method.IsStatic ? 0 : 1;
        var sharedBody = Arm64FullySharedBody.Find(method);
        for (var p = 0; p < method.Parameters.Count; p++)
        {
            var parameter = method.Parameters[p];
            if (sharedBody != null && Arm64FullySharedBody.VariableSize(sharedBody.Parameters[p].ParameterType)) continue;
            if (Arm64HfaLayout.Get(parameter.ParameterType) is not { } fields || p + parametersOffset >= method.ParameterOperands.Count) continue;
            var operand = method.ParameterOperands[p + parametersOffset];
            long? stackOffset = operand is StackOffset stackArgument ? stackArgument.Offset
                : operand is Register frame ? FrameSlots.OffsetOf(frame) : null;
            var first = -1;
            if (operand is Register register && register.Name.StartsWith("V")) int.TryParse(register.Name[1..], out first);
            if (first < 0 && stackOffset == null) continue;
            var owner = operand is Register firstRegister
                ? method.ParameterLocals.FirstOrDefault(l => l.Register.Number == firstRegister.Number && l.Register.Version == -1) : null;
            if (owner == null)
            {
                // A method may read only g/b/a. This holder still loads the real argument by its metadata name.
                owner = new LocalVariable(parameter.ParameterName, new Register(null, $"HFA_PARAM_{p}"), parameter.ParameterType);
                method.Locals.Add(owner);
                method.ParameterLocals.Add(owner);
            }
            owner.Type = parameter.ParameterType;
            owner.ParameterIndex = p;
            var lanes = new Dictionary<LocalVariable, FieldReference>();
            for (var lane = 0; lane < fields.Count; lane++)
                if (method.Locals.FirstOrDefault(l => l.Register.Version == -1 && (stackOffset is { } at
                    ? FrameSlots.OffsetOf(l) == at + fields[lane].Offset : l.Register.Name == $"V{first + lane}")) is { } incoming)
                    lanes[incoming] = HfaValueRecovery.ReadLeaf(method, owner, parameter.ParameterType, fields[lane], prelude);
            foreach (var instruction in method.ControlFlowGraph!.Instructions)
                for (var i = 0; i < instruction.Operands.Count; i++)
                    if (instruction.Operands[i] is LocalVariable source && !ReferenceEquals(source, instruction.Destination)
                        && lanes.TryGetValue(source, out var component))
                    {
                        // A wide native stack read carries multiple components. Projecting it to one field
                        // discards its other lanes; retain it for aggregate-region recovery instead.
                        if (stackOffset != null && instruction.OpCode == OpCode.Move
                            && (instruction.MemoryAccessSize != (component.Field.FieldType.FullName == "System.Single" ? 4 : 8)
                                || instruction.NativeMemoryAccess is not { Ordered: false } native
                                || native.ByteCount != instruction.MemoryAccessSize)) continue;
                        // Calls already modeled with their managed prototype consume the whole aggregate.
                        // A scalar Math.Min call still consumes the first lane; HfaPack helpers consume lanes too.
                        if (ReferenceEquals(source, owner) && TakesAggregate(instruction, i, parameter.ParameterType))
                            continue;
                        instruction.SetOperand(i, new FieldReference(component.Field, component.Local, component.Offset));
                    }
        }
        if (prelude.Count == 0) return;
        var prologue = new Block { ID = graph.Blocks.Max(b => b.ID) + 1, BlockType = BlockType.Fall,
            Instructions = prelude, Predecessors = [graph.EntryBlock], Successors = [.. graph.EntryBlock.Successors] };
        foreach (var successor in prologue.Successors)
        {
            // Keep predecessor order: phi sources are positionally aligned with this list.
            var index = successor.Predecessors.IndexOf(graph.EntryBlock);
            successor.Predecessors[index] = prologue;
        }
        graph.EntryBlock.Successors = [prologue];
        graph.Blocks.Insert(graph.Blocks.FindIndex(b => b != graph.EntryBlock && b != graph.ExitBlock), prologue);
        method.DominatorInfo = new DominatorInfo(graph);
    }

    private static bool TakesAggregate(Instruction instruction, int operandIndex, TypeAnalysisContext type)
    {
        if (!instruction.IsCall || (instruction.Operands[0] as MethodAnalysisContext ?? instruction.PreResolvedMethod) is not { } callee
            || callee.AppContext.InstructionSet.CallingConventionResolver?.HasRawArgumentLayout(instruction, callee.AppContext) == true)
            return false;
        var firstParameter = (instruction.OpCode == OpCode.Call ? 2 : 1) + (callee.IsStatic ? 0 : 1);
        var index = operandIndex - firstParameter;
        return index >= 0 && index < callee.Parameters.Count && callee.Parameters[index].ParameterType.FullName == type.FullName;
    }
}
