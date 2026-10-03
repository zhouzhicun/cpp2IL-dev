using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Preserve aggregate lanes before resolving a raw call discards its extra ABI argument slots.</summary>
internal static class RawHfaArgumentRecovery
{
    public static void Remap(MethodAnalysisContext caller, Instruction call, MethodAnalysisContext callee)
    {
        var convention = callee.AppContext.InstructionSet.CallingConventionResolver;
        if (convention?.CanRemapRawArguments(call, callee, caller.ParameterLocals) != true) return;
        var replacements = convention is Arm64CallingConventionResolver pairConvention
            ? IntegerPairArgumentRecovery.Prepare(caller, call, callee, pairConvention)
            : new Dictionary<int, IOperand>();
        if (convention is Arm64CallingConventionResolver arm64
            && convention.HasRawArgumentLayout(call, callee.AppContext, caller.ParameterLocals)
            && Arm64RawArgumentMap.Read(call, callee, arm64, caller.ParameterLocals) is { } argumentMap
            && callee.Parameters.Any(p => arm64.HfaLanes(p) >= 1))
        {
            var context = new MatchContext(caller) { Current = call };
            var argumentBase = call.OpCode == OpCode.CallVoid ? 1 : 2;
            var thisOffset = callee.IsStatic ? 0 : 1;
            for (var p = 0; p < callee.Parameters.Count; p++)
            {
                var parameter = callee.Parameters[p];
                var count = arm64.HfaLanes(parameter);
                if (count < 1) continue;
                var inputs = argumentMap.Arguments[p + thisOffset];
                if (inputs.Length != count) continue;
                var lanes = inputs.Select(i =>
                    LaneAlgebra.Lane(i, 0, context, call) as MemberLane).ToArray();
                if (LaneAlgebra.FloatComponents(parameter.ParameterType) == count && lanes[0] is { ByteOffset: 0 } head && head.StructType.FullName == parameter.ParameterType.FullName
                    && !lanes.Where((lane, i) => lane == null || lane.ByteOffset != i * 4
                        || !LaneAlgebra.SameOwner(lane.Owner, head.Owner, context)).Any())
                    replacements[argumentBase + thisOffset + p] = head.Owner;
                else
                {
                    var value = new LocalVariable("hfaArgument", new Register(null, $"HFA_RAW_{caller.Locals.Count}"), parameter.ParameterType);
                    caller.Locals.Add(value);
                    var pack = new Instruction(-1, OpCode.PackFloatAggregate,
                        new List<IOperand> { value, parameter.ParameterType }.Concat(inputs).ToList());
                    var block = context.HomeBlock[call]; var updated = block.Instructions.ToList();
                    updated.Insert(updated.IndexOf(call), pack); block.Instructions = updated;
                    replacements[argumentBase + thisOffset + p] = value;
                }
            }
        }
        convention.RemapRawArguments(call, callee, caller.ParameterLocals);
        foreach (var replacement in replacements)
            call.SetOperand(replacement.Key, replacement.Value);
    }
}
