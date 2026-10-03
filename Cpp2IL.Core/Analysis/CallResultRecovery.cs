using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Resolve return-register definitions captured before SSA, when an indirect callee's signature becomes known.</summary>
internal static class CallResultRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var changed = false;
        foreach (var read in method.ControlFlowGraph!.Instructions)
        {
            if (read is not { OpCode: OpCode.ReadCallResult, Operands: [LocalVariable lane, Instruction call, Immediate index] }
                || call is not { OpCode: OpCode.Call, Operands: [MethodAnalysisContext callee, LocalVariable result, ..] }
                || callee.IsVoid || index.Value is < 0 or > 3
                || read.NativeMemoryLane is { Offset: not 0 }) continue;
            var alias = read.NativeMemoryLane;
            if (Arm64HfaLayout.Get(callee.ReturnType) is { } layout && index.Value < layout.Count)
            {
                result.Type = callee.ReturnType;
                lane.Type = layout[(int)index.Value].Type;
                read.OpCode = OpCode.ExtractFloatAggregate;
                read.SetOperands(lane, callee.ReturnType, result, index);
                if (alias != null) read.NativeMemoryLane = alias with { ByteCount = lane.Type.FullName == "System.Single" ? 4 : 8 };
                changed = true;
            }
            else if (index.Value == 0 && BaseCallingConventionResolver.IsFloatingPoint(callee.ReturnType))
            {
                result.Type = lane.Type = callee.ReturnType;
                read.OpCode = OpCode.Move; read.SetOperands(lane, result);
                if (alias != null) read.NativeMemoryLane = alias with { ByteCount = lane.Type.FullName == "System.Single" ? 4 : 8 };
                changed = true;
            }
        }
        return changed;
    }
}
