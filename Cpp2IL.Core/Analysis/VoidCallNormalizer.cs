using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// A call lifted with a return-value register whose callee turns out to return void has no result: the register
/// write is dropped and the instruction becomes a CallVoid, so no phantom local is declared for it. A void call
/// whose "result" the code does read is left alone and logged (source "VoidCall"): under the ABI that read is of a
/// clobbered register, which means the callee was mis-resolved (a void overload, a shared body).
/// </summary>
public static class VoidCallNormalizer
{
    public static bool Run(MethodAnalysisContext method)
    {
        // reads through a phi alone are register merges of a clobbered value, not uses of a result
        var read = Inference.InferenceContext.Build(method).ReadByNonPhi;

        var changed = false;
        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Call, Operands: [MethodAnalysisContext callee, LocalVariable result, ..] } || !callee.IsVoid)
                continue;

            if (read.Contains(result))
            {
                Logging.Logger.VerboseNewline($"void call result read in {method.DeclaringType?.Name}::{method.Name}: {callee.DeclaringType?.Name}::{callee.Name}", "VoidCall");
                continue;
            }

            instruction.OpCode = OpCode.CallVoid;
            instruction.RemoveOperandAt(1);
            changed = true;
        }

        return changed;
    }
}
