using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// <c>Type.GetType(string)</c> (and the other stack-crawling reflection entry points) go through a codegen helper
/// that takes the target's MethodInfo and the calling method alongside the real arguments:
/// <c>il2cpp_codegen_get_type(fn, name, methodof(Type.GetType), methodof(caller))</c>. The helper is unnamed in the
/// binary, but the MethodInfo argument names the call.
/// </summary>
public static class ReflectionHelperRecovery
{
    public static void Run(MethodAnalysisContext method)
    {
        var definitions = new System.Collections.Generic.Dictionary<LocalVariable, Instruction>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            if (instruction.Destination is LocalVariable defined)
                definitions.TryAdd(defined, instruction);

        RuntimeMethodInfoAnalysisContext? AsMethodInfo(IOperand operand) => operand switch
        {
            RuntimeMethodInfoAnalysisContext direct => direct,
            LocalVariable { Type: RuntimeMethodInfoAnalysisContext typed } => typed,
            LocalVariable local when definitions.TryGetValue(local, out var definition) && definition is { OpCode: OpCode.Move, Operands: [_, RuntimeMethodInfoAnalysisContext loaded] } => loaded,
            _ => null
        };

        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction.OpCode is not (OpCode.Call or OpCode.CallVoid) || instruction.Operands[0] is not Immediate)
                continue;

            var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
            var operands = instruction.Operands;
            for (var i = firstArg + 1; i < operands.Count; i++)
            {
                if (AsMethodInfo(operands[i]) is not { RepresentedMethod: { IsStatic: true, DeclaringType.FullName: "System.Type" or "System.Reflection.Assembly", Name: "GetType" or "Load" } target })
                    continue;
                if (!ReferenceEquals(target, method) && target.Parameters.Count >= 1 && target.Parameters.Count <= 3)
                {
                    // the real arguments sit right before the target's MethodInfo
                    var arguments = operands.Skip(i - target.Parameters.Count).Take(target.Parameters.Count).ToList();
                    if (arguments.Count != target.Parameters.Count || i - target.Parameters.Count < firstArg)
                        break;

                    var rebuilt = new System.Collections.Generic.List<IOperand> { target };
                    if (instruction.OpCode == OpCode.Call)
                        rebuilt.Add(operands[1]);
                    rebuilt.AddRange(arguments);
                    instruction.SetOperands(rebuilt);
                    instruction.CallArgumentLayout = CallArgumentLayout.Signature;
                    Logging.Logger.VerboseNewline($"reflection helper in {method.FullName}: {target.FullName} via codegen helper", "Reflection");
                }
                break;
            }
        }
    }
}
