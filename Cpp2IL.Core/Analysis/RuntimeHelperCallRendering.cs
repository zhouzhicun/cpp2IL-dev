using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Runtime functions the recovery knows by name but cannot express as managed operations (the catch filter's
/// <c>il2cpp_class_is_assignable_from</c>, an interface lookup left behind by exception-handling control flow, ...)
/// are rendered as calls to injected <c>Cpp2ILHelpers</c> methods of the same name and arity, so the output states
/// what the native code does instead of noting a failure. Runs last, once every real recovery has had its chance.
/// </summary>
public static class RuntimeHelperCallRendering
{
    // name -> arity; only functions with well-defined semantics whose arguments are meaningful to a reader
    private static readonly Dictionary<string, int> Renderable = new()
    {
        ["il2cpp_class_is_assignable_from"] = 2,
        ["il2cpp_codegen_get_interface_invoke_data"] = 3,
        ["il2cpp_codegen_get_generic_virtual_method"] = 3,
        ["il2cpp_codegen_get_type"] = 4,
        ["__cxa_begin_catch"] = 1,
        ["__cxa_end_catch"] = 0,
        ["__cxa_rethrow"] = 0,
        ["il2cpp_codegen_get_thread_static_data"] = 1,
    };

    public static IEnumerable<(string Name, int Arity)> Helpers => Renderable.Select(kv => (kv.Key, kv.Value));

    public static void Run(MethodAnalysisContext method)
    {
        var appContext = method.AppContext;
        var helpersType = method.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName);
        if (helpersType == null)
            return;

        var symbols = Arm64SymbolTable.GetOrCreate(appContext);
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall || instruction.Operands[0] is not Immediate target || symbols.TryGetName(target.UnsignedValue) is not { } name)
                continue;

            var bare = name;
            foreach (var prefix in new[] { "thunk(", "wrapper(" })
                if (bare.StartsWith(prefix, System.StringComparison.Ordinal) && bare.EndsWith(')'))
                    bare = bare[prefix.Length..^1];
            if (bare.EndsWith("@plt", System.StringComparison.Ordinal))
                bare = bare[..^4];

            if (!Renderable.TryGetValue(bare, out var arity))
                continue;

            var helper = helpersType.Methods.FirstOrDefault(m => m.Name == bare && m.Parameters.Count == arity);
            if (helper == null)
                continue;

            var firstArg = instruction.OpCode == OpCode.CallVoid ? 1 : 2;
            var operands = new List<IOperand> { helper };
            if (instruction.OpCode == OpCode.Call)
                operands.Add(instruction.Operands[1]);
            operands.AddRange(instruction.Operands.Skip(firstArg).Take(arity));
            while (operands.Count < (instruction.OpCode == OpCode.CallVoid ? 1 : 2) + arity)
                operands.Add(new Immediate(0));
            instruction.SetOperands(operands);
            instruction.CallArgumentLayout = CallArgumentLayout.Signature;
        }
    }
}
