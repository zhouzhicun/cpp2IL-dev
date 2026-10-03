using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

// Recover reflection from metadata identity and the proved native API wrapper.
// No application method, field name or address participates in recognition.
internal static class ReflectionMethodRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        var bit = RuntimeLayoutContract.Get(method.AppContext)?.FindBitField("MethodInfo.is_inflated");
        if (bit == null && !cfg.Instructions.Any(i => i.NativeHelperSummary?.Kind == NativeHelperKind.ReflectionMethodObject)) return false;
        var context = new MatchContext(method);
        var changed = false;
        foreach (var instruction in cfg.Instructions)
        {
            if (bit is { FirstBit: var low, LastBit: var high } && low == high
                && instruction is { OpCode: OpCode.And, Operands: [LocalVariable result, LocalVariable flags, Immediate mask] }
                && mask.Value == 1L << low && ArrayElementAddressRecovery.Stable(flags, context)
                && context.Definitions.TryGetValue(flags, out var load) && context.Dominates(load, instruction)
                && load is { OpCode: OpCode.Move, MemoryAccessSize: 1,
                    NativeMemoryAccess: { ByteCount: 1, RegisterWidth: 32, Signed: false, Floating: false, Ordered: false },
                    Operands: [_, MemoryOperand { Base: var pointer, Index: null, Scale: 0, Addend: var offset }] }
                && offset == bit.Offset && Resolve(pointer!, load, context, []) is { } represented && NonGeneric(represented))
            {
                instruction.OpCode = OpCode.Move; instruction.SetOperands(result, new Immediate(0));
                result.Type = method.AppContext.SystemTypes.SystemUInt32Type;
                changed = true;
            }
            if (instruction is not { OpCode: OpCode.Call, Operands: [var callee, LocalVariable returned, var argument, ..] }
                || callee is MethodAnalysisContext || instruction.NativeHelperSummary?.Kind != NativeHelperKind.ReflectionMethodObject
                || Resolve(argument, instruction, context, []) is not { } source || !NonGeneric(source)
                || !MethodIdentity.Same(source, method)) continue;
            var reflection = MetadataQueryIndex.GetOrCreate(method.AppContext).FindType("System.Reflection.MethodBase");
            var current = reflection?.Methods.SingleOrDefault(m => m.Name == "GetCurrentMethod" && m.IsStatic
                && m.Parameters.Count == 0 && m.ReturnType.FullName == "System.Reflection.MethodBase");
            if (current == null) continue;
            instruction.SetOperands(current, returned); instruction.CallArgumentLayout = CallArgumentLayout.Signature;
            instruction.NativePrototype = null; instruction.NativeHelperSummary = null;
            returned.Type = current.ReturnType; changed = true;
        }
        return changed;
    }

    // Run while phi operands still correspond to predecessor edges. The evidence archive
    // retains the original instructions; impossible paths leave only the active graph.
    internal static void ResolveConstantPaths(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph!;
        if (!cfg.Instructions.Any(i => i.NativeHelperSummary?.Kind == NativeHelperKind.ReflectionMethodObject)) return;
        ConstantBranchFolder.RunSsa(method);
        SsaSimplifier.Run(method);
        LocalVariables.ResolveTypesAndFields(method);
    }

    private static bool NonGeneric(MethodAnalysisContext method)
    {
        if (method is ConcreteGenericMethodAnalysisContext || method.GenericParameters.Count != 0 || method.DeclaringType == null) return false;
        for (var type = method.DeclaringType; type != null; type = type.DeclaringType)
            if (type is GenericInstanceTypeAnalysisContext || type.GenericParameters.Count != 0 || type.HasAnyGenericParameters()) return false;
        return true;
    }

    private static MethodAnalysisContext? Resolve(IOperand value, Instruction use, MatchContext context, HashSet<LocalVariable> seen)
    {
        if (value is RuntimeMethodInfoAnalysisContext direct) return direct.RepresentedMethod;
        if (value is not LocalVariable local || seen.Count >= 16 || !seen.Add(local)
            || !ArrayElementAddressRecovery.Stable(local, context)) return null;
        if (local.IsMethodInfo && context.Method.ParameterLocals.Contains(local)
            && !context.Definitions.ContainsKey(local)) return context.Method;
        if (!context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, use)
            || definition is not { OpCode: OpCode.Move, Operands: [_, var source] }) return null;
        if (source is RuntimeMethodInfoAnalysisContext) return Resolve(source, definition, context, seen);
        return definition is { MemoryAccessSize: 0, NativeMemoryAccess: null, IntegerMoveWidth: 0 or 64,
            FloatingMoveWidth: 0, NativeMemoryLane: null } ? Resolve(source, definition, context, seen) : null;
    }
}
