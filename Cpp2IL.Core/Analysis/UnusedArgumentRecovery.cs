using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Replace unobserved native argument payloads by a typed default, preserving their evaluation effects.</summary>
internal static class UnusedArgumentRecovery
{
    internal static bool Run(MethodAnalysisContext method) =>
        method.AppContext.InstructionSet.CallingConventionResolver is Arm64CallingConventionResolver convention
        && Run(method, convention, Arm64IncomingRegisterUse.IsUnused);

    internal static bool Run(MethodAnalysisContext method, Arm64CallingConventionResolver convention,
        Func<MethodAnalysisContext, int, bool> unused)
    {
        var changed = false;
        var proofs = new Dictionary<(MethodAnalysisContext, int), bool>();
        var context = new MatchContext(method);
        var traceTarget = Environment.GetEnvironmentVariable("CPP2IL_TRACE_ARGUMENT_USE");
        foreach (var call in method.ControlFlowGraph!.Instructions)
        {
            var trace = traceTarget != null && call.Operands.FirstOrDefault() is MethodAnalysisContext traced
                && traceTarget == $"0x{traced.UnderlyingPointer:X}";
            if (trace) Logging.Logger.Verbose($"caller=0x{method.UnderlyingPointer:X} site=0x{call.Address:X} signature={call.HasSignatureArguments} raw={convention.HasRawArgumentLayout(call, method.AppContext, method.ParameterLocals)} {call}\n", "ArgumentUse");
            if (!call.HasSignatureArguments || call.Operands[0] is not MethodAnalysisContext target
                || target.IsVirtual || target.DeclaringType?.IsInterface == true
                // This proof inspects the implementation but maps arguments using the public
                // managed adapter ABI. A fully-shared implementation can use a different
                // representation/register bank; absence of a read there cannot erase an
                // argument to its adapter. Wait for explicit native entry provenance.
                || Arm64FullySharedBody.Find(target) != null
                || target is ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true }
                || target.Parameters.Any(p => !KnownLayout(p.ParameterType))
                || convention.HasRawArgumentLayout(call, method.AppContext, method.ParameterLocals)) continue;
            var first = (call.OpCode == OpCode.Call ? 2 : 1) + (target.IsStatic ? 0 : 1);
            if (call.Operands.Count < first + target.Parameters.Count || call.Operands.Count > first + target.Parameters.Count + 1) continue;
            var registers = convention.ResolveForManaged(target);
            for (var p = 0; p < target.Parameters.Count; p++)
            {
                var parameter = target.Parameters[p];
                if (trace) Logging.Logger.Verbose($"parameter={p} expected={parameter.ParameterType.FullName} discardable={UnusedReceiverRecovery.Discardable(call.Operands[first + p], context, [], call)} incompatible={Incompatible(call.Operands[first + p], parameter.ParameterType, context, [])}\n", "ArgumentUse");
                if (parameter.ParameterType is ByRefTypeAnalysisContext or PointerTypeAnalysisContext
                    || call.Operands[first + p] is Immediate { Value: 0 }
                    || !UnusedReceiverRecovery.Discardable(call.Operands[first + p], context, [], call)
                    || !Incompatible(call.Operands[first + p], parameter.ParameterType, context, [])
                    || registers[p + (target.IsStatic ? 0 : 1)] is not Register { Name: var name }
                    || !name.StartsWith("X") || !int.TryParse(name[1..], out var register)) continue;
                var lanes = convention.IntegerLanes(parameter);
                if (lanes is < 1 or > 2 || register < 0 || register + lanes > 8) continue;
                var proved = true;
                for (var lane = 0; lane < lanes; lane++)
                {
                    var key = (target, register + lane);
                    if (!proofs.TryGetValue(key, out var result)) proofs[key] = result = unused(target, register + lane);
                    proved &= result;
                }
                if (!proved) continue;
                // The call's parameter type supplies default(T), including a complete value-type default.
                // Only the argument dependency is removed: its producer calls and the original callee remain.
                call.SetOperand(first + p, new Immediate(0));
                changed = true;
            }
        }
        return changed;
    }

    private static bool KnownLayout(TypeAnalysisContext type) => !type.HasAnyGenericParameters()
        && (type is GenericInstanceTypeAnalysisContext || type.GenericParameters.Count == 0)
        && (!type.IsValueType || type.IsEnumType || TypeSizes.UnboxedSize(type, 8) > 0);

    // A native no-read proof alone must not erase legitimate managed arguments (including GC lifetime
    // anchors). Repair only an incompatible IL value shape. Follow producer signatures and true method
    // parameters: later signature propagation may already have misleadingly retagged a Move/Phi local.
    private static bool Incompatible(IOperand value, TypeAnalysisContext expected, MatchContext context, HashSet<LocalVariable> seen)
    {
        var wanted = Shape(expected);
        if (wanted == null) return false;
        // Runtime metadata values are native addresses, despite their synthetic contexts reporting
        // IsValueType=false. They are not managed objects or lifetime anchors. Keep legitimate handle
        // and pointer consumers; only an unread managed-reference parameter needs a typed default.
        if (value is TypeAnalysisContext metadata && RuntimePointer(metadata)) return wanted == "O";
        if (value is Immediate immediate) return immediate.Value != 0 && wanted is not ("I4" or "I8" or "I" or "F4" or "F8");
        if (value is AddressOf) return wanted != "Ref";
        if (value is FieldReference field) return Shape(field.Field.FieldType) is { } fieldShape && fieldShape != wanted;
        if (value is not LocalVariable local || !seen.Add(local) || seen.Count > 64) return false;
        TypeAnalysisContext? actual = null;
        if (context.Method.ParameterLocals.Contains(local))
        {
            if (local.IsMethodInfo) return wanted == "O";
            var parameters = context.Method.ParameterLocals.Where(p => !p.IsThis && !p.IsMethodInfo).ToList();
            // Unused earlier arguments may be absent from ParameterLocals. Never treat a shortened
            // locals list as a complete signature; normal analysis records the original ordinal.
            var ordinal = local.ParameterIndex >= 0 ? local.ParameterIndex
                : parameters.Count == context.Method.Parameters.Count ? parameters.IndexOf(local) : -1;
            actual = local.IsThis ? context.Method.DeclaringType : ordinal >= 0 && ordinal < context.Method.Parameters.Count
                ? context.Method.Parameters[ordinal].ParameterType : null;
        }
        else if (context.Definitions.TryGetValue(local, out var definition))
        {
            if (definition.OpCode is OpCode.Move or OpCode.Phi)
                // A Phi with even one legitimate reference can carry a managed lifetime anchor.
                // Require a mismatch on every incoming path; unknown and cyclic paths stay intact.
                return definition.Operands.Count > 1 && definition.Operands.Skip(1)
                    .All(source => Incompatible(source, expected, context, new(seen)));
            if (definition.OpCode == OpCode.Call && definition.Operands[0] is MethodAnalysisContext producer) actual = producer.ReturnType;
            if (definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext converted, _, TypeAnalysisContext sourceType] }
                && Shape(converted) is "I4" or "I8" or "F4" or "F8"
                && Shape(sourceType) is "I4" or "I8" or "F4" or "F8") actual = converted;
            // A native W-register arithmetic result is a scalar, regardless of later signature
            // propagation. Do not generalize to X-register arithmetic, which can carry pointers.
            if (definition.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.And or OpCode.Or or OpCode.Xor
                && definition.IntegerArithmeticWidth == 32) return wanted == "O";
        }
        return actual != null && Shape(actual) is { } found && found != wanted;
    }

    private static string? Shape(TypeAnalysisContext type)
    {
        if (type.HasAnyGenericParameters()) return null;
        if (RuntimePointer(type)) return "I";
        if (type is ByRefTypeAnalysisContext) return "Ref";
        if (type is PointerTypeAnalysisContext) return "I";
        if (type.IsEnumType) return type.Fields.FirstOrDefault(f => !f.IsStatic) is { } underlying ? Shape(underlying.FieldType) : null;
        if (!type.IsValueType) return "O";
        return type.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" or "System.Char" or "System.Int16" or "System.UInt16" or "System.Int32" or "System.UInt32" => "I4",
            "System.Int64" or "System.UInt64" => "I8",
            "System.IntPtr" or "System.UIntPtr" => "I",
            "System.Single" => "F4",
            "System.Double" => "F8",
            _ => "Value:" + type.FullName,
        };
    }

    private static bool RuntimePointer(TypeAnalysisContext type) => type is RuntimeMethodInfoAnalysisContext
        or RuntimeFieldInfoAnalysisContext or RuntimeClassTypeAnalysisContext or RgctxTableTypeAnalysisContext
        or MethodRgctxTableTypeAnalysisContext or StaticFieldStorageTypeAnalysisContext;
}
