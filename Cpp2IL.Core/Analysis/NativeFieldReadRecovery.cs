using System;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Analysis.Unity;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;

namespace Cpp2IL.Core.Analysis;

// Inlining can expose another managed type's private field. A proved getter
// restores legal managed access without changing the field's metadata visibility.
internal static class NativeFieldReadRecovery
{
    [ThreadStatic] private static bool _provingStaticGetter;
    internal static bool ProvingStaticGetter => _provingStaticGetter;
    private sealed record Cached(MethodAnalysisContext? Getter);
    private static readonly ConditionalWeakTable<FieldAnalysisContext, Cached> Cache = new();

    internal static MethodAnalysisContext? Getter(FieldAnalysisContext field) => Cache.GetValue(field, f =>
    {
        if (f.Visibility != FieldAttributes.Private || f.DeclaringType.HasAnyGenericParameters()
            || f.AppContext.InstructionSet is not NewArmV8InstructionSet) return new(null);
        var candidates = f.DeclaringType.Properties.Select(p => p.Getter).Where(m => m != null).Cast<MethodAnalysisContext>()
            .Where(m => m.Visibility == MethodAttributes.Public && m.IsStatic == f.IsStatic && !m.IsVirtual && !m.IsAbstract
                && m.Parameters.Count == 0 && m.GenericParameters.Count == 0 && m.UnderlyingPointer != 0
                && ConstructorInitializationSummary.SameType(m.ReturnType, f.FieldType)).ToArray();
        MethodAnalysisContext? found = null;
        foreach (var candidate in candidates)
        {
            try
            {
                // Do not analyze or rewrite the shared callee while emitting its callers.
                if (candidate.Definition == null) continue;
                var isolated = new MethodAnalysisContext(candidate.Definition, candidate.DeclaringType!);
                isolated.EnsureRawBytes();
                if (f.IsStatic)
                {
                    if (isolated.RawBytes.Length > 256) continue;
                    if (_provingStaticGetter) continue;
                    _provingStaticGetter = true;
                    try { isolated.Analyze(); }
                    finally { _provingStaticGetter = false; }
                    var body = isolated.ControlFlowGraph?.Instructions.Where(i => i.OpCode is not (OpCode.Nop or OpCode.Jump)).ToArray();
                    if (body is [{ OpCode: OpCode.Return, Operands: [FieldReference returned] }] && returned.Field == f)
                        return new(candidate);
                    continue;
                }
                if (isolated.RawBytes.Length != 8) continue;
                var proof = Arm64AccessorProof.Describe(candidate, false,
                    TypeMemoryLayoutIndex.GetOrCreate(f.AppContext).GetLayout(f.DeclaringType),
                    Disassembler.Disassemble(isolated.RawBytes.ToArray(), candidate.UnderlyingPointer).ToArray());
                if (proof == null || !ReferenceEquals(proof.Field, f)) continue;
                // Two getters proved to read precisely the same field are equivalent
                // (e.g. Rect.x and Rect.xMin); metadata order is deterministic.
                if (found != null) continue;
                found = candidate;
            }
            catch (Exception) { /* Unavailable native evidence is not a proof. */ }
        }
        return new(found);
    }).Getter;

    internal static bool Run(MethodAnalysisContext method, Func<FieldAnalysisContext, MethodAnalysisContext?>? getters = null)
    {
        getters ??= Getter;
        var context = new MatchContext(method);
        var changed = false;
        foreach (var instruction in context.Cfg.Instructions.ToArray())
        {
            // Do not convert an address-taking operation or a phi edge into a read.
            if (instruction.OpCode is OpCode.Phi or OpCode.WriteMemory or OpCode.WriteLocal
                || instruction.NativeMemoryAccess is { Ordered: true }) continue;
            for (var p = 0; p < instruction.Operands.Count; p++)
            {
                if (instruction.Operands[p] is not FieldReference field || p == 0 && instruction.OpCode == OpCode.Move
                    || !instruction.SourcesAndConstants.Any(s => ReferenceEquals(s, field))
                    || field.Field.IsStatic || field.Field.Visibility != FieldAttributes.Private
                    || ConstructorInitializationSummary.SameType(method.DeclaringType, field.Field.DeclaringType)
                    || getters(field.Field) is not { } getter) continue;
                var local = context.NewLocal("fieldValue", field.Field.FieldType);
                IOperand receiver = field.Local.Type is { IsValueType: true } && !field.Local.IsThis
                    && field.Local.Type is not ByRefTypeAnalysisContext ? new AddressOf(field.Local) : field.Local;
                var read = new Instruction(-1, OpCode.Call, getter, local, receiver)
                    { Address = instruction.Address, CallArgumentLayout = CallArgumentLayout.Signature };
                method.Locals.Add(local);
                context.InsertBefore(instruction, read);
                instruction.SetOperand(p, local);
                changed = true;
            }
        }
        return changed;
    }
}
