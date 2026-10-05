using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Match a proven constructor's entire initialization sequence at an allocation site.</summary>
internal static class InlinedConstructorRecovery
{
    internal sealed record Match(MethodAnalysisContext Constructor, IOperand[] Arguments, Instruction[] Stores,
        Instruction[] Calls);
    internal static Match? Find(MethodAnalysisContext caller, TypeAnalysisContext allocated, Instruction call,
        Func<MethodAnalysisContext, ConstructorInitializationSummary?>? summaries = null)
    {
        summaries ??= ConstructorInitializationSummary.Get;
        if (call.Operands is not [MethodAnalysisContext baseConstructor, LocalVariable receiver, ..]
            || caller.ControlFlowGraph!.FindBlockByInstruction(call) is not { } block) return null;
        var following = block.Instructions.Skip(block.Instructions.IndexOf(call) + 1).Where(i => i.OpCode != OpCode.Nop).ToArray();
        var preceding = block.Instructions.Take(block.Instructions.IndexOf(call)).Where(i => i.OpCode != OpCode.Nop).ToArray();
        var matches = new List<Match>();
        foreach (var constructor in allocated.Methods.Where(m => m.Name == ".ctor" && !m.IsStatic && m.IsVoid))
        {
            var summary = summaries(constructor);
            if (summary == null || !ConstructorInitializationSummary.SameMethod(summary.BaseConstructor, baseConstructor)
                || call.Operands.Count < 2 + summary.BaseArguments.Length
                || call.Operands.Count > 3 + summary.BaseArguments.Length) continue;
            var beforeCount = summary.Stores.TakeWhile(s => s.BeforeBase).Count();
            if (summary.Stores.Skip(beforeCount).Any(s => s.BeforeBase)
                || preceding.Length < beforeCount
                || following.Length < summary.Stores.Length - beforeCount + summary.PostInitializationCalls.Length) continue;
            var writes = preceding.TakeLast(beforeCount).Concat(following.Take(summary.Stores.Length - beforeCount)).ToArray();
            if (call.Operands.Count == summary.BaseArguments.Length + 3 && call.Operands[^1] is not Immediate { Value: 0 }) continue;
            var arguments = new IOperand?[constructor.Parameters.Count];
            bool Bind(ConstructorInitializationSummary.Value source, IOperand actual)
            {
                if (source is { Parameter: -1, ThisOffset: 0, Width: 64 }) return ReferenceEquals(actual, receiver);
                if (source.Parameter == -2) return Equal(source.Constant!, actual);
                if (source.Parameter < 0 || source.Parameter >= arguments.Length) return false;
                var expected = constructor.Parameters[source.Parameter].ParameterType;
                if (actual is LocalVariable local)
                {
                    if ((!ConstructorInitializationSummary.SameType(local.Type, expected)
                        && !SameIntegerRepresentation(local.Type, expected)
                        && !AssignableReference(local, expected)) || local.IsMethodInfo) return false;
                }
                else if (actual is Immediate immediate)
                {
                    if (!expected.IsValueType && immediate.Value != 0
                        || expected.FullName == "System.Boolean" && immediate.Value is not (0 or 1)
                        || expected.FullName is "System.Single" or "System.Double" || ConstructorInitializationSummary.Width(expected) == 0) return false;
                }
                else if (actual is FloatLiteral && expected.FullName == "System.Single" || actual is DoubleLiteral && expected.FullName == "System.Double") { }
                else if (actual is StringLiteral && expected.FullName == "System.String") { }
                else return false;
                if (arguments[source.Parameter] is { } bound) return Equal(bound, actual);
                arguments[source.Parameter] = actual; return true;
            }
            if (summary.BaseArguments.Where((value, p) => !Bind(value, call.Operands[p + 2])).Any()) continue;
            // Native inlining may reorder independent field stores (or combine them into
            // a wider store which field recovery has already split). The base call is an
            // observable boundary: match each side separately, and allow reordering only
            // when every metadata byte range is distinct and every store is unordered.
            // Repeated/overlapping fields retain strict sequence matching.
            var expectedWrites = summary.Stores.ToArray();
            MatchIndependentOrder(0, beforeCount);
            MatchIndependentOrder(beforeCount, expectedWrites.Length - beforeCount);
            void MatchIndependentOrder(int start, int length)
            {
                var expected = expectedWrites.Skip(start).Take(length).ToArray();
                if (expected.Any(s => s.Access.Ordered || s.Access.ByteCount <= 0)
                    || expected.Where((a, i) => expected.Skip(i + 1).Any(b =>
                        (long)a.Offset < (long)b.Offset + b.Access.ByteCount
                        && (long)b.Offset < (long)a.Offset + a.Access.ByteCount)).Any()) return;
                var ordered = new ConstructorInitializationSummary.Store[length];
                var used = new HashSet<ConstructorInitializationSummary.Store>();
                for (var i = 0; i < length; i++)
                {
                    if (writes[start + i] is not { OpCode: OpCode.Move,
                            Operands: [FieldReference field, _] }
                        || !ReferenceEquals(field.Local, receiver)) return;
                    var matching = expected.SingleOrDefault(s => ReferenceEquals(s.Field, field.Field) && s.Offset == field.Offset);
                    if (matching == null || !used.Add(matching)) return;
                    ordered[i] = matching;
                }
                Array.Copy(ordered, 0, expectedWrites, start, length);
            }
            var valid = true;
            for (var s = 0; s < summary.Stores.Length; s++)
            {
                var write = writes[s]; var expected = expectedWrites[s];
                if (write is not { OpCode: OpCode.Move, Operands: [FieldReference field, var value] }
                    || !ReferenceEquals(field.Local, receiver) || !ReferenceEquals(field.Field, expected.Field)
                    || field.Offset != expected.Offset || write.MemoryAccessSize != expected.Access.ByteCount
                    || write.NativeMemoryAccess is not { } access) { valid = false; break; }
                if (access != expected.Access)
                {
                    // A constant may be materialized in a GP register at an inlined call site,
                    // although the out-of-line constructor receives the same bits in S/D.
                    if (!expected.Access.Floating || access != (expected.Access with { Floating = false })) { valid = false; break; }
                    if (value is Immediate bits)
                        value = expected.Field.FieldType.FullName switch
                        {
                            "System.Single" when access.ByteCount == 4 => new FloatLiteral(BitConverter.Int32BitsToSingle(unchecked((int)bits.Value))),
                            "System.Double" when access.ByteCount == 8 => new DoubleLiteral(BitConverter.Int64BitsToDouble(bits.Value)),
                            _ => value
                        };
                    if (value is not (FloatLiteral or DoubleLiteral)) { valid = false; break; }
                }
                if (!Bind(expected.Value, value)) { valid = false; break; }
            }
            var calls = following.Skip(summary.Stores.Length - beforeCount).Take(summary.PostInitializationCalls.Length).ToArray();
            for (var n = 0; valid && n < calls.Length; n++)
            {
                var expected = summary.PostInitializationCalls[n];
                if (calls[n] is not { OpCode: OpCode.CallVoid, Operands: [MethodAnalysisContext target, ..] } actual
                    || !ConstructorInitializationSummary.SameMethod(target, expected.Method)
                    || actual.Operands.Count < expected.Arguments.Length + 1
                    || actual.Operands.Count > expected.Arguments.Length + 2
                    || actual.Operands.Count == expected.Arguments.Length + 2 && actual.Operands[^1] is not Immediate { Value: 0 }
                    || expected.Arguments.Where((v, p) => !Bind(v, actual.Operands[p + 1])).Any()) valid = false;
            }
            if (!valid || arguments.Any(a => a == null)) continue;
            matches.Add(new(constructor, arguments.Select(a => a!).ToArray(), writes, calls));
        }
        // An ambiguous overload is not evidence for a particular managed constructor.
        return matches.Count == 1 ? matches[0] : null;
    }

    private static bool Equal(IOperand a, IOperand b) => ReferenceEquals(a, b) || (a, b) switch
    {
        (Immediate x, Immediate y) => x.Value == y.Value,
        (FloatLiteral x, FloatLiteral y) => BitConverter.SingleToInt32Bits(x.Value) == BitConverter.SingleToInt32Bits(y.Value),
        (DoubleLiteral x, DoubleLiteral y) => BitConverter.DoubleToInt64Bits(x.Value) == BitConverter.DoubleToInt64Bits(y.Value),
        (StringLiteral x, StringLiteral y) => x.Value == y.Value,
        _ => false
    };

    // W/X arithmetic records bits, not the signedness of the managed parameter.
    // The summary and field store already prove the exact native width. I4/I8
    // arguments with opposite signedness preserve those same bits in CIL.
    // Do not extend this to narrowing, bool, FP, enums or reference conversions.
    private static bool SameIntegerRepresentation(TypeAnalysisContext? actual, TypeAnalysisContext expected)
        => actual?.FullName is "System.Int32" or "System.UInt32" && expected.FullName is "System.Int32" or "System.UInt32"
            || actual?.FullName is "System.Int64" or "System.UInt64" && expected.FullName is "System.Int64" or "System.UInt64";

    private static bool AssignableReference(LocalVariable actual, TypeAnalysisContext expected)
        => actual.ReferenceTypeResolution is not { HasConflict: true } and not { PendingSource: true }
            && ReferenceTypeConstraints.IsReference(actual.Type) && ReferenceTypeConstraints.IsReference(expected)
            && ReferenceTypeConstraints.Assignable(actual.Type, expected);
}
