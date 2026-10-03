using System;
using System.Collections.Generic;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Idioms;

/// <summary>Recover signed narrow arithmetic embedded in the high bits of a native register.</summary>
internal sealed class ShiftedIntegerRecovery : Idiom
{
    public override string Name => "shifted-narrow-integer";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) => instruction is
        { OpCode: OpCode.ShiftRight, IntegerShiftWidth: 64, Operands: [LocalVariable, _, Immediate { Value: >= 0 and < 64 }] };

    private readonly record struct Form(Instruction Shift, int Left, int Sign, long Offset);

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        if (!Anchors(anchor) || anchor.Operands[0] is not LocalVariable result
            || !ArrayElementAddressRecovery.Stable(result, context)
            || Resolve(anchor.Operands[1], anchor, context, [], 0) is not { } form
            || anchor.Operands[2] is not Immediate right || right.Value > form.Left
            || (unchecked((ulong)form.Offset) & ((1UL << form.Left) - 1)) != 0)
            return false;
        var types = context.Method.AppContext.SystemTypes;
        var bits = 64 - form.Left;
        var narrowType = bits switch { 8 => types.SystemSByteType, 16 => types.SystemInt16Type, _ => types.SystemInt32Type };
        LocalVariable New(string name, TypeAnalysisContext type)
        {
            var local = context.NewLocal(name, type); context.Method.Locals.Add(local); return local;
        }
        // Capture exactly where the original LSL evaluated its input. This also preserves a field snapshot
        // if the field is modified between that LSL and the eventual ASR. Other users of the LSL keep its bits.
        var input = New("narrowInput", narrowType);
        context.InsertBefore(form.Shift, new(-1, OpCode.Convert, input, narrowType, form.Shift.Operands[1]));
        form.Shift.SetOperand(1, input); context.Rewrote(form.Shift);
        IOperand value = input;
        var delta = form.Offset >> form.Left;
        if (form.Sign != 1 || delta != 0)
        {
            var sum = New("narrowSum", types.SystemInt32Type);
            context.InsertBefore(anchor, new(-1, form.Sign == 1 ? OpCode.Add : OpCode.Subtract, sum,
                form.Sign == 1 ? input : new Immediate(delta), form.Sign == 1 ? new Immediate(delta) : input)
                { IntegerArithmeticWidth = 32 });
            value = sum;
            if (bits != 32)
            {
                var narrowed = New("narrowValue", narrowType);
                context.InsertBefore(anchor, new(-1, OpCode.Convert, narrowed, narrowType, value)); value = narrowed;
            }
        }
        var extended = New("signedValue", types.SystemInt64Type);
        context.InsertBefore(anchor, new(-1, OpCode.Convert, extended, types.SystemInt64Type, value));
        var remaining = form.Left - (int)right.Value;
        anchor.OpCode = remaining == 0 ? OpCode.Move : OpCode.ShiftLeft;
        anchor.SetOperands(remaining == 0 ? [result, extended] : [result, extended, new Immediate(remaining)]);
        if (remaining != 0) anchor.IntegerShiftWidth = 64;
        context.Rewrote(anchor);
        IntegerResultRetyping.Set(result, types.SystemInt64Type, context, false);
        return true;
    }

    private static Form? Resolve(IOperand value, Instruction consumer, MatchContext context, HashSet<LocalVariable> seen, int depth)
    {
        if (depth > 16 || value is not LocalVariable local || !seen.Add(local)
            || !ArrayElementAddressRecovery.Stable(local, context)
            || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, consumer)) return null;
        if (definition is { OpCode: OpCode.ShiftLeft, IntegerShiftWidth: 64,
            Operands: [_, var source, Immediate { Value: 32 or 48 or 56 } shift] }
            && IntegerOperandConversion.Width(source) > 0)
            return new(definition, (int)shift.Value, 1, 0);
        if (definition is { OpCode: OpCode.Move, Operands: [_, LocalVariable copied] }
            && IntegerOperandConversion.Width(local) == 64 && IntegerOperandConversion.Width(copied) == 64)
            return Resolve(copied, definition, context, seen, depth + 1);
        if (definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.Int64" or "System.UInt64" }, var converted] }
            && IntegerOperandConversion.Width(converted) == 64)
            return Resolve(converted, definition, context, seen, depth + 1);
        if (definition is not { OpCode: OpCode.Add or OpCode.Subtract, IntegerArithmeticWidth: 64, Operands: [_, var left, var right] }) return null;
        if (right is Immediate constant && Resolve(left, definition, context, seen, depth + 1) is { } x)
            return x with { Offset = unchecked(x.Offset + (definition.OpCode == OpCode.Add ? constant.Value : -constant.Value)) };
        if (left is Immediate first && Resolve(right, definition, context, seen, depth + 1) is { } y)
            return definition.OpCode == OpCode.Add ? y with { Offset = unchecked(first.Value + y.Offset) }
                : y with { Sign = -y.Sign, Offset = unchecked(first.Value - y.Offset) };
        return null;
    }
}
