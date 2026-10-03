using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using System.Linq;

namespace Cpp2IL.Core.Analysis;

// Folds operations whose operands have become constant, and applies algebraic identities.
public static class ConstantFolder
{
    // Evaluate a pure integer expression at each original read point. This also
    // works before global propagation, without substituting a later register value.
    internal static Immediate? IntegerAt(IOperand operand, Instruction at, Patterns.MatchContext context, int depth = 0)
    {
        if (operand is Immediate literal) return literal;
        if (depth >= 32 || operand is not LocalVariable) return null;
        var saved = context.Current;
        Instruction? definition;
        try { context.Current = at; definition = context.Definition(operand, followCopies: false); }
        finally { context.Current = saved; }
        if (definition == null || definition.NativeMemoryAccess != null || definition.MemoryAccessSize != 0
            || definition.NativeMemoryLane != null || definition.FloatingMoveWidth != 0
            || definition.IntegerToFloatBitMoveWidth != 0 || definition.SimdMoveWidth != 0
            || definition.ImplicitDefinition != null || definition.AggregateStoreSize != 0
            || definition.AggregateFrameDefinitions is { Count: > 0 } || definition.ResolvedCallName != null
            || definition.PreResolvedMethod != null || definition.NativePrototype != null
            || definition.NativeHelperSummary != null || definition.CallArgumentLayout != CallArgumentLayout.Unspecified) return null;
        if (definition is { OpCode: OpCode.ExtractIntegerWord, Operands: [_, _, var captured, _] })
        {
            // Word selection is a bit operation, including when another consumer has
            // given the captured constant a floating representation. Do not numerically
            // convert that value, or reinterpret unrelated floating arithmetic here.
            var value = captured is FloatLiteral or DoubleLiteral ? captured
                : IntegerAt(captured, definition, context, depth + 1);
            return value != null && WordConstant(definition, value) is { } word ? new Immediate(word) : null;
        }
        if (definition is { OpCode: OpCode.Move, Operands: [_, var source] })
        {
            if (IntegerAt(source, definition, context, depth + 1) is not { } value) return null;
            return definition.IntegerMoveWidth == 32
                ? new Immediate(unchecked((uint)value.Value)) : value;
        }
        if (definition.OpCode is not (OpCode.Convert or OpCode.And or OpCode.Or or OpCode.Xor
            or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned)) return null;
        var operands = definition.Operands.ToList();
        for (var i = 1; i < operands.Count; i++)
        {
            if (operands[i] is TypeAnalysisContext) continue;
            if (IntegerAt(operands[i], definition, context, depth + 1) is not { } value) return null;
            operands[i] = value;
        }
        var probe = new Instruction(definition.Index, definition.OpCode, operands)
        {
            IntegerShiftWidth = definition.IntegerShiftWidth,
            IntegerArithmeticWidth = definition.IntegerArithmeticWidth,
        };
        return TryFold(probe) && probe is { OpCode: OpCode.Move, Operands: [_, Immediate result] } ? result : null;
    }

    public static bool Run(MethodAnalysisContext method) => Run(method.ControlFlowGraph!);

    public static bool Run(ISILControlFlowGraph cfg)
    {
        var changed = false;

        foreach (var instruction in cfg.Instructions)
            changed |= TryFold(instruction);

        return changed;
    }

    private static bool TryFold(Instruction instruction)
    {
        if (FoldRepresentation(instruction)) return true;
        // FP identities have observable signed-zero and signaling-NaN behavior. Keep the
        // native domain even before registers have acquired managed types; x + 0 is not x.
        if (instruction.OpCode is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide or OpCode.Negate
            && (instruction.FloatingArithmeticWidth != 0 || instruction.Operands.Any(Floating))) return false;
        // Unary constant folds.
        // Not is the logical negation of a flag/boolean (bitwise complements are Xor with -1)
        if (instruction is { OpCode: OpCode.Not, Operands: [_, Immediate n] })
            return ToConstant(instruction, n.Value == 0 ? 1 : 0);
        if (instruction is { OpCode: OpCode.Negate, Operands: [_, Immediate m] })
            return ToConstant(instruction, -m.Value);

        // metadata handles are by definition never null
        // a string literal is never null either
        if (instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, StringLiteral, Immediate { Value: 0 }] }
            or { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, Immediate { Value: 0 }, StringLiteral] })
            return ToConstant(instruction, instruction.OpCode == OpCode.CheckEqual ? 0 : 1);

        if (instruction is { OpCode: OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [_, TypeAnalysisContext, var against] }
            && Constant(against) == 0)
            return ToConstant(instruction, instruction.OpCode == OpCode.CheckEqual ? 0 : 1);

        // Binary constant folds.
        if (BinaryConstants(instruction, out var a, out var b))
        {
            switch (instruction.OpCode)
            {
                case OpCode.CheckEqual: return ToConstant(instruction, Unsigned(a, instruction) == Unsigned(b, instruction) ? 1 : 0);
                case OpCode.CheckNotEqual: return ToConstant(instruction, Unsigned(a, instruction) != Unsigned(b, instruction) ? 1 : 0);
                case OpCode.CheckLessUnsigned: return ToConstant(instruction, Unsigned(a, instruction) < Unsigned(b, instruction) ? 1 : 0);
                case OpCode.CheckGreaterUnsigned: return ToConstant(instruction, Unsigned(a, instruction) > Unsigned(b, instruction) ? 1 : 0);
                case OpCode.CheckLessOrEqualUnsigned: return ToConstant(instruction, Unsigned(a, instruction) <= Unsigned(b, instruction) ? 1 : 0);
                case OpCode.CheckGreaterOrEqualUnsigned: return ToConstant(instruction, Unsigned(a, instruction) >= Unsigned(b, instruction) ? 1 : 0);
                case OpCode.And: return ToConstant(instruction, a & b);
                case OpCode.Or: return ToConstant(instruction, a | b);
                case OpCode.Xor: return ToConstant(instruction, a ^ b);
                case OpCode.ShiftLeft: return ToConstant(instruction, instruction.IntegerShiftWidth == 32
                    ? unchecked((int)a << (int)(b & 31)) : a << (int)(b & 63));
                case OpCode.ShiftRight: return ToConstant(instruction, instruction.IntegerShiftWidth == 32
                    ? unchecked((int)a) >> (int)(b & 31) : a >> (int)(b & 63));
                case OpCode.ShiftRightUnsigned:
                    // The lifted source conversion fixes the register width before a shift is folded.
                    return ToConstant(instruction, instruction.IntegerShiftWidth == 32
                        || instruction.IntegerShiftWidth == 0 && instruction.Destination is LocalVariable { Type.FullName: "System.UInt32" or "System.Int32" }
                        ? unchecked((uint)a) >> (int)(b & 31)
                        : unchecked((long)((ulong)a >> (int)(b & 63))));
            }
        }

        // One-constant algebraic identities.
        switch (instruction.OpCode)
        {
            case OpCode.And:
                if (Constant(instruction.Operands[1]) == 0 || Constant(instruction.Operands[2]) == 0)
                    return ToConstant(instruction, 0);
                // x & 1 == x only when x is a 0/1 boolean
                return BooleanIdentity(instruction, 1) is { } andBool && ToMove(instruction, andBool);
            case OpCode.Or:
            case OpCode.Xor:
            case OpCode.Add:
                return Identity(instruction, 0);
            case OpCode.Multiply:
                return Identity(instruction, 1);
            case OpCode.Subtract:
            case OpCode.ShiftLeft:
            case OpCode.ShiftRight:
            case OpCode.ShiftRightUnsigned:
                // right identity only: x - 0 / x << 0 / x >> 0 == x, but 0 - x etc. are not
                return instruction.IntegerShiftWidth == 0 && Constant(instruction.Operands[2]) == 0 && WidthIdentity(instruction, instruction.Operands[1]);
        }

        return false;
    }

    private static bool Floating(IOperand operand) => operand is FloatLiteral or DoubleLiteral
        or LocalVariable { Type.FullName: "System.Single" or "System.Double" }
        or FieldReference { Field.FieldType.FullName: "System.Single" or "System.Double" };

    private static bool FoldRepresentation(Instruction instruction)
    {
        if (instruction.OpCode == OpCode.ExtractIntegerWord) return FoldIntegerWord(instruction);
        if (instruction is { OpCode: OpCode.Convert, NativeMemoryAccess: null, MemoryAccessSize: 0,
            Operands: [_, TypeAnalysisContext narrow, Immediate literal] })
        {
            // Narrowing an integer literal fixes the result from its low bits;
            // unlike widening, it does not require a signed source-width hint.
            long? low = narrow.FullName switch
            {
                "System.SByte" => unchecked((sbyte)literal.Value), "System.Byte" => unchecked((byte)literal.Value),
                "System.Int16" => unchecked((short)literal.Value), "System.UInt16" or "System.Char" => unchecked((ushort)literal.Value),
                "System.Int32" => unchecked((int)literal.Value), "System.UInt32" => unchecked((uint)literal.Value),
                _ => null,
            };
            if (low is { } narrowed) return ToConstant(instruction, narrowed);
        }
        if (instruction.NativeMemoryAccess != null || instruction.MemoryAccessSize != 0
            || instruction.Operands is not [_, TypeAnalysisContext target, var value, TypeAnalysisContext source]) return false;
        if (instruction.OpCode == OpCode.BitCast)
        {
            if (target.FullName == "System.Int32" && source.FullName == "System.Single" && value is FloatLiteral f)
                return ToConstant(instruction, System.BitConverter.ToInt32(System.BitConverter.GetBytes(f.Value), 0));
            if (target.FullName == "System.Int64" && source.FullName == "System.Double" && value is DoubleLiteral d)
                return ToConstant(instruction, System.BitConverter.DoubleToInt64Bits(d.Value));
            if (value is not Immediate bits) return false;
            // NaNs keep the explicit bit operation: a printed floating NaN constant can erase its
            // sign/payload, and intrinsic folding can quiet signaling NaNs on the tested CLR.
            if (target.FullName == "System.Single" && source.FullName == "System.Int32")
            {
                var raw = unchecked((uint)bits.Value);
                if ((raw & 0x7f800000U) == 0x7f800000U && (raw & 0x007fffffU) != 0) return false;
                return ToMove(instruction, new FloatLiteral(System.BitConverter.ToSingle(System.BitConverter.GetBytes(raw), 0)));
            }
            if (target.FullName == "System.Double" && source.FullName == "System.Int64")
            {
                var raw = unchecked((ulong)bits.Value);
                if ((raw & 0x7ff0000000000000UL) == 0x7ff0000000000000UL && (raw & 0x000fffffffffffffUL) != 0) return false;
                return ToMove(instruction, new DoubleLiteral(System.BitConverter.Int64BitsToDouble(bits.Value)));
            }
        }
        // The explicit signed source width fixes extension before narrowing to the field type.
        // UInt32 constants must zero-extend even when their low word has its sign bit set.
        if (instruction.OpCode != OpCode.Convert || value is not Immediate integer
            || source.FullName is not ("System.Int32" or "System.UInt32" or "System.Int64")) return false;
        var number = source.FullName == "System.Int32" ? unchecked((int)integer.Value)
            : source.FullName == "System.UInt32" ? unchecked((uint)integer.Value) : integer.Value;
        long? converted = target.FullName switch
        {
            "System.SByte" => unchecked((sbyte)number), "System.Byte" => unchecked((byte)number),
            "System.Int16" => unchecked((short)number), "System.UInt16" or "System.Char" => unchecked((ushort)number),
            "System.Int32" => unchecked((int)number), "System.UInt32" => unchecked((uint)number),
            "System.Int64" or "System.UInt64" => number,
            _ => null,
        };
        return converted is { } result && ToConstant(instruction, result);
    }

    internal static bool FoldIntegerWord(Instruction instruction)
    {
        if (instruction is not { OpCode: OpCode.ExtractIntegerWord, Operands: [_, TypeAnalysisContext wordType, var captured, _] }
            || WordConstant(instruction, captured) is not { } word) return false;
        // Once the explicit type operand is removed, preserve its signed 32-bit
        // result domain for later widening and CIL emission.
        if (instruction.Destination is LocalVariable local) local.Type = wordType;
        return ToConstant(instruction, word);
    }

    private static long? WordConstant(Instruction instruction, IOperand captured)
    {
        // An ExtractIntegerWord selects exactly four bytes at byte offset 0 or 4.
        // A Single literal only supplies four bytes: its nonexistent high word is
        // not zero unless a separate native S/W write has established that fact.
        if (instruction is not { OpCode: OpCode.ExtractIntegerWord,
                Operands: [Register or LocalVariable, TypeAnalysisContext { FullName: "System.Int32" or "System.UInt32" } type,
                    _, Immediate { Value: 0 or 4 } offset] }
            || instruction.NativeMemoryAccess != null || instruction.MemoryAccessSize != 0
            || instruction.NativeMemoryLane != null || instruction.NativeSimdOperation != null
            || instruction.FloatingMoveWidth != 0 || instruction.IntegerToFloatBitMoveWidth != 0
            || instruction.SimdMoveWidth != 0 || instruction.IntegerMoveWidth != 0
            || instruction.FloatingArithmeticWidth != 0 || instruction.IntegerArithmeticWidth != 0
            || instruction.IntegerShiftWidth != 0 || instruction.IntegerComparisonWidth != 0
            || instruction.ImplicitDefinition != null || instruction.AggregateStoreSize != 0
            || instruction.AggregateFrameDefinitions is { Count: > 0 } || instruction.ResolvedCallName != null
            || instruction.PreResolvedMethod != null || instruction.NativePrototype != null
            || instruction.NativeHelperSummary != null || instruction.CallArgumentLayout != CallArgumentLayout.Unspecified)
            return null;
        ulong bits;
        switch (captured)
        {
            case Immediate integer: bits = unchecked((ulong)integer.Value); break;
            case FloatLiteral single when offset.Value == 0:
                bits = unchecked((uint)System.BitConverter.SingleToInt32Bits(single.Value)); break;
            case DoubleLiteral wide: bits = unchecked((ulong)System.BitConverter.DoubleToInt64Bits(wide.Value)); break;
            default: return null;
        }
        var raw = unchecked((uint)(bits >> (int)(offset.Value * 8)));
        return type.FullName == "System.Int32" ? unchecked((int)raw) : (long)raw;
    }

    // For a commutative op, if one operand is the identity constant, the result is the other operand.
    private static bool Identity(Instruction instruction, long identity)
    {
        if (Constant(instruction.Operands[1]) == identity)
            return WidthIdentity(instruction, instruction.Operands[2]);
        if (Constant(instruction.Operands[2]) == identity)
            return WidthIdentity(instruction, instruction.Operands[1]);
        return false;
    }

    private static bool WidthIdentity(Instruction instruction, IOperand value)
    {
        var width = instruction.IntegerArithmeticWidth;
        // x+0 / x|0 may still truncate or zero-extend a register. Do not erase that operation.
        if (width != 0 && IntegerOperandConversion.Width(value) != width) return false;
        return ToMove(instruction, value);
    }

    // The boolean operand of `bool & const`, or null if that isn't the shape.
    private static IOperand? BooleanIdentity(Instruction instruction, long constant)
    {
        if (Constant(instruction.Operands[2]) == constant && IsBoolean(instruction.Operands[1]))
            return instruction.Operands[1];
        if (Constant(instruction.Operands[1]) == constant && IsBoolean(instruction.Operands[2]))
            return instruction.Operands[2];
        return null;
    }

    private static bool IsBoolean(IOperand operand) => operand is LocalVariable { Type.FullName: "System.Boolean" };

    private static bool BinaryConstants(Instruction instruction, out long left, out long right)
    {
        (left, right) = (0, 0);

        if (instruction.Operands is [_, Immediate a, Immediate b])
        {
            (left, right) = (a.Value, b.Value);
            return true;
        }

        return false;
    }

    private static long? Constant(IOperand operand) => operand is Immediate immediate ? immediate.Value : null;
    private static ulong Unsigned(long value, Instruction instruction) => instruction.IntegerComparisonWidth == 32
        ? unchecked((uint)value) : unchecked((ulong)value);

    private static bool ToConstant(Instruction instruction, long value)
    {
        if (instruction.IntegerShiftWidth == 32 || instruction.IntegerArithmeticWidth == 32)
            value = unchecked((uint)value); // a W result has zero high bits when a later X use observes it
        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(instruction.Operands[0], new Immediate(value));
        return true;
    }

    private static bool ToMove(Instruction instruction, IOperand source)
    {
        instruction.OpCode = OpCode.Move;
        instruction.SetOperands(instruction.Operands[0], source);
        return true;
    }
}
