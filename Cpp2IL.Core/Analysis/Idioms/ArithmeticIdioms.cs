using System;
using System.Collections.Generic;
using System.Linq;
using System.Numerics;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Idioms;

/// <summary>
/// Integer arithmetic the optimizer strength-reduced, restored to the managed operator it came from: a division by a
/// constant compiled to a multiply-high by its magic number (Hacker's Delight 10-1 / 10-2), a small multiply compiled
/// to a shift and an add, and a remainder computed as <c>n - q * d</c> from such a quotient.
/// </summary>
public static class ArithmeticIdioms
{
    public static readonly IReadOnlyList<Idiom> All =
    [
        new MagicDivision(),
        new ShiftedIntegerRecovery(),
        new ShiftAddMultiply(),
        new RemainderFromQuotient(),
        new CompareSimplify(),
    ];
}

/// <summary>The magic numbers of Hacker's Delight, for recognizing a divisor from the multiplier and shift the compiler chose.</summary>
internal static class MagicNumbers
{
    /// <summary>Signed division by d (|d| ≥ 2) in W bits: the multiplier (as a signed W-bit value) and the shift.</summary>
    public static (BigInteger Multiplier, int Shift)? Signed(BigInteger d, int width)
    {
        if (d.IsZero || BigInteger.Abs(d) < 2)
            return null;
        var two = BigInteger.One << (width - 1);
        var ad = BigInteger.Abs(d);
        var t = two + (d.Sign < 0 ? 1 : 0);
        var anc = t - 1 - t % ad;
        var p = width - 1;
        var q1 = two / anc;
        var r1 = two - q1 * anc;
        var q2 = two / ad;
        var r2 = two - q2 * ad;
        BigInteger delta;
        do
        {
            p++;
            q1 *= 2; r1 *= 2;
            if (r1 >= anc) { q1 += 1; r1 -= anc; }
            q2 *= 2; r2 *= 2;
            if (r2 >= ad) { q2 += 1; r2 -= ad; }
            delta = ad - r2;
        } while (q1 < delta || q1 == delta && r1.IsZero);
        var m = q2 + 1;
        if (d.Sign < 0)
            m = -m;
        // fold into the signed W-bit range
        var full = BigInteger.One << width;
        m %= full;
        if (m >= two) m -= full;
        if (m < -two) m += full;
        return (m, p - width);
    }

    /// <summary>Unsigned division by d (d ≥ 2) in W bits: multiplier (unsigned), shift, and whether the "add" form is needed.</summary>
    public static (BigInteger Multiplier, int Shift, bool Add)? Unsigned(BigInteger d, int width)
    {
        if (d < 2)
            return null;
        var full = BigInteger.One << width;
        var two = BigInteger.One << (width - 1);
        var nc = full - 1 - (full - d) % d;
        var p = width - 1;
        var q1 = two / nc;
        var r1 = two - q1 * nc;
        var q2 = (two - 1) / d;
        var r2 = two - 1 - q2 * d;
        var add = false;
        BigInteger delta;
        do
        {
            p++;
            if (r1 >= nc - r1) { q1 = 2 * q1 + 1; r1 = 2 * r1 - nc; }
            else { q1 = 2 * q1; r1 = 2 * r1; }
            if (r2 + 1 >= d - r2)
            {
                if (q2 >= two - 1) add = true;
                q2 = 2 * q2 + 1; r2 = 2 * r2 + 1 - d;
            }
            else
            {
                if (q2 >= two) add = true;
                q2 = 2 * q2; r2 = 2 * r2 + 1;
            }
            delta = d - 1 - r2;
        } while (p < 2 * width && (q1 < delta || q1 == delta && r1.IsZero));
        return ((q2 + 1) % full, p - width, add);
    }

    /// <summary>The divisor whose signed magic in W bits is exactly (multiplier, shift), if any.</summary>
    public static long? SignedDivisor(long multiplier, int shift, int width)
    {
        var full = BigInteger.One << width;
        var m = new BigInteger(multiplier);
        if (width < 64) { m %= full; if (m >= (BigInteger.One << (width - 1))) m -= full; if (m < -(BigInteger.One << (width - 1))) m += full; }
        if (m.IsZero)
            return null;
        // a positive divisor (its multiplier read unsigned when it wrapped negative), or a negative one
        var unsignedM = m.Sign < 0 ? m + full : m;
        var positive = (BigInteger.One << (width + shift)) / unsignedM;
        var negative = -((BigInteger.One << (width + shift)) / BigInteger.Abs(m));
        foreach (var estimate in new[] { positive, negative })
            for (var candidate = estimate - 2; candidate <= estimate + 2; candidate++)
                if (BigInteger.Abs(candidate) >= 2 && Signed(candidate, width) is { } magic && magic.Multiplier == m && magic.Shift == shift)
                    return (long)candidate;
        return null;
    }

    /// <summary>The divisor whose unsigned magic in W bits is exactly (multiplier, shift, add), if any.</summary>
    public static ulong? UnsignedDivisor(ulong multiplier, int shift, bool add, int width)
    {
        var full = BigInteger.One << width;
        var m = new BigInteger(multiplier) % full;
        var effective = add ? m + full : m;
        if (effective.IsZero)
            return null;
        var estimate = (BigInteger.One << (width + shift)) / effective;
        for (var candidate = estimate - 2; candidate <= estimate + 2; candidate++)
            if (candidate >= 2 && Unsigned(candidate, width) is { } magic && magic.Multiplier == m && magic.Shift == shift && magic.Add == add)
                return (ulong)candidate;
        return null;
    }
}

/// <summary>
/// <c>n / d</c> for a constant d: the multiply-high (<c>smulh</c>/<c>umulh</c> for 64-bit n, <c>smull</c>/<c>umull</c>
/// plus a shift by 32 for 32-bit n) by the magic multiplier, an optional <c>± n</c> correction, the shift, and for
/// signed division the sign bit added back to round toward zero.
/// </summary>
internal sealed class MagicDivision : Idiom
{
    public override string Name => "magic-division";
    public override InstructionPattern Pattern { get; } = new();

    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Call, Operands: [MethodAnalysisContext { DeclaringType.FullName: IlGenerator.HelpersFullName, Name: "MulHigh" or "MulHighUnsigned" }, LocalVariable, _, _] }
        || instruction is { OpCode: OpCode.Multiply, Operands: [LocalVariable, var a, var b] } && (IsMagic32(a) && b is not Immediate || IsMagic32(b) && a is not Immediate);

    // a 32-bit magic multiplier is a large odd number (as either signed or unsigned 32-bit), never a small constant
    private static bool IsMagic32(IOperand operand) =>
        operand is Immediate { Value: var v } && (v & 1) == 1 && v is >= 0x1000_0000 and <= 0xFFFF_FFFF || operand is Immediate { Value: var w } && w is < -0x1000_0000 and >= -0x8000_0000;

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        if (anchor.OpCode == OpCode.Call)
        {
            var callee = (MethodAnalysisContext)anchor.Operands[0];
            var product = (LocalVariable)anchor.Operands[1];
            if (!Split(anchor.Operands[2], anchor.Operands[3], out var n, out var multiplier))
                return false;
            return callee.Name == "MulHigh"
                ? RewriteSigned(anchor, product, n, multiplier, 64, context)
                : RewriteUnsigned(anchor, product, n, (ulong)multiplier, 64, context);
        }
        else
        {
            var product = (LocalVariable)anchor.Operands[0];
            if (!Split(anchor.Operands[1], anchor.Operands[2], out var n, out var multiplier))
                return false;
            if (LongMultiplyDividend(n, anchor, context) is { } dividend)
                return dividend.Unsigned
                    ? RewriteUnsigned(anchor, product, dividend.Value, (ulong)multiplier & 0xFFFF_FFFF, 32, context)
                    : RewriteSigned(anchor, product, dividend.Value, multiplier, 32, context);
            // the high word of the 64-bit product: p >> 32, alone or folded into the magic shift (p >> 32+s)
            return RewriteSigned(anchor, product, n, multiplier, 32, context) || RewriteUnsigned(anchor, product, n, (ulong)multiplier & 0xFFFF_FFFF, 32, context);
        }
    }

    // SMULL/UMULL retain the low-word snapshot and its explicit extension. Use the narrow
    // dividend for the managed division, but only substitute the original value when it was
    // already the same word type. An Int64 input can lose high bits and is not interchangeable.
    private static (IOperand Value, bool Unsigned)? LongMultiplyDividend(IOperand operand, Instruction anchor, MatchContext context)
    {
        if (operand is not LocalVariable local || context.MultiplyDefined.Contains(local)
            || !context.Definitions.TryGetValue(local,out var extension)
            || extension is not { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext wide, LocalVariable word, TypeAnalysisContext source] }
            || context.MultiplyDefined.Contains(word) || !context.Dominates(extension,anchor)) return null;
        var unsigned = source.FullName == "System.UInt32";
        if (source.FullName != (unsigned ? "System.UInt32" : "System.Int32")
            || wide.FullName != (unsigned ? "System.UInt64" : "System.Int64")
            || word.Type?.FullName != source.FullName) return null;
        IOperand dividend = word;
        if (context.Definitions.TryGetValue(word,out var truncation)
            && context.Dominates(truncation,extension)
            && truncation is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext target, LocalVariable original, TypeAnalysisContext { FullName: "System.Int64" }] }
            && target.FullName == source.FullName && original.Type?.FullName == source.FullName
            && !context.MultiplyDefined.Contains(original)
            && (!context.Definitions.TryGetValue(original,out var definition) || context.Dominates(definition,truncation)))
            dividend = original;
        return (dividend,unsigned);
    }

    // the dividend is a local, a field or an array element; the multiplier the immediate
    private static bool Split(IOperand a, IOperand b, out IOperand n, out long multiplier)
    {
        n = null!;
        multiplier = 0;
        if (a is not Immediate && b is Immediate ib) { n = a; multiplier = ib.Value; return true; }
        if (b is not Immediate && a is Immediate ia) { n = b; multiplier = ia.Value; return true; }
        return false;
    }

    // The lifter explicitly converts a shift input to the ARM register width. These conversions
    // are part of the multiply/shift idiom, not additional consumers of its intermediate values.
    private static LocalVariable? ShiftCastSource(LocalVariable local, MatchContext context) =>
        local.Register.Name == "SHIFTINPUT" && context.Definitions.TryGetValue(local, out var definition)
        && !context.MultiplyDefined.Contains(local)
        && definition is { OpCode: OpCode.Convert, Operands: [_, TypeAnalysisContext { FullName: "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" }, LocalVariable source] }
            ? source : null;

    private static List<Instruction> ShiftReaders(LocalVariable local, MatchContext context)
    {
        var readers = new List<Instruction>();
        foreach (var reader in context.DistinctReaders(local))
        {
            if (reader.Destination is LocalVariable converted && ReferenceEquals(ShiftCastSource(converted, context), local))
                readers.AddRange(context.DistinctReaders(converted));
            else readers.Add(reader);
        }
        return readers.Distinct().ToList();
    }

    private static Instruction? SoleReader(LocalVariable local, MatchContext context) =>
        ShiftReaders(local, context) is [var only] ? only : null;

    private static bool IsShiftOf(Instruction instruction, LocalVariable source, MatchContext context, out LocalVariable dest, out int amount)
    {
        dest = null!;
        amount = 0;
        if (instruction is { OpCode: OpCode.ShiftRight or OpCode.ShiftRightUnsigned, Operands: [LocalVariable d, LocalVariable s, Immediate { Value: var k }] } && (ReferenceEquals(s, source) || ShiftCastSource(s, context) is { } original && ReferenceEquals(original, source)))
        {
            dest = d;
            amount = (int)k;
            return true;
        }
        return false;
    }

    private static bool IsAddOf(Instruction instruction, LocalVariable x, IOperand y, MatchContext context, out LocalVariable dest)
    {
        dest = null!;
        if (instruction is not { OpCode: OpCode.Add, Operands: [LocalVariable d, var a, var b] })
            return false;
        if (ReferenceEquals(a, x) && Op.SameValue(b, y, context) || ReferenceEquals(b, x) && Op.SameValue(a, y, context))
        {
            dest = d;
            return true;
        }
        return false;
    }

    // p is the multiply-high (width 64) or the full 64-bit product of two 32-bit values (width 32)
    private bool RewriteSigned(Instruction anchor, LocalVariable p, IOperand n, long multiplier, int width, MatchContext context)
    {
        var chain = new List<Instruction> { anchor };
        var signBit = width - 1;
        var current = p;
        var highShiftDone = width == 64;
        var addedN = false;
        var subtractedN = false;
        var magicShift = 0;
        LocalVariable? quotient = null;

        // walk the single-reader chain: [>> 32] [+ n] [>> s] then (+ sign) where sign = t >> W-1 of the pre-shift or post-shift value
        for (var step = 0; step < 4 && quotient == null; step++)
        {
            var readers = ShiftReaders(current, context);
            if (readers.Count == 1)
            {
                var reader = readers[0];
                if (!highShiftDone && IsShiftOf(reader, current, context, out var high, out var by) && by >= 32)
                {
                    highShiftDone = true;
                    magicShift = by - 32;
                    chain.Add(reader);
                    current = high;
                    continue;
                }
                if (highShiftDone && !addedN && !subtractedN && magicShift == 0 && multiplier < 0 && IsAddOf(reader, current, n, context, out var corrected))
                {
                    addedN = true;
                    chain.Add(reader);
                    current = corrected;
                    continue;
                }
                if (highShiftDone && !addedN && !subtractedN && magicShift == 0 && multiplier > 0
                    && reader is { OpCode: OpCode.Subtract, Operands: [LocalVariable diff, LocalVariable minuend, var subtrahend] } && ReferenceEquals(minuend, current) && Op.SameValue(subtrahend, n, context))
                {
                    subtractedN = true;
                    chain.Add(reader);
                    current = diff;
                    continue;
                }
                if (highShiftDone && magicShift == 0 && IsShiftOf(reader, current, context, out var shifted, out var s) && s is >= 1 and < 32)
                {
                    magicShift = s;
                    chain.Add(reader);
                    current = shifted;
                    continue;
                }
                return false;
            }
            if (readers.Count > 2 && highShiftDone && !addedN && !subtractedN && magicShift == 0)
                return RewriteSharedSigned(anchor, chain, current, n, multiplier, width, context);
            if (readers.Count != 2)
                return false;
            // the rounding: sign = t >> W-1 (the sign bit as 0/1, from t or its shifted value), q = (t >> s) + sign
            var sign = readers.FirstOrDefault(r => IsShiftOf(r, current, context, out _, out var k) && k is 31 or 63);
            var other = readers.FirstOrDefault(r => !ReferenceEquals(r, sign));
            if (sign == null || other == null)
                return false;
            var signLocal = (LocalVariable)sign.Operands[0];
            if (IsShiftOf(other, current, context, out var q1, out var s2) && magicShift == 0 && (highShiftDone ? s2 is >= 1 and < 32 : s2 is >= 33 and < 64))
            {
                // t >> s and t >> W-1 side by side, then added (for a 32-bit product the high-word shift is folded into s)
                var sum = SoleReader(q1, context);
                if (sum == null || !ReferenceEquals(SoleReader(signLocal, context), sum) || !IsAddOf(sum, q1, signLocal, context, out var q))
                    return false;
                magicShift = highShiftDone ? s2 : s2 - 32;
                chain.Add(sign); chain.Add(other); chain.Add(sum);
                quotient = q;
                anchor = sum;
            }
            else if (highShiftDone && IsAddOf(other, current, signLocal, context, out var q) && ReferenceEquals(SoleReader(signLocal, context), other))
            {
                chain.Add(sign); chain.Add(other);
                quotient = q;
                anchor = other;
            }
            else
                return false;
        }
        if (quotient == null)
            return false;

        var divisor = MagicNumbers.SignedDivisor(multiplier, magicShift, width);
        if (divisor is not { } d || addedN != (d > 0 && multiplier < 0) || subtractedN != (d < 0 && multiplier > 0))
            return false;

        Commit(anchor, chain, quotient, n, new Immediate(d), context);
        return true;
    }

    // h feeds several quotients (the compiler shared the multiply-high between n / d1 and n / d2 with d2 = d1 * 2^k):
    // each (h >> s, h >> W-1, sum) triple is one division; all readers must pair up
    private static bool RewriteSharedSigned(Instruction anchor, List<Instruction> chain, LocalVariable h, IOperand n, long multiplier, int width, MatchContext context)
    {
        var readers = ShiftReaders(h, context);
        var groups = new List<(Instruction Sum, LocalVariable Quotient, int Shift, Instruction Q1, Instruction Sign)>();
        var consumed = new HashSet<Instruction>();
        foreach (var reader in readers)
        {
            if (!IsShiftOf(reader, h, context, out var q1, out var s) || s is < 1 or >= 32)
                continue;
            if (SoleReader(q1, context) is not { OpCode: OpCode.Add, Operands: [LocalVariable q, var a, var b] } sum)
                return false;
            var signLocal = ReferenceEquals(a, q1) ? b as LocalVariable : ReferenceEquals(b, q1) ? a as LocalVariable : null;
            if (signLocal == null || context.Definition(signLocal) is not { } sign || !IsShiftOf(sign, h, context, out _, out var k) || k is not (31 or 63) || !readers.Contains(sign) || SoleReader(signLocal, context) is not { } signReader || !ReferenceEquals(signReader, sum))
                return false;
            if (!consumed.Add(reader) || !consumed.Add(sign))
                return false;
            groups.Add((sum, q, s, reader, sign));
        }
        if (groups.Count == 0 || consumed.Count != readers.Count)
            return false;
        var divisors = new List<long>();
        foreach (var group in groups)
        {
            if (MagicNumbers.SignedDivisor(multiplier, group.Shift, width) is not { } d || multiplier < 0 != d < 0 && multiplier < 0)
                return false;
            // a wrapped-negative multiplier for a positive divisor needs the + n correction, which a shared h cannot have had
            if (d > 0 && multiplier < 0)
                return false;
            divisors.Add(d);
        }
        foreach (var instruction in chain)
        {
            instruction.OpCode = OpCode.Nop;
            instruction.SetOperands();
            context.Rewrote(instruction);
        }
        for (var i = 0; i < groups.Count; i++)
        {
            var (sum, quotient, _, q1, sign) = groups[i];
            foreach (var dead in new[] { q1, sign })
            {
                dead.OpCode = OpCode.Nop;
                dead.SetOperands();
                context.Rewrote(dead);
            }
            sum.OpCode = OpCode.Divide;
            sum.SetOperands(quotient, n, new Immediate(divisors[i]));
            if (context.TypeOf(n) is { } dividendType)
                Inference.IntegerResultRetyping.Set(quotient, dividendType, context);
            context.Rewrote(sum);
        }
        return true;
    }

    private bool RewriteUnsigned(Instruction anchor, LocalVariable p, IOperand n, ulong multiplier, int width, MatchContext context)
    {
        var chain = new List<Instruction> { anchor };
        var current = p;
        if (width == 32)
        {
            if (SoleReader(current, context) is not { } high || !IsShiftOf(high, current, context, out var h, out var by) || by < 32)
                return false;
            chain.Add(high);
            current = h;
            if (by > 32)
            {
                // p >> 32+s: the plain form with its shift folded in
                if (MagicNumbers.UnsignedDivisor(multiplier, by - 32, false, 32) is not { } dFolded)
                    return false;
                Commit(high, chain, h, n, new Immediate((long)dFolded), context, unsigned: true);
                return true;
            }
        }

        var readers = ShiftReaders(current, context);
        if (readers.Count == 1 && IsShiftOf(readers[0], current, context, out var q, out var s) && s >= 1)
        {
            if (MagicNumbers.UnsignedDivisor(multiplier, s, false, width) is not { } d)
                return false;
            chain.Add(readers[0]);
            Commit(readers[0], chain, q, n, new Immediate((long)d), context, unsigned: true);
            return true;
        }
        // the "add" form: t = n - h; t >>= 1; t += h; q = t >> s-1 (h is read by the subtraction and the addition)
        var reader = readers.FirstOrDefault(r => r.OpCode == OpCode.Subtract);
        if (readers.Count == 2 && reader is { OpCode: OpCode.Subtract, Operands: [LocalVariable t, var minuend, LocalVariable subtrahend] } && ReferenceEquals(subtrahend, current) && Op.SameValue(minuend, n, context)
            && SoleReader(t, context) is { } halve && IsShiftOf(halve, t, context, out var t2, out var one) && one == 1
            && SoleReader(t2, context) is { } sum && IsAddOf(sum, t2, current, context, out var t3) && readers.Contains(sum)
            && SoleReader(t3, context) is { } final && IsShiftOf(final, t3, context, out var qa, out var sa))
        {
            if (MagicNumbers.UnsignedDivisor(multiplier, sa + 1, true, width) is not { } d)
                return false;
            chain.Add(reader); chain.Add(halve); chain.Add(sum); chain.Add(final);
            Commit(final, chain, qa, n, new Immediate((long)d), context, unsigned: true);
            return true;
        }
        return false;
    }

    private static void Commit(Instruction last, List<Instruction> chain, LocalVariable quotient, IOperand n, Immediate divisor, MatchContext context, bool unsigned = false)
    {
        foreach (var instruction in chain)
        {
            if (ReferenceEquals(instruction, last))
                continue;
            instruction.OpCode = OpCode.Nop;
            instruction.SetOperands();
            context.Rewrote(instruction);
        }
        last.OpCode = unsigned ? OpCode.DivideUnsigned : OpCode.Divide;
        last.SetOperands(quotient, n, divisor);
        if (context.TypeOf(n) is { } dividendType)
            Inference.IntegerResultRetyping.Set(quotient, dividendType, context);
        context.Rewrote(last);
    }
}

/// <summary><c>(x &lt;&lt; k) + x</c> / <c>(x &lt;&lt; k) - x</c>: the multiply by 2^k ± 1 the optimizer split it into.</summary>
internal sealed class ShiftAddMultiply : Idiom
{
    public override string Name => "shift-add-multiply";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) => instruction is { OpCode: OpCode.Add or OpCode.Subtract, Operands: [LocalVariable, _, _] };

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var dest = (LocalVariable)anchor.Operands[0];
        var a = anchor.Operands[1];
        var b = anchor.Operands[2];
        // the shifted side; for a subtraction it must be the minuend
        if (Shifted(a, context) is { } left && Op.SameValue(left.Source, b, context))
            return Commit(anchor, dest, left, b, anchor.OpCode == OpCode.Add ? (1L << left.Amount) + 1 : (1L << left.Amount) - 1, context);
        if (Shifted(b, context) is { } right && Op.SameValue(right.Source, a, context))
            return Commit(anchor, dest, right, a, anchor.OpCode == OpCode.Add ? (1L << right.Amount) + 1 : 1 - (1L << right.Amount), context);
        return false;
    }

    private static (Instruction Shift, IOperand Source, int Amount)? Shifted(IOperand operand, MatchContext context)
    {
        if (operand is not LocalVariable local || context.DistinctReaders(local).Count != 1)
            return null;
        if (context.Definition(local) is { OpCode: OpCode.ShiftLeft, Operands: [LocalVariable d, var source, Immediate { Value: >= 1 and <= 30 and var k }] } shift && ReferenceEquals(d, local))
            return (shift, source, (int)k);
        return null;
    }

    private static bool Commit(Instruction anchor, LocalVariable dest, (Instruction Shift, IOperand Source, int Amount) shifted, IOperand source, long factor, MatchContext context)
    {
        shifted.Shift.OpCode = OpCode.Nop;
        shifted.Shift.SetOperands();
        context.Rewrote(shifted.Shift);
        anchor.OpCode = OpCode.Multiply;
        anchor.SetOperands(dest, source, new Immediate(factor));
        context.Rewrote(anchor);
        return true;
    }
}

/// <summary><c>n - (n / d) * d</c> is <c>n % d</c>.</summary>
internal sealed class RemainderFromQuotient : Idiom
{
    public override string Name => "remainder-from-quotient";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Subtract, Operands: [LocalVariable, _, LocalVariable] } or { OpCode: OpCode.Add, Operands: [LocalVariable, _, _] };

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var dest = (LocalVariable)anchor.Operands[0];
        var n = anchor.Operands[1];
        if (anchor.Operands[2] is not LocalVariable product)
        {
            // n + q*(-d) with the product first
            if (anchor.OpCode != OpCode.Add || anchor.Operands[1] is not LocalVariable swapped)
                return false;
            product = swapped;
            n = anchor.Operands[2];
        }
        if (context.DistinctReaders(product).Count != 1 || context.Definition(product) is not { OpCode: OpCode.Multiply, Operands: [LocalVariable pd, var qa, var qb] } multiply || !ReferenceEquals(pd, product))
            return false;
        var (quotient, factor) = qa is LocalVariable la && qb is Immediate ? (la, (Immediate)qb) : qb is LocalVariable lb && qa is Immediate ? (lb, (Immediate)qa) : (null, default);
        var divisor = anchor.OpCode == OpCode.Subtract ? factor : new Immediate(-factor.Value);
        if (quotient == null || context.Definition(quotient) is not { OpCode: OpCode.Divide, Operands: [LocalVariable qd, var dividend, Immediate d] } division || !ReferenceEquals(qd, quotient) || d != divisor)
            return false;
        if (!Op.SameValue(dividend, n, context))
            return false;

        multiply.OpCode = OpCode.Nop;
        multiply.SetOperands();
        context.Rewrote(multiply);
        anchor.OpCode = OpCode.Modulo;
        anchor.SetOperands(dest, n, divisor);
        if (context.TypeOf(n) is { } type)
            Inference.IntegerResultRetyping.Set(dest, type, context);
        context.Rewrote(anchor);
        // the quotient stays only if something else reads it
        if (context.DistinctReaders(quotient).Count == 0)
        {
            division.OpCode = OpCode.Nop;
            division.SetOperands();
            context.Rewrote(division);
        }
        return true;
    }
}


/// <summary>
/// Boolean algebra over comparisons, undoing the optimizer's (and an obfuscator's) decomposition of one compare
/// into flag arithmetic: <c>!(a &lt; k)</c> is <c>a &gt;= k</c>, <c>a - k == 0</c> is <c>a == k</c>,
/// <c>a &gt;= k || a == k</c> is <c>a &gt;= k</c>, <c>a &gt;= k &amp;&amp; a != k</c> is <c>a &gt; k</c>, and so on.
/// Floats are left alone (NaN breaks the complements).
/// </summary>
internal sealed class CompareSimplify : Idiom
{
    public override string Name => "compare-simplify";
    public override InstructionPattern Pattern { get; } = new();
    public override bool Anchors(Instruction instruction) =>
        instruction is { OpCode: OpCode.Not or OpCode.Or or OpCode.And or OpCode.CheckEqual or OpCode.CheckNotEqual, Operands: [LocalVariable, ..] };

    private static bool IsCompare(OpCode op) => op is >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual;

    private static OpCode Inverse(OpCode op) => op switch
    {
        OpCode.CheckEqual => OpCode.CheckNotEqual,
        OpCode.CheckNotEqual => OpCode.CheckEqual,
        OpCode.CheckGreater => OpCode.CheckLessOrEqual,
        OpCode.CheckLessOrEqual => OpCode.CheckGreater,
        OpCode.CheckLess => OpCode.CheckGreaterOrEqual,
        OpCode.CheckGreaterOrEqual => OpCode.CheckLess,
        OpCode.CheckGreaterUnsigned => OpCode.CheckLessOrEqualUnsigned,
        OpCode.CheckLessOrEqualUnsigned => OpCode.CheckGreaterUnsigned,
        OpCode.CheckLessUnsigned => OpCode.CheckGreaterOrEqualUnsigned,
        OpCode.CheckGreaterOrEqualUnsigned => OpCode.CheckLessUnsigned,
        _ => op,
    };

    private static bool IsFloat(IOperand operand, MatchContext context) =>
        operand is FloatLiteral or DoubleLiteral || context.TypeOf(operand)?.FullName is "System.Single" or "System.Double";

    // the single-reader compare a local holds
    private static Instruction? CompareOf(IOperand operand, MatchContext context) =>
        operand is LocalVariable local && context.DistinctReaders(local).Count == 1 && context.Definition(local) is { } d && IsCompare(d.OpCode)
        && d.Operands is [LocalVariable dd, var a, var b] && ReferenceEquals(dd, local) && !IsFloat(a, context) && !IsFloat(b, context) ? d : null;

    public override bool Rewrite(Instruction anchor, MatchContext context)
    {
        var dest = (LocalVariable)anchor.Operands[0];
        switch (anchor.OpCode)
        {
            // !(a < k) -> a >= k
            case OpCode.Not when CompareOf(anchor.Operands[1], context) is { } compare:
                return Replace(anchor, dest, Inverse(compare.OpCode), compare.Operands[1], compare.Operands[2], compare, context);

            // (a - k) == 0 -> a == k ; (a - k) != 0 -> a != k
            case OpCode.CheckEqual or OpCode.CheckNotEqual when anchor.Operands is [_, LocalVariable difference, Immediate { Value: 0 }]
                && context.DistinctReaders(difference).Count == 1
                && context.Definition(difference) is { OpCode: OpCode.Subtract, Operands: [LocalVariable dd, var a, var b] } subtract && ReferenceEquals(dd, difference)
                && !IsFloat(a, context) && !IsFloat(b, context):
                return Replace(anchor, dest, anchor.OpCode, a, b, subtract, context);

            // (a >= k || a == k) -> a >= k, (a < k || a == k) -> a <= k, (a > k || a == k) -> a >= k, (a <= k || a == k) -> a <= k
            // (a >= k && a != k) -> a > k, (a <= k && a != k) -> a < k, (a > k && a != k) -> a > k, (a < k && a != k) -> a < k
            case OpCode.Or or OpCode.And when CompareOf(anchor.Operands[1], context) is { } left && CompareOf(anchor.Operands[2], context) is { } right
                && Op.SameValue(left.Operands[1], right.Operands[1], context) && Op.SameValue(left.Operands[2], right.Operands[2], context):
            {
                var (ordered, equality) = left.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual ? (right, left) : (left, right);
                if (equality.OpCode is not (OpCode.CheckEqual or OpCode.CheckNotEqual) || ordered.OpCode is OpCode.CheckEqual or OpCode.CheckNotEqual)
                    return false;
                if (ordered.IntegerComparisonWidth != 0 && equality.IntegerComparisonWidth != 0
                    && ordered.IntegerComparisonWidth != equality.IntegerComparisonWidth)
                    return false;
                OpCode? merged = (anchor.OpCode, equality.OpCode, ordered.OpCode) switch
                {
                    (OpCode.Or, OpCode.CheckEqual, OpCode.CheckGreaterOrEqual or OpCode.CheckGreater) => OpCode.CheckGreaterOrEqual,
                    (OpCode.Or, OpCode.CheckEqual, OpCode.CheckLessOrEqual or OpCode.CheckLess) => OpCode.CheckLessOrEqual,
                    (OpCode.And, OpCode.CheckNotEqual, OpCode.CheckGreaterOrEqual or OpCode.CheckGreater) => OpCode.CheckGreater,
                    (OpCode.And, OpCode.CheckNotEqual, OpCode.CheckLessOrEqual or OpCode.CheckLess) => OpCode.CheckLess,
                    (OpCode.Or, OpCode.CheckNotEqual, OpCode.CheckGreater or OpCode.CheckLess) => OpCode.CheckNotEqual,
                    (OpCode.And, OpCode.CheckEqual, OpCode.CheckGreaterOrEqual or OpCode.CheckLessOrEqual) => OpCode.CheckEqual,
                    (OpCode.Or, OpCode.CheckEqual, OpCode.CheckGreaterOrEqualUnsigned or OpCode.CheckGreaterUnsigned) => OpCode.CheckGreaterOrEqualUnsigned,
                    (OpCode.Or, OpCode.CheckEqual, OpCode.CheckLessOrEqualUnsigned or OpCode.CheckLessUnsigned) => OpCode.CheckLessOrEqualUnsigned,
                    (OpCode.And, OpCode.CheckNotEqual, OpCode.CheckGreaterOrEqualUnsigned or OpCode.CheckGreaterUnsigned) => OpCode.CheckGreaterUnsigned,
                    (OpCode.And, OpCode.CheckNotEqual, OpCode.CheckLessOrEqualUnsigned or OpCode.CheckLessUnsigned) => OpCode.CheckLessUnsigned,
                    _ => null,
                };
                if (merged == null)
                    return false;
                return Replace(anchor, dest, merged.Value, ordered.Operands[1], ordered.Operands[2], ordered, context, equality);
            }
            default:
                return false;
        }
    }

    private static bool Replace(Instruction anchor, LocalVariable dest, OpCode opCode, IOperand a, IOperand b, Instruction consumed, MatchContext context, Instruction? alsoConsumed = null)
    {
        var comparisonWidth = consumed.OpCode == OpCode.Subtract ? consumed.IntegerArithmeticWidth : consumed.IntegerComparisonWidth;
        anchor.OpCode = opCode;
        anchor.IntegerComparisonWidth = comparisonWidth;
        anchor.SetOperands(dest, a, b);
        if (dest.Type == null)
            dest.Type = context.FindType("System.Boolean");
        context.Rewrote(anchor);
        foreach (var dead in new[] { consumed, alsoConsumed })
        {
            if (dead == null)
                continue;
            dead.OpCode = OpCode.Nop;
            dead.SetOperands();
            context.Rewrote(dead);
        }
        return true;
    }
}
