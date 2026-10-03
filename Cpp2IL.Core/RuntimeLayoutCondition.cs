using System;

namespace Cpp2IL.Core;

/// <summary>A runtime predicate over real fields, not an invented offset for a missing field.
/// Unknown reads stay unknown. Evaluation describes a supplied runtime snapshot; it does not
/// assume that mutable initialization flags have a constant value in the input binary.</summary>
public abstract record RuntimeLayoutCondition
{
    public abstract bool? Evaluate(Func<int, int, ulong?> read);

    public sealed record NonZero(int Offset, int Width, ulong Mask) : RuntimeLayoutCondition
    {
        public override bool? Evaluate(Func<int, int, ulong?> read)
            => read(Offset, Width) is { } value ? (value & Mask) != 0 : null;
    }

    public sealed record Not(RuntimeLayoutCondition Value) : RuntimeLayoutCondition
    {
        public override bool? Evaluate(Func<int, int, ulong?> read)
            => Value.Evaluate(read) is { } value ? !value : null;
    }

    public sealed record And(RuntimeLayoutCondition Left, RuntimeLayoutCondition Right) : RuntimeLayoutCondition
    {
        public override bool? Evaluate(Func<int, int, ulong?> read)
        {
            var left = Left.Evaluate(read);
            if (left == false) return false;
            var right = Right.Evaluate(read);
            return right == false ? false : left == true && right == true ? true : null;
        }
    }

    public sealed record Or(RuntimeLayoutCondition Left, RuntimeLayoutCondition Right) : RuntimeLayoutCondition
    {
        public override bool? Evaluate(Func<int, int, ulong?> read)
        {
            var left = Left.Evaluate(read);
            if (left == true) return true;
            var right = Right.Evaluate(read);
            return right == true ? true : left == false && right == false ? false : null;
        }
    }
}
