using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// Stack slots addressed through a pointer register instead of sp: <c>p = &amp;stack_X (+ k); [p + m]</c> is the
/// slot at X + k + m. Every such access names the same local per slot, kept on the method so the passes agree.
/// </summary>
internal static class FrameSlots
{
    private const string CacheKey = "FrameSlotLocals";

    /// <summary>The stack offset a slot local's register name encodes (stack_-F0, stack_-F0_v3, stack_10).</summary>
    public static long? OffsetOf(LocalVariable slot) => OffsetOf(slot.Register);

    public static long? OffsetOf(Register slot)
    {
        var name = slot.Name;
        if (!name.StartsWith("stack_", StringComparison.Ordinal))
            return null;

        var versionAt = name.IndexOf("_v", 6, StringComparison.Ordinal);
        var offsetText = (versionAt < 0 ? name : name[..versionAt])["stack_".Length..];
        var negative = offsetText.StartsWith('-');
        if (!long.TryParse(negative ? offsetText[1..] : offsetText, System.Globalization.NumberStyles.HexNumber, null, out var value))
            return null;

        return negative ? -value : value;
    }

    /// <summary>The local standing for the slot <paramref name="offset"/> bytes past <paramref name="slot"/>.</summary>
    public static LocalVariable? At(MethodAnalysisContext method, LocalVariable slot, long offset)
    {
        if (OffsetOf(slot) is not { } slotOffset)
            return null;

        var target = slotOffset + offset;
        var key = target < 0 ? $"stack_-{-target:X}" : $"stack_{target:X}";

        var cache = method.GetExtraData<Dictionary<string, LocalVariable>>(CacheKey);
        if (cache == null)
        {
            cache = [];
            method.PutExtraData(CacheKey, cache);
        }

        if (!cache.TryGetValue(key, out var local))
            cache[key] = local = new LocalVariable($"frame_{(target < 0 ? "m" : "")}{Math.Abs(target):X}", new Register(null, key));
        return local;
    }
}
