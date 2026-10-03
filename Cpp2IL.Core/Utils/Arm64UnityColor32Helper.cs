using System;
using System.Buffers.Binary;
using System.Collections.Concurrent;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Security.Cryptography;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// One fully checked compiler lowering of Unity Color -> Color32. The entire body, all branches,
/// constants, register dependencies and packing instructions must match; only BL relocations vary.
/// Keep the original Unity operator, including its Mathf.Round semantics, rather than substituting Math.Round.
/// </summary>
internal static class Arm64UnityColor32Helper
{
    internal const int ByteLength = 708;
    private const string NormalizedHash = "722e032d4d3f0b799d4a06ea6583bb515a4bfb0a7ba84f40901991267c3f05ff";
    private static readonly int[] Calls = [16, 53, 90, 127];
    private sealed record Entry(MethodAnalysisContext? Method);
    private static readonly ConditionalWeakTable<ApplicationAnalysisContext, ConcurrentDictionary<ulong, Entry>> Cache = new();

    internal static MethodAnalysisContext? Find(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary.PointerSizeBytes != 8 || !app.Binary.IsLittleEndian || app.UnityVersion.ToString() != "2022.3.62f2") return null;
        return Cache.GetOrCreateValue(app).GetOrAdd(address, at => new Entry(Resolve(at))).Method;
        MethodAnalysisContext? Resolve(ulong at)
        {
            if (app.MethodsByAddress.ContainsKey(at) || !app.Binary.TryMapVirtualAddressToRaw(at, out var raw) || raw < 0 || raw + ByteLength > app.Binary.RawLength) return null;
            var code = app.Binary.GetRawBinaryContent().Slice((int)raw, ByteLength);
            if (BinaryPrimitives.ReadUInt32LittleEndian(code) != 0x6DBD2BEBU || !Matches(code, at, target => Arm64ImportResolver.GetImportName(app, target))) return null;
            var frames = ElfUnwindIndex.GetOrCreate(app).Covering(at);
            if (frames.Count > 0 && (frames.Count != 1 || frames[0].Start != at || frames[0].End != at + ByteLength)) return null;
            var color32 = app.AllTypes.FirstOrDefault(t => t.FullName == "UnityEngine.Color32");
            var method = color32?.Methods.FirstOrDefault(m => m.IsStatic && m.Name == "op_Implicit" && m.ReturnType.FullName == "UnityEngine.Color32"
                && m.Parameters is [{ ParameterType.FullName: "UnityEngine.Color" }]);
            if (method == null || TypeSizes.UnboxedSize(method.ReturnType, 8) != 4 || Arm64HfaLayout.Get(method.Parameters[0].ParameterType)?.Count != 4) return null;
            Logging.Logger.VerboseNewline($"Proved Color32 conversion helper [0x{at:X},0x{at + ByteLength:X}); full lowering and four modf imports match Unity metadata.", "NativeSemanticHelper");
            return method;
        }
    }

    internal static bool Matches(ReadOnlySpan<byte> code, ulong start, Func<ulong, string?> importName)
    {
        if (code.Length != ByteLength) return false;
        var normalized = code.ToArray();
        foreach (var index in Calls)
        {
            var word = BinaryPrimitives.ReadUInt32LittleEndian(code.Slice(index * 4, 4));
            if ((word & 0xFC000000U) != 0x94000000U) return false;
            var displacement = ((int)(word << 6) >> 6) * 4L;
            var target = unchecked((ulong)((long)start + index * 4 + displacement));
            if (importName(target) != "modf") return false;
            BinaryPrimitives.WriteUInt32LittleEndian(normalized.AsSpan(index * 4, 4), 0x94000000U);
        }
        using var sha = SHA256.Create();
        return BitConverter.ToString(sha.ComputeHash(normalized)).Replace("-", "").ToLowerInvariant() == NormalizedHash;
    }
}
