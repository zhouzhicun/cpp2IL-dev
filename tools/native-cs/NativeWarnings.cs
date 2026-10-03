using System.Globalization;
using System.Reflection.Metadata.Ecma335;
using System.Security.Cryptography;
using System.Text.RegularExpressions;
using ICSharpCode.Decompiler.CSharp;
using ICSharpCode.Decompiler.IL;
using ICSharpCode.Decompiler.IL.Transforms;

namespace Cpp2IL.NativeDiagnostics;

public sealed class NativeWarnings : IILTransform
{
    private readonly Dictionary<(int Token, int Offset), (string Address, string Precision)> map = [];
    private static readonly Regex Pattern = new(@"\b(IL_([0-9a-fA-F]+)): (.*)", RegexOptions.Compiled);
    public NativeWarnings(string dll, string mapFile)
    {
        var lines = File.ReadAllLines(mapFile);
        var expected = "# dll_sha256=" + Convert.ToHexString(SHA256.HashData(File.ReadAllBytes(dll))).ToLowerInvariant();
        if (lines.Length < 2 || lines[0] != expected) throw new InvalidDataException("Native map does not match this DLL: " + mapFile);
        foreach (var line in lines.Skip(2))
        {
            var p = line.Split('\t');
            map.Add((int.Parse(p[0], NumberStyles.HexNumber), int.Parse(p[1], NumberStyles.HexNumber)), (p[2], p[3]));
        }
    }
    public string Annotate(int token, string warning) => Pattern.Replace(warning, m => {
        var offset = int.Parse(m.Groups[2].Value, NumberStyles.HexNumber);
        var location = map.TryGetValue((token, offset), out var origin)
            ? "0x" + origin.Address + (origin.Precision == "instruction" ? "" : " (method-only/synthetic)")
            : "unknown (no emitted instruction mapping)";
        return $"{m.Groups[1].Value} => offset: {location};   {m.Groups[3].Value}";
    });
    public void Run(ILFunction function, ILTransformContext context)
    {
        var token = MetadataTokens.GetToken(function.Method.MetadataToken);
        for (var n = 0; n < function.Warnings.Count; n++) function.Warnings[n] = Annotate(token, function.Warnings[n]);
    }
    public void Install(CSharpDecompiler decompiler)
    {
        // Annotate before iterator/async transformations transfer warnings to their wrapper.
        decompiler.ILTransforms.Insert(0, this);
        decompiler.ILTransforms.Add(this);
    }
}
