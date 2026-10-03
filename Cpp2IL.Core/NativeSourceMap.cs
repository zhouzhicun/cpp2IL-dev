using System;
using System.Collections.Generic;
using System.IO;
using System.Linq;
using System.Security.Cryptography;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core;

/// <summary>Retain emission provenance, resolving tokens and IL offsets against the DLL actually written.</summary>
internal static class NativeSourceMap
{
    private const string Key = "CilNativeSourceMap";
    internal static void Capture(MethodAnalysisContext context, Dictionary<Instruction, List<CilInstruction>> generated)
        => context.PutExtraData(Key, generated.SelectMany(p => p.Value.Select(i => (Instruction: i, Address: p.Key.Address)))
            .ToDictionary(p => p.Instruction, p => p.Address, (IEqualityComparer<CilInstruction>)ReferenceEqualityComparer.Instance));

    internal static void Write(ApplicationAnalysisContext app, string dllPath)
    {
        var assembly = app.Assemblies.FirstOrDefault(a => a.GetExtraData<AssemblyDefinition>("AsmResolverAssembly")?.ManifestModule?.Name == Path.GetFileName(dllPath));
        if (assembly == null) return;
        var contexts = assembly.Types.SelectMany(t => t.Methods).Where(m => m.GetExtraData<Dictionary<CilInstruction, ulong>>(Key) != null).ToArray();
        if (contexts.Length == 0) return;
        var saved = ModuleDefinition.FromFile(dllPath);
        var types = saved.GetAllTypes().ToDictionary(t => t.FullName);
        using var writer = new StreamWriter(dllPath + ".native-map.tsv");
        using var sha = SHA256.Create();
        writer.WriteLine("# dll_sha256=" + BitConverter.ToString(sha.ComputeHash(File.ReadAllBytes(dllPath))).Replace("-", "").ToLowerInvariant());
        writer.WriteLine("method_token\til_offset\tnative_va\tprecision\tmethod_va\tmethod");
        foreach (var context in contexts)
        {
            var original = context.GetExtraData<MethodDefinition>("AsmResolverMethod")!;
            if (original?.CilMethodBody == null || !types.TryGetValue(original.DeclaringType!.FullName, out var type)) continue;
            var ordinal = original.DeclaringType.Methods.IndexOf(original);
            if (ordinal < 0 || ordinal >= type.Methods.Count) continue;
            var method = type.Methods[ordinal];
            if (method.Name != original.Name || method.Signature?.ToString() != original.Signature?.ToString()
                || method.CilMethodBody == null) continue;
            var before = original.CilMethodBody.Instructions;
            var after = method.CilMethodBody.Instructions;
            if (before.Count != after.Count || before.Where((i, n) => i.OpCode.Code != after[n].OpCode.Code).Any())
                throw new InvalidOperationException("CIL changed during serialization; native source map cannot be trusted: " + method.FullName);
            var map = context.GetExtraData<Dictionary<CilInstruction, ulong>>(Key)!;
            for (var n = 0; n < after.Count; n++)
            {
                var address = map.TryGetValue(before[n], out var value) ? value : 0;
                writer.WriteLine($"{method.MetadataToken.ToUInt32():X8}\t{after[n].Offset:X4}\t{(address != 0 ? address : context.UnderlyingPointer):X}\t{(address != 0 ? "instruction" : "method-only/synthetic")}\t{context.UnderlyingPointer:X}\t{context.FullNameWithSignature.Replace('\t', ' ').Replace('\n', ' ')}");
            }
        }
    }
}
