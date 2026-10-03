using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>A scalar value copy preserves bits; numeric conversion is the separate ISIL Convert operation.</summary>
internal static class ScalarBitcastEmission
{
    public static bool TryEmit(MethodDefinition method, TypeAnalysisContext? source, TypeAnalysisContext? target)
    {
        if (source is { IsEnumType: true }) source = source.EnumUnderlyingType;
        if (target is { IsEnumType: true }) target = target.EnumUnderlyingType;
        var from = Kind(source); var to = Kind(target);
        if (from == 0 || to == 0 || from == to || System.Math.Abs(from) != System.Math.Abs(to)) return false;
        var types = method.DeclaringModule!.CorLibTypeFactory;
        var scratch = new CilLocalVariable(from switch
        {
            4 => types.Int32, 8 => types.Int64, -4 => types.Single, _ => types.Double,
        });
        var body = method.CilMethodBody!;
        body.LocalVariables.Add(scratch);
        body.Instructions.Add(CilOpCodes.Stloc, scratch);
        body.Instructions.Add(CilOpCodes.Ldloca, scratch);
        body.Instructions.Add(to switch
        {
            4 => CilOpCodes.Ldind_I4, 8 => CilOpCodes.Ldind_I8, -4 => CilOpCodes.Ldind_R4, _ => CilOpCodes.Ldind_R8,
        });
        return true;
    }

    private static int Kind(TypeAnalysisContext? type) => type?.FullName switch
    {
        "System.Int32" or "System.UInt32" => 4,
        "System.Int64" or "System.UInt64" => 8,
        "System.Single" => -4,
        "System.Double" => -8,
        _ => 0,
    };
}
