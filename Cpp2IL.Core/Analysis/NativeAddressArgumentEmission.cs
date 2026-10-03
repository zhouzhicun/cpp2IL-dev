using System;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Analysis;

/// <summary>Keep an explicit managed storage address alive while a native-pointer parameter consumes it.</summary>
internal static class NativeAddressArgumentEmission
{
    internal static CilLocalVariable? TryEmit(IOperand argument, TypeAnalysisContext parameter,
        MethodDefinition method, Action<IOperand> load)
    {
        if (parameter is not PointerTypeAnalysisContext && parameter.FullName is not ("System.IntPtr" or "System.UIntPtr")) return null;
        var element = argument switch
        {
            AddressOf { Target: LocalVariable local } => local.Type,
            AddressOf { Target: FieldReference field } => field.Field.FieldType,
            AddressOf { Target: ArrayAccess { Array.Type: SzArrayTypeAnalysisContext array } } => array.ElementType,
            LocalVariable { Type: ByRefTypeAnalysisContext reference } => reference.ElementType,
            _ => null
        };
        if (element == null || element is ByRefTypeAnalysisContext || element.FullName == "System.Void") return null;
        var body = method.CilMethodBody!;
        var pinned = new CilLocalVariable(new PinnedTypeSignature(element.ToTypeSignature().MakeByReferenceType()));
        body.LocalVariables.Add(pinned);
        load(argument);
        body.Instructions.Add(CilOpCodes.Stloc, pinned);
        body.Instructions.Add(CilOpCodes.Ldloc, pinned);
        body.Instructions.Add(CilOpCodes.Conv_U);
        return pinned;
    }

    internal static void Release(CilLocalVariable pinned, CilInstructionCollection il)
    {
        // The fixed scope ends after the call. Clearing its pin must not consume a returned value
        // already on the evaluation stack. Exceptional exits retain a safe, possibly longer pin.
        il.Add(CilOpCodes.Ldc_I4_0);
        il.Add(CilOpCodes.Conv_U);
        il.Add(CilOpCodes.Stloc, pinned);
    }
}
