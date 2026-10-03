using System;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class ScalarMemoryEmission
{
    public static void Emit(Instruction instruction, CilInstructionCollection il,
        Action<IOperand, TypeAnalysisContext?> load, Action<IOperand, TypeAnalysisContext> store)
    {
        var read = instruction.OpCode == OpCode.ReadMemory;
        var access = instruction.NativeMemoryAccess ?? throw new InvalidOperationException("Scalar memory operation lacks native evidence.");
        var view = (TypeAnalysisContext)instruction.Operands[read ? 1 : 0];
        var memory = (MemoryOperand)instruction.Operands[read ? 2 : 1];
        if (!read && ReferenceMemoryRecovery.IsReference(view))
        {
            if (memory is not { Base: LocalVariable { Type: ByRefTypeAnalysisContext }, Index: null, Scale: 0, Addend: 0 }
                || access.Floating || access.Signed || access.ByteCount is not (4 or 8) || access.RegisterWidth != access.ByteCount * 8)
                throw new InvalidOperationException("Managed reference store lacks a whole byref access.");
            load(memory.Base, null);
            load(instruction.Operands[2], view);
            if (access.Ordered) il.Add(CilOpCodes.Volatile);
            il.Add(CilOpCodes.Stind_Ref);
            return;
        }
        load(memory.Base!, null);
        if (memory.Addend != 0)
        {
            il.Add(CilOpCodes.Ldc_I8, memory.Addend);
            il.Add(CilOpCodes.Conv_I);
            il.Add(CilOpCodes.Add);
        }
        var value = instruction.Operands[read ? 0 : 2];
        var actualType = value switch
        {
            LocalVariable local => local.Type,
            FieldReference field => field.Field.FieldType,
            _ => view,
        };
        var floatView = (read ? view : actualType)?.FullName;
        var floating = access.ByteCount == 4 && floatView == "System.Single"
            || access.ByteCount == 8 && floatView == "System.Double";
        if (!read)
        {
            load(value, actualType);
            if (!floating)
                il.Add(access.ByteCount <= 4 ? CilOpCodes.Conv_I4 : CilOpCodes.Conv_U8);
        }
        // Byte-buffer addresses have no stronger alignment proof. Acquire/release accesses retain ordering.
        il.Add(CilOpCodes.Unaligned, (byte)1);
        if (access.Ordered) il.Add(CilOpCodes.Volatile);
        il.Add((read, access.ByteCount, floating, access.Signed) switch
        {
            (true, 1, _, true) => CilOpCodes.Ldind_I1,
            (true, 1, _, false) => CilOpCodes.Ldind_U1,
            (true, 2, _, true) => CilOpCodes.Ldind_I2,
            (true, 2, _, false) => CilOpCodes.Ldind_U2,
            (true, 4, true, _) => CilOpCodes.Ldind_R4,
            (true, 8, true, _) => CilOpCodes.Ldind_R8,
            (true, 4, false, _) => CilOpCodes.Ldind_I4,
            (true, 8, false, _) => CilOpCodes.Ldind_I8,
            (false, 1, _, _) => CilOpCodes.Stind_I1,
            (false, 2, _, _) => CilOpCodes.Stind_I2,
            (false, 4, true, _) => CilOpCodes.Stind_R4,
            (false, 8, true, _) => CilOpCodes.Stind_R8,
            (false, 4, false, _) => CilOpCodes.Stind_I4,
            (false, 8, false, _) => CilOpCodes.Stind_I8,
            _ => throw new InvalidOperationException("Unsupported native scalar width."),
        });
        if (!read) return;
        if (access.RegisterWidth == 64 && access.ByteCount < 8)
            il.Add(access.Signed ? CilOpCodes.Conv_I8 : CilOpCodes.Conv_U8);
        if (view.FullName is "System.IntPtr" or "System.UIntPtr") il.Add(CilOpCodes.Conv_U);
        store(value, view);
    }
}
