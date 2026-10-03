using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Analysis.Unity;

public sealed record AccessorFieldProof(FieldAnalysisContext Field, long Offset, int Width, bool IsWrite,
    IReadOnlyList<ulong> EvidenceAddresses);

internal static class Arm64AccessorProof
{
    internal static AccessorFieldProof? Describe(MethodAnalysisContext method, bool write,
        TypeMemoryLayout layout, IReadOnlyList<Arm64Instruction> body)
    {
        if (layout.PointerSize != 8 || layout.IsVariableSize || method.IsStatic || method.IsVirtual
            || !ReferenceTypeConstraints.Same(layout.Type, method.DeclaringType)
            || method.Parameters.Count != (write ? 1 : 0) || write && !method.IsVoid
            || body.Count != 2 || body[1].Address != body[0].Address + 4
            || body[1].Mnemonic != Arm64Mnemonic.RET
            || !(body[1].Op0Kind == Arm64OperandKind.None || body[1].Op0Reg == Arm64Register.X30)) return null;
        var access = body[0];
        if (write ? access.Mnemonic is not (Arm64Mnemonic.STR or Arm64Mnemonic.STUR)
                  : access.Mnemonic is not (Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR)) return null;
        if (access.MemBase != Arm64Register.X0 || access.MemIndexMode != Arm64MemoryIndexMode.Offset
            || access.MemAddendReg != Arm64Register.INVALID || access.MemOffset < 0
            || layout.InstanceFields.Any(f => f.Offset is null or < 0 || f.Size is null or <= 0)) return null;
        var candidates = layout.InstanceFields.Where(f => access.MemOffset >= f.Offset
            && access.MemOffset - f.Offset < f.Size).ToArray();
        if (candidates.Length != 1 || candidates[0].Offset != access.MemOffset) return null;
        var field = candidates[0];
        var type = write ? method.Parameters[0].ParameterType : method.ReturnType;
        if (!ReferenceTypeConstraints.Same(type, field.FieldType)) return null;
        var (register, width) = type.FullName switch
        {
            "System.Single" => (Arm64Register.S0, 4),
            "System.Double" => (Arm64Register.D0, 8),
            "System.Int32" or "System.UInt32" => (write ? Arm64Register.W1 : Arm64Register.W0, 4),
            "System.Int64" or "System.UInt64" => (write ? Arm64Register.X1 : Arm64Register.X0, 8),
            _ => (Arm64Register.INVALID, 0)
        };
        if (!type.IsValueType && type is not (WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext))
            (register, width) = (write ? Arm64Register.X1 : Arm64Register.X0, 8);
        // A complete non-HFA eight-byte value is returned in X0. The exact
        // native body and metadata size prove the whole field, including unions.
        if (!write && width == 0 && type.IsValueType && !type.HasAnyGenericParameters()
            && type is not (WrappedTypeAnalysisContext or GenericParameterTypeAnalysisContext)
            && Arm64HfaLayout.Get(type) == null && TypeSizes.UnboxedSize(type, 8) == 8)
            (register, width) = (Arm64Register.X0, 8);
        if (width == 0 || field.Size != width || access.Op0Reg != register) return null;
        return new(field.Field, access.MemOffset, width, write, new[] { body[0].Address, body[1].Address });
    }
}
