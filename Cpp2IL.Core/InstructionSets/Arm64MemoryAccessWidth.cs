using Disarm;
using Disarm.InternalDisassembly;
using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.InstructionSets;

internal static class Arm64MemoryAccessWidth
{
    public static NativeMemoryAccess? Describe(Arm64Instruction instruction)
    {
        var bytes = Of(instruction);
        if (bytes == 0) return null;
        var (width, floating) = instruction.Op0Reg switch
        {
            >= Arm64Register.W0 and <= Arm64Register.W31 => (32, false),
            >= Arm64Register.X0 and <= Arm64Register.X31 => (64, false),
            >= Arm64Register.S0 and <= Arm64Register.S31 => (32, true),
            >= Arm64Register.D0 and <= Arm64Register.D31 => (64, true),
            _ => (0, false),
        };
        if (width == 0) return null; // Split SIMD lanes are not scalar transfers.
        var signed = instruction.Mnemonic is Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDURSB
            or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDURSH or Arm64Mnemonic.LDRSW
            or Arm64Mnemonic.LDURSW or Arm64Mnemonic.LDPSW;
        var ordered = instruction.Mnemonic is Arm64Mnemonic.LDAR or Arm64Mnemonic.LDARB or Arm64Mnemonic.LDARH
            or Arm64Mnemonic.STLR or Arm64Mnemonic.STLRB or Arm64Mnemonic.STLRH;
        return new(bytes, width, signed, floating, ordered);
    }

    // Quad accesses are lifted as separate eight-byte lanes; pair accesses as one move per register.
    public static int Of(Arm64Instruction instruction) => instruction.Mnemonic switch
    {
        Arm64Mnemonic.LDRB or Arm64Mnemonic.LDRSB or Arm64Mnemonic.LDURB or Arm64Mnemonic.LDURSB
            or Arm64Mnemonic.LDARB or Arm64Mnemonic.STRB or Arm64Mnemonic.STURB or Arm64Mnemonic.STLRB => 1,
        Arm64Mnemonic.LDRH or Arm64Mnemonic.LDRSH or Arm64Mnemonic.LDURH or Arm64Mnemonic.LDURSH
            or Arm64Mnemonic.LDARH or Arm64Mnemonic.STRH or Arm64Mnemonic.STURH or Arm64Mnemonic.STLRH => 2,
        Arm64Mnemonic.LDRSW or Arm64Mnemonic.LDURSW or Arm64Mnemonic.LDPSW => 4,
        Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDAR or Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP
            or Arm64Mnemonic.STR or Arm64Mnemonic.STUR or Arm64Mnemonic.STLR or Arm64Mnemonic.STP or Arm64Mnemonic.STNP => instruction.Op0Reg switch
            {
                >= Arm64Register.W0 and <= Arm64Register.W31 => 4,
                >= Arm64Register.S0 and <= Arm64Register.S31 => 4,
                _ => 8
            },
        _ => 0
    };
}
