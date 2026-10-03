using System;
using Cpp2IL.Core.ISIL;
using Disarm;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>Read exactly the native transfer width, then apply its register extension.</summary>
internal static class Arm64ConstantLoad
{
    internal static IOperand? Read(ReadOnlySpan<byte> littleEndianBytes,Arm64Instruction instruction)
    {
        if(Arm64MemoryAccessWidth.Describe(instruction) is not { } access || access.Ordered
            || littleEndianBytes.Length<access.ByteCount) return null;
        var data=littleEndianBytes[..access.ByteCount];
        if(access.Floating)
            return access.ByteCount==4 ? new FloatLiteral(BitConverter.ToSingle(data)) : new DoubleLiteral(BitConverter.ToDouble(data));
        long bits=access.ByteCount switch
        {
            1=>access.Signed?(sbyte)data[0]:data[0],
            2=>access.Signed?BitConverter.ToInt16(data):BitConverter.ToUInt16(data),
            4=>access.Signed?BitConverter.ToInt32(data):BitConverter.ToUInt32(data),
            8=>BitConverter.ToInt64(data),
            _=>throw new InvalidOperationException("Invalid scalar native width.")
        };
        return new Immediate(access.RegisterWidth==32?unchecked((uint)bits):bits);
    }
}
