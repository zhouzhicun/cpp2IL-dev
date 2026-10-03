namespace Cpp2IL.Core.InstructionSets;

/// <summary>The halfword selector comes from the encoding, never from the value's set bits.</summary>
internal static class Arm64MoveWide
{
    internal static bool TryDecode(uint word,out int operation,out int width,out int shift,out ulong chunk)
    {
        operation=(int)((word>>29)&3);width=(word&0x80000000U)!=0?64:32;
        shift=(int)((word>>21)&3)*16;chunk=(ulong)((word>>5)&0xFFFF)<<shift;
        return (word&0x1F800000U)==0x12800000U && operation!=1 && shift<width;
    }
    internal static long Replace(long previous, int width, int shift, ulong chunk)
    {
        var value=((ulong)previous & ~(0xFFFFUL<<shift)) | chunk;
        return unchecked((long)(width==32?value&uint.MaxValue:value));
    }
}
