namespace Cpp2IL.Core.ISIL;

/// <summary>A captured native stack transfer, relative to SP at the call. Its value follows the GP/FP banks.</summary>
public sealed record NativeStackArgument(long Offset, int ByteCount, int RegisterWidth, bool Floating);
