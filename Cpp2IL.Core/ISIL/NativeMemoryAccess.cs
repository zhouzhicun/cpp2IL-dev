namespace Cpp2IL.Core.ISIL;

/// <summary>Machine transfer evidence, independent of an address's managed pointee or storage origin.</summary>
public sealed record NativeMemoryAccess(int ByteCount, int RegisterWidth, bool Signed, bool Floating, bool Ordered);
