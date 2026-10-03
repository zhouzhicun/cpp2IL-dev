namespace Cpp2IL.Core.ISIL;

/// <summary>A byte range of a wider native transfer, not a scalar GP/FP access.</summary>
public sealed record NativeMemoryLane(int TransferByteCount, int Offset, int ByteCount, bool Ordered);
