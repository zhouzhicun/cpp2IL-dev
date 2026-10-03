namespace Cpp2IL.Core.ISIL;

/// <summary>
/// Native lane shape. Null source lanes mean elementwise inputs; a lane index means broadcast.
/// FirstSourceIsScalar distinguishes a W-register bit pattern from a selected vector lane.
/// </summary>
public sealed record NativeSimdOperation(int LaneCount, int ElementBitWidth, int? FirstLane, int? SecondLane,
    bool FirstSourceIsScalar = false);
