using System;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Analysis.Unity;

namespace Cpp2IL.Core.Analysis.HighLevel;

[Flags]
public enum HighEffects { None=0, ReadMemory=1, WriteMemory=2, Call=4, MayThrow=8, Unknown=16 }
public enum HighValueKind { Local, Integer, Float, String, Field, ArrayElement, ArrayLength, Address, Call, Binary, Unary, Convert, Unsupported }
public enum HighStatementKind { Assign, Evaluate, Return, Jump, ConditionalJump, Nop, Unsupported }
public sealed record HighLocal(int Id, string Name, TypeAnalysisContext? Type, int ParameterIndex, bool IsThis);
public sealed record HighEvidence(ulong Address, OpCode OriginalOp, int IntegerWidth, int ComparisonWidth, int FloatWidth,
    int MemoryWidth, int IntegerMoveWidth, int FloatMoveWidth, int BitMoveWidth, string NativeDetails,
    int ShiftWidth, bool SpecialTransfer, bool GenericVirtualDispatch);
public sealed record HighValue(HighValueKind Kind, TypeAnalysisContext? Type, HighEffects Effects, IReadOnlyList<HighValue> Arguments)
{
    public HighLocal? Local { get; init; }
    public long Integer { get; init; }
    public double Floating { get; init; }
    public string? Text { get; init; }
    public FieldAnalysisContext? Field { get; init; }
    public MethodAnalysisContext? Method { get; init; }
    public UnityAccessorMapping? Accessor { get; init; }
    public OpCode Operation { get; init; }
}
public sealed record HighStatement(HighStatementKind Kind, HighEvidence Evidence, HighValue? Target, HighValue? Value,
    int? BranchTarget, HighEffects Effects);
public sealed record HighBlock(int Id, IReadOnlyList<int> Successors, IReadOnlyList<HighStatement> Statements);
public sealed record HighDiagnostic(ulong Address, string Reason);
public sealed record HighLevelMethod(MethodAnalysisContext Method, int EntryBlock, IReadOnlyList<HighLocal> Locals,
    IReadOnlyList<HighBlock> Blocks, IReadOnlyList<HighDiagnostic> Diagnostics);
