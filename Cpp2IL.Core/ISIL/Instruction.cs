using System;
using System.Collections.Generic;
using System.Diagnostics.CodeAnalysis;
using System.Linq;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.ISIL;

public class Instruction : IOperand
{
    internal Analysis.Pipeline.InstructionEvidenceArchive? EvidenceArchive;
    public int Index;

    /// <summary>The virtual address of the machine instruction this was lifted from; 0 for instructions the analysis synthesised.</summary>
    public ulong Address;

    /// <summary>Register width of a native shift; zero for width inferred from managed operands.</summary>
    public int IntegerShiftWidth;
    /// <summary>Machine operand width for a comparison, independent of the Boolean result.</summary>
    public int IntegerComparisonWidth;
    /// <summary>Native result width of integer arithmetic/bitwise operations; zero when no machine-width proof survives.</summary>
    public int IntegerArithmeticWidth;
    /// <summary>Native scalar FP arithmetic width; preserves its domain before managed type inference.</summary>
    public int FloatingArithmeticWidth;
    /// <summary>Scalar FP register copy width; an S write clears the other SIMD lanes.</summary>
    public int FloatingMoveWidth;
    /// <summary>Width of a complete native SIMD register copy, independent of its scalar interpretation.</summary>
    public int SimdMoveWidth;
    /// <summary>Width of a native integer register MOV; zero for synthetic copies or other move kinds.</summary>
    public int IntegerMoveWidth;
    /// <summary>Width of an ARM64 GP-to-scalar-FP FMOV, a bit transfer rather than a numeric cast.</summary>
    public int IntegerToFloatBitMoveWidth;

    /// <summary>Byte size of a complete managed value defined by a hidden return, value constructor, or proven whole copy.</summary>
    public long AggregateStoreSize;
    /// <summary>SSA versions of frame cells implicitly written by this whole-value store.
    /// These are definitions, not extra CIL operands. Interior reads keep their actual producer live.</summary>
    internal List<Register>? AggregateFrameDefinitions;
    /// <summary>Explicit aggregate components are captured values; do not rematerialize reads of their former owners.</summary>
    public bool PreserveAggregateLanes;
    /// <summary>A whole-value Move also carries the low eight-byte lane of a proven integer-pair return.</summary>
    public TypeAnalysisContext? IntegerAggregateLowLaneType;
    /// <summary>The native pair-return producer of this low-lane snapshot. Its managed type may resolve in a later round.</summary>
    public Instruction? IntegerAggregateReturnCall;
    /// <summary>Bytes transferred by this native memory move (one lane for split SIMD/pair accesses).</summary>
    public int MemoryAccessSize;
    public NativeMemoryAccess? NativeMemoryAccess;
    /// <summary>Range provenance when a wider native access was split into separate ISIL moves.</summary>
    public NativeMemoryLane? NativeMemoryLane;
    public NativeSimdOperation? NativeSimdOperation;
    /// <summary>A committed complete read at the same program point represents this
    /// read's observable effects. Native operands remain available to other consumers.</summary>
    internal Instruction? ReadEffectsRepresentedBy;

    /// <summary>Native call-site evidence established before lifting; not a managed pointee type.</summary>
    public string? ResolvedCallName;
    public MethodAnalysisContext? PreResolvedMethod;
    public Utils.NativeCallPrototype? NativePrototype;
    internal Utils.NativeHelperSummary? NativeHelperSummary;
    /// <summary>Proven allocator rule captured before lifting: result type is represented by class argument zero.</summary>
    public bool ResultIsArrayClassArgument;
    /// <summary>A recovered native vtable call must remain virtual; value/generic receivers additionally need constrained dispatch.</summary>
    public bool RequiresVirtualDispatch;

    /// <summary>SP relative to the incoming frame at this native call, before stack normalization erases it.</summary>
    public int? NativeStackPointerOffset;
    /// <summary>Positions and transfer widths for the trailing raw stack snapshots, after both register banks.</summary>
    public IReadOnlyList<NativeStackArgument> NativeStackArguments = Array.Empty<NativeStackArgument>();

    /// <summary>Raw ABI banks survive SSA/value substitution until one signature remapping consumes them.</summary>
    public CallArgumentLayout CallArgumentLayout
    {
        get;
        set
        {
            if (field == value) return;
            field = value;
            if (value != CallArgumentLayout.NativeRegisters)
                NativeStackArguments = Array.Empty<NativeStackArgument>();
            if (value == CallArgumentLayout.Unspecified)
                NativeStackPointerOffset = null;
            Analysis.Pipeline.AnalysisMutation.Note();
        }
    }

    public OpCode OpCode
    {
        get;
        set
        {
            if (field == value)
                return;

            if (value == OpCode.Nop) EvidenceArchive?.BeforeRetirement(this);
            field = value;
            IntegerShiftWidth = 0;
            IntegerComparisonWidth = 0;
            IntegerArithmeticWidth = 0;
            FloatingArithmeticWidth = 0;
            FloatingMoveWidth = 0;
            SimdMoveWidth = 0;
            IntegerMoveWidth = 0;
            IntegerToFloatBitMoveWidth = 0;
            MemoryAccessSize = 0;
            NativeMemoryAccess = null;
            NativeMemoryLane = null;
            NativeSimdOperation = null;
            ReadEffectsRepresentedBy = null;
            IntegerAggregateLowLaneType = null;
            IntegerAggregateReturnCall = null;
            if (value is not (OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall))
            {
                PreResolvedMethod = null;
                NativePrototype = null;
                NativeHelperSummary = null;
                ResultIsArrayClassArgument = false;
                RequiresVirtualDispatch = false;
                ResolvedCallName = null;
            }
            if (value is not (OpCode.Call or OpCode.CallVoid or OpCode.IndirectCall or OpCode.IndirectJump))
                CallArgumentLayout = CallArgumentLayout.Unspecified;
            ResetSources();
            Analysis.Pipeline.AnalysisMutation.Note();
        }
    }

    private List<IOperand> _operands;

    public OperandList Operands => new(_operands);

    // Exists to clear the return register after a CallVoid, basically.
    public Register? ImplicitDefinition;

    public bool IsFallThrough =>
        OpCode switch
        {
            OpCode.Return or OpCode.Jump or OpCode.ConditionalJump or OpCode.IndirectJump or OpCode.Throw or OpCode.NativeTrap => false,
            _ => true
        };

    public bool IsCall => OpCode is OpCode.Call or OpCode.CallVoid;
    public bool HasSignatureArguments => IsCall && CallArgumentLayout != CallArgumentLayout.NativeRegisters;

    public bool IsAssignment => Destination != null;

    public OperandList Sources => new(_sources.Value);
    private Lazy<List<IOperand>> _sources;

    public OperandList SourcesAndConstants => new(_sourcesAndConstants.Value);
    private Lazy<List<IOperand>> _sourcesAndConstants;

    public Instruction(int index, OpCode opcode, params List<IOperand> operands)
    {
        Index = index;
        OpCode = opcode;
        _operands = operands;
        ResetSources();
    }

    [MemberNotNull(nameof(_operands))]
    public void SetOperands(params List<IOperand> operands)
    {
        var same = _operands != null && _operands.Count == operands.Count;
        for (var i = 0; same && i < operands.Count; i++)
            same = ReferenceEquals(_operands![i], operands[i]);
        _operands = operands;
        ResetSources();
        if (!same)
        {
            ReadEffectsRepresentedBy = null;
            Analysis.Pipeline.AnalysisMutation.Note();
        }
    }

    private static readonly int WatchCallIndex = int.TryParse(System.Environment.GetEnvironmentVariable("CPP2IL_WATCH_CALL_INDEX"), out var w) ? w : -1;

    public void SetOperand(int index, IOperand value)
    {
        if (WatchCallIndex >= 0 && index == 0 && Index == WatchCallIndex && value is Model.Contexts.MethodAnalysisContext watched)
            Logging.Logger.VerboseNewline($"watch call {Index}: target := {watched.FullName} ({watched.GetType().Name}) by {new System.Diagnostics.StackTrace(1, false).GetFrame(0)?.GetMethod()?.Name} <- {new System.Diagnostics.StackTrace(2, false).GetFrame(0)?.GetMethod()?.Name} (was {_operands[index]})", "Watch");
        // the same reference again is not a change (the resolvers re-set what they already resolved)
        if (ReferenceEquals(_operands[index], value))
            return;
        _operands[index] = value;
        ReadEffectsRepresentedBy = null;
        ResetSources();
        Analysis.Pipeline.AnalysisMutation.Note();
    }

    public void AddOperands(IEnumerable<IOperand> operands)
    {
        _operands.AddRange(operands);
        ResetSources();
        Analysis.Pipeline.AnalysisMutation.Note();
    }

    public void RemoveOperandAt(int index)
    {
        _operands.RemoveAt(index);
        ResetSources();
        Analysis.Pipeline.AnalysisMutation.Note();
    }

    public IOperand? Destination
    {
        get => GetOrSetDestination();
        set => GetOrSetDestination(value);
    }

    private IOperand? GetOrSetDestination(IOperand? newDestination = null)
    {
        switch (OpCode)
        {
            case OpCode.Move:
            case OpCode.Phi:
            case OpCode.Add:
            case OpCode.Subtract:
            case OpCode.Multiply:
            case OpCode.Divide:
            case OpCode.DivideUnsigned:
            case OpCode.Modulo:
            case OpCode.ShiftLeft:
            case OpCode.ShiftRight or OpCode.ShiftRightUnsigned:
            case OpCode.And:
            case OpCode.Or:
            case OpCode.Xor:
            case OpCode.Not:
            case OpCode.Negate:
            case OpCode.CheckEqual:
            case OpCode.CheckGreater:
            case OpCode.CheckLess:
            case OpCode.CheckNotEqual:
            case OpCode.CheckGreaterOrEqual:
            case OpCode.CheckLessOrEqual:
            case OpCode.CheckGreaterUnsigned:
            case OpCode.CheckLessUnsigned:
            case OpCode.CheckGreaterOrEqualUnsigned:
            case OpCode.CheckLessOrEqualUnsigned:
            case OpCode.Newobj:
            case OpCode.ConstructObject:
            case OpCode.NewArr:
            case OpCode.Box:
            case OpCode.IsInst:
            case OpCode.ArrayElementIsInst:
            case OpCode.Unbox:
            case OpCode.UnboxAddress:
            case OpCode.Convert:
            case OpCode.FloatToInteger:
            case OpCode.IntegerToFloat:
            case OpCode.RoundFloat:
            case OpCode.FloatMinMax:
            case OpCode.BitCast:
            case OpCode.PackIntegerPair:
            case OpCode.PackFloatAggregate:
            case OpCode.ExtractFloatAggregate:
            case OpCode.ExtractIntegerWord:
            case OpCode.ReadCallResult:
            case OpCode.ReadMemory:
            case OpCode.ReadLocal:
            case OpCode.ReadSelectedStaticField:
            case OpCode.AddressSelectedStaticField:
                if (newDestination != null)
                    SetOperand(0, newDestination);
                return IsConstantValue(_operands[0]) ? null : _operands[0];

            // A call's operand 0 is the target; its return value is operand 1 (per OpCode.Call).
            // CallVoid has no return value and so has no destination, and a Call may also be emitted
            // without a return-value operand, in which case it likewise has no destination.
            case OpCode.Call:
            case OpCode.IndirectCall:
                if (_operands.Count < 2)
                    return null;
                if (newDestination != null)
                    SetOperand(1, newDestination);
                return IsConstantValue(_operands[1]) ? null : _operands[1];

            default:
                return null;
        }
    }

    [MemberNotNull(nameof(_sources), nameof(_sourcesAndConstants))]
    private void ResetSources()
    {
        if (_sources is { IsValueCreated: false } && _sourcesAndConstants is { IsValueCreated: false })
        {
            return;
        }

        _sources = new Lazy<List<IOperand>>(() => GetSources());
        _sourcesAndConstants = new Lazy<List<IOperand>>(() => GetSources(false));
    }

    private List<IOperand> GetSources(bool constantsOnly = true)
    {
        var sources = OpCode switch
        {
            OpCode.Move or OpCode.ConditionalJump
                or OpCode.ShiftStack or OpCode.Not or OpCode.Negate
                or OpCode.Newobj
                => [_operands[1]],

            OpCode.Box or OpCode.IsInst or OpCode.Unbox or OpCode.UnboxAddress or OpCode.Convert or OpCode.FloatToInteger or OpCode.IntegerToFloat or OpCode.RoundFloat or OpCode.BitCast or OpCode.NewArr => [_operands[2]],
            OpCode.ArrayElementIsInst => [_operands[1], _operands[2]],
            OpCode.Throw or OpCode.IndirectJump => [_operands[0]],
            OpCode.PackIntegerPair or OpCode.FloatMinMax => [_operands[2], _operands[3]],
            OpCode.PackFloatAggregate => _operands.Skip(2).ToList(),
            OpCode.ConstructObject => _operands.Skip(2).ToList(),
            OpCode.ExtractFloatAggregate => [_operands[2]],
            OpCode.ExtractIntegerWord => [_operands[2]],
            OpCode.ReadCallResult => [], // a definition by the call, not a read of its pre-call register value
            OpCode.ReadMemory => [_operands[2]],
            OpCode.WriteMemory => [_operands[1], _operands[2]],
            OpCode.ReadLocal => [_operands[1]],
            OpCode.ReadSelectedStaticField or OpCode.AddressSelectedStaticField => [_operands[1]],
            OpCode.WriteLocal => [_operands[0], _operands[1]],

            OpCode.Add or OpCode.Subtract or OpCode.Multiply
                or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned
                or OpCode.And or OpCode.Or or OpCode.Xor
                => [_operands[2], _operands[1]],

            OpCode.Call => _operands.Skip(2).ToList(),

            // Unlike a direct call, operand 0 is the address being called and so is itself a source.
            OpCode.IndirectCall => _operands.Count > 2
                ? _operands.Skip(2).Prepend(_operands[0]).ToList()
                : _operands.Take(1).ToList(),

            OpCode.CallVoid or OpCode.Phi => _operands.Skip(1).ToList(),
            >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual
                => [_operands[1], _operands[2]],

            _ => []
        };

        if (OpCode == OpCode.Return && _operands.Count == 1)
            sources.Add(_operands[0]);

        if (constantsOnly)
            sources = sources.Where(o => !IsConstantValue(o)).ToList();

        return sources;
    }

    public override string ToString()
    {
        if (OpCode == OpCode.Jump && _operands[0] is Immediate jumpTarget)
            return $"{Index} {OpCode} {jumpTarget.Value:X4}";
        if (OpCode == OpCode.ConditionalJump && _operands[0] is Immediate jumpTarget2)
            return $"{Index} {OpCode} {jumpTarget2.Value:X4}, {FormatOperand(_operands[1])}";

        if ((OpCode is OpCode.CallVoid or OpCode.Call) && _operands[0] is Immediate callTarget)
        {
            var remainingOperands = string.Join(", ", _operands.Skip(1).Select(FormatOperand));
            var targetName = ResolvedCallName == null ? $"{callTarget.Value:X4}" : $"{callTarget.Value:X4} <{ResolvedCallName}>";
            return string.IsNullOrEmpty(remainingOperands)
                ? $"{Index} {OpCode} {targetName}"
                : $"{Index} {OpCode} {targetName}, {remainingOperands}";
        }

        var formattedOperands = string.Join(", ", _operands.Select(FormatOperand));
        return string.IsNullOrEmpty(formattedOperands)
            ? $"{Index} {OpCode}"
            : $"{Index} {OpCode} {formattedOperands}";
    }

    private static string FormatOperand(IOperand operand)
    {
        return operand switch
        {
            MethodAnalysisContext method => $"{method.DeclaringType!.Name}.{method.Name}",
            RuntimeMethodInfoAnalysisContext methodInfo => $"{(methodInfo.RequiresVirtualDispatch ? "virtualmethodof" : "methodof")}({methodInfo.RepresentedMethod.FullName})",
            RuntimeFieldInfoAnalysisContext fieldInfo => $"fieldof({fieldInfo.RepresentedField.DeclaringType.FullName}.{fieldInfo.RepresentedField.Name})",
            TypeAnalysisContext type => $"typeof({type.FullName})",
            Instruction instruction => $"@{instruction.Index}",
            Block block => $"@b{block.ID}",
            _ => operand.ToString()!
        };
    }

    public static bool IsConstantValue(IOperand operand) =>
        operand switch
        {
            Register or StackOffset or LocalVariable => false,
            AddressOf or ArrayAccess or ArrayLength => false,
            MemoryOperand memory => memory.IsConstant,
            _ => true
        };

    // Deliberately not Equals/GetHashCode. Instructions are identity objects: the graph, stack analyzer and
    // IL generator all key sets and dictionaries on the specific instruction instance, and generated
    // instructions (phi copies, for one) are routinely structurally identical to each other.
    public bool IsStructurallyEqualTo(Instruction? other)
    {
        if (ReferenceEquals(this, other))
            return true;

        if (other is null)
            return false;

        if (OpCode != other.OpCode)
            return false;

        if (Index != other.Index)
            return false;

        if (_operands.Count != other._operands.Count)
            return false;

        for (var i = 0; i < _operands.Count; i++)
        {
            var thisOperand = _operands[i];
            var otherOperand = other._operands[i];

            // Branch targets are compared by index, so a back edge doesn't send us round in circles.
            if (thisOperand is Instruction thisTarget)
            {
                if (otherOperand is not Instruction otherTarget || thisTarget.Index != otherTarget.Index)
                    return false;

                continue;
            }

            if (!thisOperand.Equals(otherOperand))
                return false;
        }

        return true;
    }
}
