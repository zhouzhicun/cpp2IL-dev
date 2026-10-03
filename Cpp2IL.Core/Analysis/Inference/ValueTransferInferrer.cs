using Cpp2IL.Core.ISIL;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// A copy keeps its type: <c>Move</c> between locals in both directions, a field load typing its result, a field
/// store typing its source, and a phi joining its inputs (only when something reads the phi). The guards: a
/// dereferenced local never takes a value type from a copy (out of SSA that copy is a garbage-merged register), and
/// a type only ever gets more precise.
/// </summary>
public sealed class ValueTransferInferrer : ITypeInferrer
{
    public string Name => "value-transfer";

    public bool Infer(Instruction instruction, InferenceContext context) => instruction.OpCode switch
    {
        OpCode.Move => LocalVariables.PropagateMove(instruction, context.PointerSize, context.Dereferenced),
        // a numeric cast: the result is the target type, the operand the source type; neither crosses the cast
        OpCode.Convert or OpCode.FloatToInteger or OpCode.IntegerToFloat or OpCode.RoundFloat or OpCode.BitCast or OpCode.ExtractIntegerWord => ConvertTypes(instruction),
        OpCode.FloatMinMax => FloatMinMaxTypes(instruction),
        OpCode.ReadMemory => instruction.Operands is [LocalVariable read, Model.Contexts.TypeAnalysisContext readType, _]
            && LocalVariables.SetTypeIfUnknown(read, readType),
        OpCode.UnboxAddress => instruction.Operands is [LocalVariable address, Model.Contexts.TypeAnalysisContext valueType, _]
            && LocalVariables.SetTypeIfUnknown(address, new Model.Contexts.ByRefTypeAnalysisContext(valueType)),
        OpCode.PackIntegerPair => instruction.Operands is [LocalVariable packed, Model.Contexts.TypeAnalysisContext packedType, _, _]
            && LocalVariables.SetTypeIfUnknown(packed, packedType),
        OpCode.PackFloatAggregate => instruction.Operands is [LocalVariable hfa, Model.Contexts.TypeAnalysisContext hfaType, ..]
            && LocalVariables.SetTypeIfUnknown(hfa, hfaType),
        OpCode.ExtractFloatAggregate => instruction.Operands is [LocalVariable lane, Model.Contexts.TypeAnalysisContext aggregateType, _, Immediate member]
            && Utils.Arm64HfaLayout.Get(aggregateType) is { } layout && member.Value >= 0 && member.Value < layout.Count
            && LocalVariables.SetTypeIfUnknown(lane, layout[(int)member.Value].Type),
        // a boxed value is an object
        OpCode.Box => instruction.Operands[0] is LocalVariable boxed && LocalVariables.SetTypeIfUnknown(boxed, context.Method.AppContext.SystemTypes.SystemObjectType),
        OpCode.Phi => LocalVariables.PropagatePhi(instruction,
            instruction.Operands[0] is LocalVariable result && context.ReadByNonPhi.Contains(result),
            instruction.Operands[0] is LocalVariable pointer && context.Dereferenced.Contains(pointer)),
        _ => false,
    };

    private static bool ConvertTypes(Instruction instruction)
    {
        var changed = false;
        if (instruction.Operands is [LocalVariable result, Model.Contexts.TypeAnalysisContext target, ..])
            changed |= LocalVariables.SetTypeIfUnknown(result, target);
        if (instruction.Operands is [_, _, LocalVariable operand, Model.Contexts.TypeAnalysisContext source, ..])
            changed |= LocalVariables.SetTypeIfUnknown(operand, source);
        return changed;
    }

    private static bool FloatMinMaxTypes(Instruction instruction)
    {
        if(instruction.Operands is not [_,Model.Contexts.TypeAnalysisContext type,_,_,_]) return false;
        var changed=false;
        foreach(var index in new[]{0,2,3})
            if(instruction.Operands[index] is LocalVariable local) changed|=LocalVariables.SetTypeIfUnknown(local,type);
        return changed;
    }
}
