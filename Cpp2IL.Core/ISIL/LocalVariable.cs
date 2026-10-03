using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.ISIL;

public class LocalVariable(string name, Register register, TypeAnalysisContext? type = null) : IOperand
{
    public string Name = name;
    public Register Register = register;

    /// <summary>
    /// null if typeprop has not been done yet, or if the type could not be determined.
    /// </summary>
    public TypeAnalysisContext? Type
    {
        get => field;
        set
        {
            if (ReferenceEquals(field, value))
                return;
            // a fresh context object for the same type (a generic instantiation or handle type built again by a
            // repeated pass) is not a change of type
            var same = field != null && value != null && field.GetType() == value.GetType() && field.FullName == value.FullName;
            field = value;
            if (!same)
                Analysis.Pipeline.AnalysisMutation.Note();
        }
    } = type;

    public bool IsThis = false;
    public bool IsReturn = false;
    public bool IsMethodInfo = false;
    /// <summary>Signature parameter ordinal; unlike ParameterLocals order, this includes unused arguments.</summary>
    public int ParameterIndex = -1;

    /// <summary>Reference constraints selected together, including conflicting native evidence for inspection.</summary>
    public Analysis.Inference.ReferenceTypeResolution? ReferenceTypeResolution;
    internal TypeAnalysisContext? ReferenceTypeSeed;

    public override string ToString() => Type == null ? $"{Name} @ {Register}" : $"{Name} @ {Register} ({Type.FullName})";
}
