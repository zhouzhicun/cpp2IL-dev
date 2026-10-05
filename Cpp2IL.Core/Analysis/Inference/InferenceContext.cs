using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// The facts every type inferrer reads, computed once per inference round: which locals are really read (a phi
/// only types its inputs backwards when something consumes its result), which are dereferenced (a pointer never
/// takes a value type from a garbage-merged copy) and which are used as addresses at all (add/sub also form array
/// bases and field addresses, so such a result is never the integer its operands suggest).
/// </summary>
public sealed class InferenceContext
{
    public required MethodAnalysisContext Method { get; init; }
    public required int PointerSize { get; init; }
    public required HashSet<LocalVariable> ReadByNonPhi { get; init; }
    public required HashSet<LocalVariable> Dereferenced { get; init; }
    public required HashSet<LocalVariable> Addressing { get; init; }

    /// <summary>Per-round caches an inferrer keeps for itself (facts it derives once from the method).</summary>
    public Dictionary<string, object> Scratch { get; } = new();

    public static InferenceContext Build(MethodAnalysisContext method)
    {
        var values = new InferenceValueGraph(method);
        var readByNonPhi = new HashSet<LocalVariable>();
        foreach (var instruction in values.Instructions)
        {
            if (instruction.OpCode == OpCode.Phi)
                continue;

            // a resolved call was lifted with every argument register: the operands past what the callee takes are
            // stale register reads, not uses
            var realOperands = instruction.Operands.Count;
            if (instruction.HasSignatureArguments && instruction.Operands[0] is MethodAnalysisContext callee)
                realOperands = (instruction.OpCode == OpCode.CallVoid ? 1 : 2) + (callee.IsStatic ? 0 : 1) + callee.Parameters.Count + 1; // + 1: a hidden MethodInfo

            for (var operandIndex = 0; operandIndex < instruction.Operands.Count && operandIndex < realOperands; operandIndex++)
            {
                var operand = instruction.Operands[operandIndex];
                var destinationIndex = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
                // Skip only the definition occurrence. A read-modify-write operation
                // can read the very same local again in a source position.
                if (operandIndex == destinationIndex && operand is LocalVariable
                    && ReferenceEquals(operand, instruction.Destination)) continue;
                readByNonPhi.UnionWith(OperandLocals.Read(operand));
            }
        }

        // Only newly live values wake their phi inputs. Cycles without an external
        // consumer stay dead; instruction order does not affect the closure.
        readByNonPhi = values.ReadThroughPhis(readByNonPhi).Values;

        var dereferenced = new HashSet<LocalVariable>();
        foreach (var instruction in values.Instructions)
            foreach (var operand in instruction.Operands)
                switch (operand)
                {
                    case MemoryOperand { Base: LocalVariable memoryBase }: dereferenced.Add(memoryBase); break;
                    case FieldReference { Local: { } fieldLocal }: dereferenced.Add(fieldLocal); break;
                }

        var addressing = new HashSet<LocalVariable>(dereferenced);
        foreach (var instruction in values.Instructions)
            foreach (var operand in instruction.Operands)
                switch (operand)
                {
                    case MemoryOperand { Index: LocalVariable memoryIndex }: addressing.Add(memoryIndex); break;
                    case ArrayAccess { Array: { } arrayLocal }: addressing.Add(arrayLocal); break;
                    case ArrayLength { Array: { } lengthLocal }: addressing.Add(lengthLocal); break;
                    case AddressOf { Target: LocalVariable addressed }: addressing.Add(addressed); break;
                }

        return new InferenceContext
        {
            Method = method,
            PointerSize = method.AppContext.Binary.PointerSizeBytes,
            ReadByNonPhi = readByNonPhi,
            Dereferenced = dereferenced,
            Addressing = addressing,
        };
    }
}
