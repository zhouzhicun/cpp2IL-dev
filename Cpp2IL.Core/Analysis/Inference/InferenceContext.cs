using System.Collections.Generic;
using System.Linq;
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
        var readByNonPhi = new HashSet<LocalVariable>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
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
                switch (instruction.Operands[operandIndex])
                {
                    case LocalVariable local when !ReferenceEquals(local, instruction.Destination):
                        readByNonPhi.Add(local);
                        break;
                    case MemoryOperand memory:
                        if (memory.Base is LocalVariable memoryBase) readByNonPhi.Add(memoryBase);
                        if (memory.Index is LocalVariable memoryIndex) readByNonPhi.Add(memoryIndex);
                        break;
                    case FieldReference { Local: { } fieldLocal }:
                        readByNonPhi.Add(fieldLocal);
                        break;
                    case ArrayAccess array:
                        readByNonPhi.Add(array.Array);
                        if (array.Index is LocalVariable arrayIndex) readByNonPhi.Add(arrayIndex);
                        break;
                    case ArrayLength length:
                        readByNonPhi.Add(length.Array);
                        break;
                    case AddressOf { Target: LocalVariable addressed }:
                        readByNonPhi.Add(addressed);
                        break;
                }
            }
        }

        // a phi read only by phis that are themselves read counts as read: follow the chains to a fixpoint
        bool grew;
        do
        {
            grew = false;
            foreach (var phi in method.ControlFlowGraph!.Instructions)
                if (phi.OpCode == OpCode.Phi && phi.Operands[0] is LocalVariable phiDest && readByNonPhi.Contains(phiDest))
                    foreach (var input in phi.Operands.Skip(1))
                        if (input is LocalVariable inputLocal && readByNonPhi.Add(inputLocal))
                            grew = true;
        } while (grew);

        var dereferenced = new HashSet<LocalVariable>();
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
            foreach (var operand in instruction.Operands)
                switch (operand)
                {
                    case MemoryOperand { Base: LocalVariable memoryBase }: dereferenced.Add(memoryBase); break;
                    case FieldReference { Local: { } fieldLocal }: dereferenced.Add(fieldLocal); break;
                }

        var addressing = new HashSet<LocalVariable>(dereferenced);
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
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
