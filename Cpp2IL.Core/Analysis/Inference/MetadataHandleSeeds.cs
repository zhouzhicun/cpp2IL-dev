using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>
/// Join direct member-metadata definitions before assigning a storage type. After
/// SSA destruction one local can carry different members on different paths; the
/// last visited definition is not a global producer fact for that storage.
/// </summary>
internal static class MetadataHandleSeeds
{
    private sealed class Seed(TypeAnalysisContext type)
    {
        internal readonly TypeAnalysisContext First = type;
        internal int Constants;
        internal int Definitions;
        internal int Nulls;
        internal bool Agrees = true;
        internal bool OnlyFields = type is RuntimeFieldInfoAnalysisContext;
        internal bool CanProject = true;
        internal bool HasUse;
    }

    internal static void Run(MethodAnalysisContext method)
    {
        Dictionary<LocalVariable, Seed>? seeds = null;
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (instruction is not { OpCode: OpCode.Move, Operands: [LocalVariable destination,
                TypeAnalysisContext type and (RuntimeMethodInfoAnalysisContext or RuntimeFieldInfoAnalysisContext)] }) continue;
            seeds ??= new();
            if (!seeds.TryGetValue(destination, out var seed)) seeds[destination] = seed = new(type);
            seed.Constants++;
            seed.Agrees &= TypeIdentity.Same(seed.First, type);
            seed.OnlyFields &= type is RuntimeFieldInfoAnalysisContext;
        }
        if (seeds == null) return;

        var fieldHandle = method.AppContext.SystemTypes.SystemObjectType.DeclaringAssembly.GetTypeByFullName("System.RuntimeFieldHandle");
        foreach (var instruction in method.ControlFlowGraph.Instructions)
        {
            if (instruction.Destination is LocalVariable destination && seeds.TryGetValue(destination, out var defined))
            {
                defined.Definitions++;
                if (instruction is { OpCode: OpCode.Move, Operands: [_, Immediate { Value: 0 }] })
                {
                    defined.Nulls++;
                    // Native null belongs to pointer storage. It is not an ldtoken
                    // producer or proof that every path has the same exact member.
                    defined.CanProject = false;
                }
            }
            CallSiteSignature? signature = null; var signatureRead = false;
            for (var index = 0; index < instruction.Operands.Count; index++)
            {
                var operand = instruction.Operands[index];
                var destinationIndex = instruction.OpCode is OpCode.Call or OpCode.IndirectCall ? 1 : 0;
                if (index == destinationIndex && operand is LocalVariable && ReferenceEquals(operand, instruction.Destination)) continue;
                foreach (var local in OperandLocals.Read(operand))
                {
                    if (!seeds.TryGetValue(local, out var seed) || !seed.OnlyFields || !seed.CanProject) continue;
                    seed.HasUse = true;
                    // Projection is allowed only by every actual consumer's managed
                    // contract. Native dereferences, unknown calls and copies need
                    // their own provenance proof, not an assumed RuntimeFieldHandle.
                    TypeAnalysisContext? expected = null;
                    if (ReferenceEquals(operand, local))
                    {
                        if (instruction.OpCode == OpCode.Return && index == 0) expected = method.ReturnType;
                        else if (instruction.IsCall)
                        {
                            if (!signatureRead) { signature = CallSiteSignature.Read(instruction); signatureRead = true; }
                            if (signature is { } call)
                            {
                                var start = (instruction.OpCode == OpCode.CallVoid ? 1 : 2) + (call.Method.IsStatic ? 0 : 1);
                                var parameter = index - start;
                                if (parameter >= 0 && parameter < call.Method.Parameters.Count) expected = call.ParameterType(parameter);
                            }
                        }
                    }
                    seed.CanProject &= fieldHandle != null && TypeIdentity.Same(expected, fieldHandle);
                }
            }
        }

        foreach (var (local, seed) in seeds)
        {
            // Parameters have an implicit entry definition. Mixed/unknown producers
            // cannot be globally typed from a subset of their metadata assignments.
            if (seed.Definitions != seed.Constants + seed.Nulls || method.ParameterLocals.Contains(local)) continue;
            var selected = seed.OnlyFields && seed.CanProject && seed.HasUse ? fieldHandle!
                : seed.Agrees && seed.Nulls == 0 ? seed.First : method.AppContext.SystemTypes.SystemIntPtrType;
            if (!TypeIdentity.Same(local.Type, selected)) local.Type = selected;
        }
    }
}
