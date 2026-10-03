using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Analysis.Inference;
using System.Linq;

namespace Cpp2IL.Core.Analysis;

/// <summary>Apply proven call-site signatures to SSA values before general field/type recovery.</summary>
internal static class EarlyCallRecovery
{
    public static void CaptureNativeEvidence(MethodAnalysisContext method)
    {
        foreach (var instruction in method.ControlFlowGraph!.Instructions)
        {
            if (!instruction.IsCall && instruction.OpCode != OpCode.IndirectCall) continue;
            if (instruction.Operands[0] is Immediate && instruction.PreResolvedMethod is { } callee)
                instruction.SetOperand(0, callee);
            ApplyNativeTypes(instruction, method.AppContext);
            if (NativeArrayAllocation.ResultType(instruction) is { } array && instruction.Destination is LocalVariable result)
                result.Type = array;
        }
    }

    // Run after metadata/helper normalization and ABI remapping, before binding fields to layouts.
    public static void Run(MethodAnalysisContext method)
    {
        CaptureNativeEvidence(method);
        LocalVariables.SeedSourceTypes(method);
        // Call positions are meaningful only after ABI remapping. Both inferrers reject raw register banks
        // and shared generic signatures whose MethodInfo/receiver evidence has not yet been resolved.
        // Gather competing reference bounds before applying scalar/byref signature rules or copying types.
        for (var round = 0; round < 16; round++)
        {
            // Instructions are enumerated through reachable CFG blocks. SSA identities connect definitions
            // and uses across blocks; newly resolved calls supply signatures for the next constraint round.
            var changed = RgctxResolver.Run(method);
            changed |= MetadataResolver.ResolveCallsViaMethodInfo(method);
            changed |= MetadataResolver.ResolveMethodInfoPointerCalls(method);
            changed |= MetadataResolver.ResolveAmbiguousCalls(method);
            changed |= MetadataResolver.ResolveVirtualCalls(method);
            changed |= CallResultRecovery.Run(method);
            changed |= MetadataResolver.RefineSharedGenericCalls(method);
            changed |= PropagateKnownSources(method);
            changed |= ReferenceTypeConstraints.Run(method);
            changed |= LocalVariables.RefreshRuntimeClassLoads(method);
            changed |= CallPrototypeInferrer.Run(method);
            if (!changed) break;
        }
    }

    private static bool PropagateKnownSources(MethodAnalysisContext method)
    {
        var context = InferenceContext.Build(method);
        var transfer = new ValueTransferInferrer();
        var changed = CallPrototypeInferrer.SeedResults(method);
        var instructions = method.ControlFlowGraph!.Instructions;
        foreach (var instruction in instructions)
            if (instruction.OpCode is OpCode.ReadMemory or OpCode.Convert or OpCode.FloatToInteger or OpCode.IntegerToFloat or OpCode.RoundFloat or OpCode.FloatMinMax or OpCode.BitCast
                or OpCode.PackIntegerPair or OpCode.PackFloatAggregate or OpCode.ExtractFloatAggregate or OpCode.ExtractIntegerWord)
                changed |= transfer.Infer(instruction, context);

        // A prototype for a whole aggregate cannot type a partial lane backwards through frame storage.
        // Only forward copies with no memory-transfer provenance participate in this early round.
        for (var round = 0; round < 16; round++)
        {
            var copied = false;
            foreach (var instruction in instructions)
            {
                if (instruction is { OpCode: OpCode.Move, MemoryAccessSize: 0, NativeMemoryAccess: null,
                    NativeMemoryLane: null, IntegerMoveWidth: 0 or 64,
                    Operands: [LocalVariable destination, LocalVariable { Type: { } source }] }
                    && !(source.IsValueType && context.Dereferenced.Contains(destination)))
                    copied |= LocalVariables.SetTypeIfUnknown(destination, source) || LocalVariables.RefineErased(destination, source);
                if (instruction is { OpCode: OpCode.Phi, Destination: LocalVariable { Type: null } joined }
                    && instruction.Operands.Count > 1 && instruction.Operands[1] is LocalVariable { Type: { } type }
                    // Agreed managed addresses must reach the join before an instance prototype can
                    // mistake the receiver for the value stored at that address.
                    && (type is ByRefTypeAnalysisContext || type.FullName is "System.Single" or "System.Double" or "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Boolean")
                    && instruction.Operands.Skip(1).All(o => o is LocalVariable input && ReferenceTypeConstraints.Same(input.Type, type)))
                    copied |= LocalVariables.SetTypeIfUnknown(joined, type);
            }
            changed |= copied;
            if (!copied) break;
        }
        return changed;
    }

    internal static bool ApplyNativeTypes(Instruction call, ApplicationAnalysisContext app)
    {
        if ((!call.IsCall && call.OpCode != OpCode.IndirectCall) || call.NativePrototype is not { } prototype || call.Operands[0] is MethodAnalysisContext) return false;
        var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (call.Operands.Count != first + prototype.Parameters.Length) return false;
        var changed = false;
        for (var p = 0; p < prototype.Parameters.Length; p++)
            changed |= Seed(call.Operands[first + p], prototype.Parameters[p]);
        if (call.OpCode is OpCode.Call or OpCode.IndirectCall) changed |= Seed(call.Operands[1], prototype.Result);
        return changed;

        bool Seed(IOperand operand, NativeAbiType type)
        {
            // A void* supplies no managed pointee information. Preserve address/aggregate evidence for later passes.
            if (operand is not LocalVariable { Type: null } local) return false;
            var managedType = type switch
            {
                NativeAbiType.Int32 => app.SystemTypes.SystemInt32Type,
                NativeAbiType.Int64 => app.SystemTypes.SystemInt64Type,
                NativeAbiType.Size => app.SystemTypes.SystemUInt64Type, // AArch64 size_t
                _ => null
            };
            return managedType != null && LocalVariables.SetTypeIfUnknown(local, managedType);
        }
    }
}
