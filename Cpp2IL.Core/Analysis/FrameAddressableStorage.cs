using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>Keep proven whole frame cells addressable while ordinary register values enter SSA.</summary>
internal static class FrameAddressableStorage
{
    internal static HashSet<int> Find(MethodAnalysisContext method)
    {
        var uses = method.GetExtraData<Dictionary<(Instruction, int), long>>(FramePointerDereference.CallFrameAddressesKey);
        var opaque = method.GetExtraData<HashSet<long>>(FramePointerDereference.OpaqueFrameAddressesKey);
        if (uses == null || opaque == null) return [];
        var cfg = method.ControlFlowGraph!;
        var types = new Dictionary<long, TypeAnalysisContext>();
        var rejected = new HashSet<long>(opaque);
        foreach (var ((call, position), offset) in uses)
        {
            if (ArgumentType(call, position) is not { } type || !type.IsValueType || type.HasAnyGenericParameters()
                || type is not GenericInstanceTypeAnalysisContext && type.GenericParameters.Count != 0)
            { rejected.Add(offset); continue; }
            if (types.TryGetValue(offset, out var previous) && !SameType(previous, type)) rejected.Add(offset);
            else types[offset] = type;
        }
        // An opaque frame address can alias another slot with an unknown extent, including a
        // pointer stored in a context structure. Do not invent disjointness from different offsets.
        if (rejected.Count != 0) return [];
        var sizes = types.ToDictionary(pair => pair.Key, pair =>
            FrameConstructorStorage.StorageLayout(pair.Value, method.AppContext.Binary.PointerSizeBytes, 0)?.Size ?? 0);
        if (sizes.Values.Any(size => size <= 0 || size > 4096)) return [];

        // All native accesses must describe one complete cell. Partial/overlapping regions and
        // unknown-width writes require a byte-level memory model and must not be collapsed here.
        var accesses = new List<(Register Register, long Offset, long Width, bool Valid)>();
        var addresses = new HashSet<long>();
        foreach (var instruction in cfg.Instructions)
        foreach (var operand in instruction.Operands)
        {
            if (operand is AddressOf { Target: Register slot } && FrameSlots.OffsetOf(slot) is { } addressed)
                addresses.Add(addressed);
            if (operand is not Register register || FrameSlots.OffsetOf(register) is not { } offset) continue;
            var width = Math.Max(instruction.MemoryAccessSize, instruction.AggregateStoreSize);
            var valid = instruction.OpCode == OpCode.Move && instruction.NativeMemoryAccess is not { Ordered: true }
                && width > 0 && (instruction.NativeMemoryAccess is not { } access || access.ByteCount == width);
            accesses.Add((register, offset, width, valid));
        }
        // An unknown extent starting before the cell could still overlap it. Every address-only
        // region also needs a known contract: absence of a direct access does not prove disjointness.
        if (accesses.Any(access => access.Width <= 0) || addresses.Any(address => !sizes.ContainsKey(address))) return [];
        var result = new HashSet<int>();
        foreach (var (offset, size) in sizes)
        {
            if (sizes.Any(other => other.Key != offset && Overlap(offset, size, other.Key, other.Value))) continue;
            var own = accesses.Where(a => a.Offset == offset).ToArray();
            if (own.Length == 0 || own.Any(a => !a.Valid || a.Width != size)
                || accesses.Any(a => a.Offset != offset && Overlap(offset, size, a.Offset, Math.Max(a.Width, 1)))) continue;
            // Address-only cells may have been initialized by a constructor. Requiring native whole
            // accesses here avoids inventing a storage extent for an otherwise opaque pointer.
            foreach (var access in own) result.Add(access.Register.Number);
        }
        return result;
    }

    private static TypeAnalysisContext? ArgumentType(Instruction call, int position)
    {
        if (!call.HasSignatureArguments) return null;
        var target = call.Operands[0] as MethodAnalysisContext ?? call.PreResolvedMethod;
        if (target == null || target is ConcreteGenericMethodAnalysisContext { IsPartialInstantiation: true }) return null;
        var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
        if (!target.IsStatic && position == first) return target.DeclaringType;
        var parameter = position - first - (target.IsStatic ? 0 : 1);
        return parameter >= 0 && parameter < target.Parameters.Count
            && target.Parameters[parameter].ParameterType is ByRefTypeAnalysisContext byRef ? byRef.ElementType : null;
    }

    private static bool SameType(TypeAnalysisContext left, TypeAnalysisContext right) =>
        ReferenceEquals(left.DeclaringAssembly, right.DeclaringAssembly) && left.FullName == right.FullName;

    private static bool Overlap(long a, long length, long b, long size) => a <= b
        ? unchecked((ulong)b - (ulong)a) < (ulong)length : unchecked((ulong)a - (ulong)b) < (ulong)size;
}
