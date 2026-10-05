using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.Model.Contexts;
using LibCpp2IL.Elf;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// A separately bounded, one-instruction tail branch preserves the entire ABI. Unlike body
/// similarity, it can establish the identity of a unique, fully instantiated generic method.
/// This proves an immutable application/binary snapshot, not the behaviour of later runtime hooks.
/// The boundary index and per-body call preanalysis have that same snapshot lifetime.
/// </summary>
internal static class Arm64ManagedThunkResolver
{
    internal sealed record Entry(Arm64FunctionBoundaryProber.Boundary Boundary, uint FirstWord);
    internal sealed record Link(ulong Address, Entry Entry);
    internal sealed record Proof(MethodAnalysisContext Method, ulong Destination, IReadOnlyList<Link> Links);
    private const int MaximumLinks = 16;

    internal static Proof? Find(ApplicationAnalysisContext app, ulong address)
    {
        if (app.Binary is not ElfFile || app.Binary.PointerSizeBytes != 8
            || app.InstructionSet is not NewArmV8InstructionSet || app.Binary.GetRawBinaryContent()[5] != 1)
            return null;
        try
        {
            return Resolve(address, Read, Lookup);
        }
        catch (Exception) { return null; } // An unreadable boundary/entry cannot supply a prototype.

        Entry? Read(ulong at)
        {
            var boundary = Arm64FunctionBoundaryProber.GetOrCreate(app).Probe(at);
            if (!HasExactBoundary(at, boundary)) return null;
            var offset = checked((int)app.Binary.MapVirtualAddressToRaw(at));
            return new(boundary, System.Buffers.Binary.BinaryPrimitives.ReadUInt32LittleEndian(
                app.Binary.GetRawBinaryContent().Slice(offset, 4)));
        }
        IReadOnlyList<MethodAnalysisContext> Lookup(ulong at) => app.MethodsByAddress.TryGetValue(at, out var methods)
            ? methods.ToArray() : Array.Empty<MethodAnalysisContext>();
    }

    // Separate readers keep the proof testable without replacing a real game's binary or metadata.
    internal static Proof? Resolve(ulong address, Func<ulong, Entry?> read,
        Func<ulong, IReadOnlyList<MethodAnalysisContext>> methodsAt)
    {
        var visited = new HashSet<ulong>();
        var links = new List<Link>();
        var at = address;
        while (visited.Add(at))
        {
            var entry = read(at);
            if (entry == null || !HasExactBoundary(at, entry.Boundary)) return null;
            var methods = methodsAt(at);
            if (methods.Count != 0)
            {
                // Never cross an ambiguous/partial managed identity looking for a preferable one.
                // A branch at a named entry can also be an in-place detour; do not borrow its old prototype.
                if (links.Count == 0 || methods.Count != 1 || !HasClosedPrototype(methods[0])
                    || IsEntryDetour(entry.FirstWord)) return null;
                var method = methods[0];
                // Re-read the complete proof before publishing it, catching inconsistent readers
                // during this resolution. Call preanalysis may then cache it for the immutable body.
                foreach (var link in links)
                    if (read(link.Address) != link.Entry || methodsAt(link.Address).Count != 0) return null;
                var terminal = methodsAt(at);
                if (read(at) != entry || terminal.Count != 1 || !ReferenceEquals(terminal[0], method)) return null;
                return new(method, at, links.ToArray());
            }
            if (links.Count == MaximumLinks || entry.Boundary.End - at != 4
                || entry.Boundary.Unwind is not { Lsda: 0, ExceptionDataIssue: null }
                || !TryBranchTarget(at, entry.FirstWord, out var target)) return null;
            links.Add(new(at, entry));
            at = target;
        }
        return null;
    }

    private static bool HasExactBoundary(ulong at, Arm64FunctionBoundaryProber.Boundary boundary) =>
        (at & 3) == 0 && boundary.Start == at && boundary.End > at && boundary.End - at >= 4
        && (boundary.End & 3) == 0 && boundary.Reason == Arm64FunctionBoundaryProber.BoundaryCutReason.UnwindCoverage
        && boundary.Unwind is { } frame && frame.Start == at && frame.End == boundary.End
        && boundary.UnwindIssue == null && boundary.InteriorFunctionStart == 0
        && !(boundary.NextKnownStart > at && boundary.NextKnownStart < boundary.End);

    internal static bool TryBranchTarget(ulong pc, uint word, out ulong target)
    {
        target = 0;
        if ((pc & 3) != 0 || (word & 0xFC000000U) != 0x14000000U) return false;
        // imm26 is signed, scaled by four, and relative to this instruction (not PC+4).
        var displacement = (long)(unchecked((int)(word << 6)) >> 4);
        if (displacement >= 0)
        {
            if (pc > ulong.MaxValue - (ulong)displacement) return false;
            target = pc + (ulong)displacement;
        }
        else
        {
            if (pc < (ulong)-displacement) return false;
            target = pc - (ulong)-displacement;
        }
        return true;
    }

    private static bool IsEntryDetour(uint word) => (word & 0xFC000000U) == 0x14000000U
        || (word & 0xFFFFFC1FU) == 0xD61F0000U; // B immediate or BR register

    internal static bool HasClosedPrototype(MethodAnalysisContext method)
    {
        if (method.IsAbstract || method.DeclaringType == null || !Closed(method.DeclaringType)
            || !Closed(method.ReturnType) || method.Parameters.Any(p => !Closed(p.ParameterType))) return false;
        if (method is ConcreteGenericMethodAnalysisContext concrete)
            return !concrete.IsPartialInstantiation
                && concrete.MethodGenericParameters.Count == concrete.BaseMethodContext.GenericParameters.Count
                && concrete.TypeGenericParameters.Count == concrete.BaseMethodContext.DeclaringType!.GenericParameters.Count
                && concrete.MethodGenericParameters.All(Closed) && concrete.TypeGenericParameters.All(Closed);
        return method.GenericParameters.Count == 0;

        static bool Closed(TypeAnalysisContext type) => type switch
        {
            GenericParameterTypeAnalysisContext => false,
            GenericInstanceTypeAnalysisContext generic => generic.GenericArguments.Count == generic.GenericType.GenericParameters.Count
                && generic.GenericArguments.All(Closed),
            CustomModifierTypeAnalysisContext modifier => Closed(modifier.ElementType) && Closed(modifier.ModifierType),
            WrappedTypeAnalysisContext wrapped => Closed(wrapped.ElementType),
            _ => type.GenericParameters.Count == 0
        };
    }
}
