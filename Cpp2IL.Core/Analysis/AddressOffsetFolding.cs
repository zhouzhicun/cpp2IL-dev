using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>
/// <c>p = base + k; ... [p + m]</c> is <c>[base + k + m]</c>. The compiler materialises the sum when it reuses it
/// (the klass pointer inside a MethodInfo, a struct inside an array element), which hides the access from every
/// pattern that looks for <c>[typedBase + offset]</c>. The sum stays for its other uses; only the memory operands
/// are rewritten, so nothing changes semantically.
/// </summary>
public static class AddressOffsetFolding
{
    // an adrp page: inside the file image, or in the zero-initialised data that follows it (.bss has no file bytes)
    private static bool IsInBinary(MethodAnalysisContext method, ulong address) =>
        (method.AppContext.Binary.TryMapVirtualAddressToRaw(address, out var raw) && raw >= 0)
        || (method.AppContext.Binary.TryMapVirtualAddressToRaw(address - 0x100000, out var before) && before >= 0);

    public static bool Run(MethodAnalysisContext method) => Run(method, address => IsInBinary(method, address));

    internal static bool Run(MethodAnalysisContext method, System.Func<ulong, bool> isInBinary)
    {
        var instructions = method.ControlFlowGraph!.Instructions;
        bool IsPage(long page) => page is > 0x100000 and < 0x7FFFFFFF && isInBinary((ulong)page)
            && (((ulong)page & 0xFFF) == 0 || method.AppContext.Binary.TryMapVirtualAddressToRaw((ulong)page, out var raw)
                && raw >= 0 && !method.AppContext.MethodsByAddress.ContainsKey((ulong)page));

        var sums = new Dictionary<LocalVariable, (LocalVariable Base, long Offset)>();
        var interiors = new Dictionary<LocalVariable, (LocalVariable Struct, long Offset)>();
        var pages = new Dictionary<LocalVariable, long>();
        var definitionCounts = new Dictionary<LocalVariable, int>();
        var pointerWidth = method.AppContext.Binary.PointerSizeBytes * 8;
        foreach (var instruction in instructions)
        {
            if (instruction.Destination is not LocalVariable destination)
                continue;

            definitionCounts[destination] = definitionCounts.GetValueOrDefault(destination) + 1;
            if (instruction is { OpCode: OpCode.Add, FloatingArithmeticWidth: 0, Operands: [_, LocalVariable sumBase, Immediate { Value: >= 0 and < 0x10000 } offset] }
                && sumBase.Type?.FullName is not ("System.Single" or "System.Double")
                && destination.Type?.FullName is not ("System.Single" or "System.Double")
                && (instruction.IntegerArithmeticWidth == 0 || instruction.IntegerArithmeticWidth == pointerWidth))
                sums[destination] = (sumBase, offset.Value);
            // &structLocal + k: an interior pointer into a struct local, so [p + m] is the struct's field at k + m
            else if (instruction is { OpCode: OpCode.Add, Operands: [_, AddressOf { Target: LocalVariable addressed }, Immediate { Value: >= 0 and < 0x10000 } interior] })
                interiors[destination] = (addressed, interior.Value);
            // an absolute address materialised in a register (adrp page of a global, or adrp+add of the global itself,
            // hoisted into a callee-saved register): [p + m] is the global at p + m
            else if (instruction is { OpCode: OpCode.Move, Operands: [_, Immediate page] } && IsPage(page.Value))
                pages[destination] = page.Value;
        }

        // Only SSA values have a stable address expression. In particular, do not copy a summary
        // from an overwritten input into an otherwise single-definition phi result.
        foreach (var local in sums.Keys.ToArray())
            if (definitionCounts.GetValueOrDefault(local) != 1 || definitionCounts.GetValueOrDefault(sums[local].Base) > 1)
                sums.Remove(local);

        // a page kept in a callee-saved register across a loop merges with itself: the phi (and copies of it) is the page too
        var grew = true;
        while (grew)
        {
            grew = false;
            foreach (var instruction in instructions)
            {
                if (instruction.Destination is LocalVariable addressDest && !sums.ContainsKey(addressDest)
                    && definitionCounts.GetValueOrDefault(addressDest) == 1)
                {
                    if (instruction is { OpCode: OpCode.Move, Operands: [_, LocalVariable addressSource],
                            IntegerToFloatBitMoveWidth: 0, MemoryAccessSize: 0, NativeMemoryAccess: null, NativeMemoryLane: null }
                        // Zero means unrecorded, not pointer-wide: some native truncations are also
                        // lifted as Move. Only addressless synthetic copies may omit the width proof.
                        && (instruction.IntegerMoveWidth == pointerWidth || instruction.IntegerMoveWidth == 0 && instruction.Address == 0)
                        && sums.TryGetValue(addressSource, out var copiedSum))
                    {
                        sums[addressDest] = copiedSum;
                        grew = true;
                    }
                    else if (instruction.OpCode == OpCode.Phi && instruction.Operands.Count > 1)
                    {
                        (LocalVariable Base, long Offset)? common = null;
                        var agree = true;
                        foreach (var input in instruction.Operands.Skip(1))
                        {
                            if (ReferenceEquals(input, addressDest))
                                continue;
                            if (input is not LocalVariable inputLocal || !sums.TryGetValue(inputLocal, out var incoming)
                                || common is { } known && (!ReferenceEquals(known.Base, incoming.Base) || known.Offset != incoming.Offset))
                            {
                                agree = false;
                                break;
                            }
                            common = incoming;
                        }
                        // All non-self incoming paths must name the exact same SSA base and byte offset.
                        // Equal managed pointer types alone do not prove that two field addresses alias.
                        if (agree && common is { } merged)
                        {
                            sums[addressDest] = merged;
                            grew = true;
                        }
                    }
                }

                if (instruction is { OpCode: OpCode.Phi, Operands: [LocalVariable phiDest, ..] } && !pages.ContainsKey(phiDest)
                    && definitionCounts.GetValueOrDefault(phiDest) == 1 && instruction.Operands.Count > 1)
                {
                    long? page = null;
                    var agree = true;
                    foreach (var input in instruction.Operands.Skip(1))
                    {
                        if (input is LocalVariable inputLocal && ReferenceEquals(inputLocal, phiDest))
                            continue;
                        long? inputPage = input switch
                        {
                            LocalVariable inputPageLocal when pages.TryGetValue(inputPageLocal, out var knownPage) => knownPage,
                            Immediate immediate when IsPage(immediate.Value) => immediate.Value,
                            _ => null,
                        };
                        if (inputPage == null || page != null && page != inputPage)
                        {
                            agree = false;
                            break;
                        }
                        page = inputPage;
                    }
                    if (agree && page != null)
                    {
                        pages[phiDest] = page.Value;
                        grew = true;
                    }
                }
                else if (instruction is { OpCode: OpCode.Move, Operands: [LocalVariable copyDest, LocalVariable copySource] } && !pages.ContainsKey(copyDest)
                    && pages.TryGetValue(copySource, out var copiedPage) && definitionCounts.GetValueOrDefault(copyDest) == 1)
                {
                    pages[copyDest] = copiedPage;
                    grew = true;
                }
            }
        }

        var changed = false;
        foreach (var instruction in instructions)
        {
            for (var i = 0; i < instruction.Operands.Count; i++)
            {

                if (instruction.Operands[i] is MemoryOperand { Base: LocalVariable interiorPointer, Index: null, Scale: 0 } interiorAccess
                    && interiors.TryGetValue(interiorPointer, out var interiorSum) && definitionCounts.GetValueOrDefault(interiorPointer) == 1)
                {
                    // the struct local itself as the base: field resolution reads [structLocal + offset] as its field
                    instruction.SetOperand(i, new MemoryOperand(interiorSum.Struct, null, interiorAccess.Addend + interiorSum.Offset, 0));
                    changed = true;
                    continue;
                }

                if (instruction.Operands[i] is MemoryOperand { Base: LocalVariable pageBase, Index: null, Scale: 0 } pageAccess
                    && pages.TryGetValue(pageBase, out var pageAddress) && definitionCounts.GetValueOrDefault(pageBase) == 1)
                {
                    // the usage/static resolution knows absolute addresses
                    instruction.SetOperand(i, new MemoryOperand(null, null, pageAddress + pageAccess.Addend, 0));
                    changed = true;
                    continue;
                }

                if (instruction.Operands[i] is not MemoryOperand { Base: LocalVariable pointer } memory
                    || !sums.TryGetValue(pointer, out var sum) || definitionCounts.GetValueOrDefault(pointer) != 1)
                    continue;

                // a stack-slot address or an array base keeps its own recovery; only fold plain pointer arithmetic
                if (sum.Base.Type is SzArrayTypeAnalysisContext || sum.Base.Name.StartsWith("stack_", System.StringComparison.Ordinal))
                    continue;

                instruction.SetOperand(i, new MemoryOperand(sum.Base, memory.Index, memory.Addend + sum.Offset, memory.Scale));
                changed = true;
            }
        }

        return changed;
    }
}
