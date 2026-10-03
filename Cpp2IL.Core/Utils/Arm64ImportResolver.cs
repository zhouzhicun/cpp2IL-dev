using System;
using System.Collections.Concurrent;
using System.Collections.Generic;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// Names calls that go through the PLT. An AArch64 PLT stub is
/// <c>adrp x16, page ; ldr x17, [x16, #off] ; add x16, x16, #off ; br x17</c>, where the load reads the GOT slot the
/// dynamic linker fills, and the ELF relocation for that slot names the imported symbol.
/// </summary>
public static class Arm64ImportResolver
{
    private const string CacheKey = "Arm64ImportNames";

    private static readonly Disassembler.Options Options = new(true, true, false);

    public static string? GetImportName(ApplicationAnalysisContext appContext, ulong address)
    {
        var cache = appContext.GetExtraData<ConcurrentDictionary<ulong, string?>>(CacheKey);
        if (cache == null)
        {
            lock (appContext)
            {
                cache = appContext.GetExtraData<ConcurrentDictionary<ulong, string?>>(CacheKey);
                if (cache == null)
                {
                    cache = new ConcurrentDictionary<ulong, string?>();
                    appContext.PutExtraData(CacheKey, cache);
                }
            }
        }

        return cache.GetOrAdd(address, a => Resolve(appContext, a));
    }

    private static string? Resolve(ApplicationAnalysisContext appContext, ulong address)
    {
        var binary = appContext.Binary;
        var visited = new HashSet<ulong>();
        for (var depth = 0; depth < 4 && visited.Add(address); depth++)
        {
            if (!binary.TryMapVirtualAddressToRaw(address, out var raw) || raw < 0 || raw + 12 > binary.RawLength) return null;
            List<Arm64Instruction> stub;
            try
            {
                stub = Disassembler.Disassemble(binary.GetRawBinaryContent().Slice((int)raw, (int)Math.Min(24, binary.RawLength - raw)), address, Options).ToList();
            }
            catch { return null; }
            if (stub.Count > 0 && stub[0].Mnemonic == Arm64Mnemonic.B
                && stub[0].MnemonicConditionCode is Arm64ConditionCode.NONE or Arm64ConditionCode.AL)
            {
                address = stub[0].BranchTarget;
                continue;
            }
            return GotSlot(stub) is { } gotEntry ? binary.GetImportNameForGotEntry(gotEntry) : null;
        }
        return null;
    }

    internal static ulong? GotSlot(IReadOnlyList<Arm64Instruction> stub)
    {
        var start = stub.Count > 0 && stub[0].Mnemonic.ToString() == "BTI" ? 1 : 0;
        if (stub.Count < start + 3) return null;
        var adrp = stub[start];
        var load = stub[start + 1];
        if (adrp.Mnemonic != Arm64Mnemonic.ADRP || load.Mnemonic != Arm64Mnemonic.LDR
            || load.Op0Reg is < Arm64Register.X0 or > Arm64Register.X30
            || load.MemBase != adrp.Op0Reg || load.MemIndexMode != Arm64MemoryIndexMode.Offset || load.MemAddendReg != Arm64Register.INVALID) return null;
        var branchIndex = start + 2;
        if (stub[branchIndex].Mnemonic == Arm64Mnemonic.ADD)
        {
            var add = stub[branchIndex++];
            if (add.Op0Reg != adrp.Op0Reg || add.Op1Reg != adrp.Op0Reg || add.Op2Kind != Arm64OperandKind.Immediate
                || add.Op2Imm != load.MemOffset || add.Op0Reg == load.Op0Reg) return null;
        }
        if (branchIndex >= stub.Count || stub[branchIndex].Mnemonic != Arm64Mnemonic.BR || stub[branchIndex].Op0Reg != load.Op0Reg) return null;
        var page = unchecked((ulong)((long)(adrp.Address & ~0xFFFUL) + adrp.Op1Imm));
        return unchecked(page + (ulong)load.MemOffset);
    }
}
