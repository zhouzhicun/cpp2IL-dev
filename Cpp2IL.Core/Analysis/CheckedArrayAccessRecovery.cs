using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

internal static class CheckedArrayAccessRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8) return false;
        var context = new MatchContext(method);
        var addresses = new ArrayAddressDetector(context.Cfg, 8);
        var changed = false;
        foreach (var instruction in context.Cfg.Instructions.ToArray())
        for (var n = 0; n < instruction.Operands.Count; n++)
        {
            if (instruction.Operands[n] is not MemoryOperand original) continue;
            var memory = original.Base is LocalVariable { Type: SzArrayTypeAnalysisContext } ? original : addresses.ResolveBase(original, instruction);
            if (memory is not { } resolved || ArrayElementAddressRecovery.CheckedMemoryAccess(instruction, resolved, context) is not { } canonical
                || canonical.Equals(original)) continue;
            // Even an address already understood by the general array detector
            // must retain its checked index before SSA coalesces loop counters.
            // A later store can use the old address after the counter increments.
            instruction.SetOperand(n, canonical);
            context.Rewrote(instruction);
            changed = true;
        }
        return changed;
    }
}
