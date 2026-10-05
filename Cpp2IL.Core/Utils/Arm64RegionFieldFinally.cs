using System;
using System.Collections.Generic;
using System.Linq;
using AsmResolver.DotNet;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils.AsmResolver;

namespace Cpp2IL.Core.Utils;

/// <summary>Emit a whole protected CFG for a metadata-proven field reset. The native
/// proof includes managed, foreign, and secondary unwind paths; CIL membership is
/// checked independently before any mutation.</summary>
internal static class Arm64RegionFieldFinally
{
    internal static bool Apply(MethodAnalysisContext method, MethodDefinition definition,
        Dictionary<Instruction, List<CilInstruction>> generated)
    {
        var body = definition.CilMethodBody;
        if (body == null || body.ExceptionHandlers.Count != 0 || method.IsStatic
            || method.DeclaringType is not { IsValueType: false } || method.NativeUnwindInfo is not { } frame) return false;
        // A cheap CIL-side candidate check avoids native CFG work on unrelated handlers.
        var stores = generated.Where(p => p.Key.OpCode == OpCode.Move && p.Key.Operands is
            [FieldReference { Local.IsThis: true }, Immediate { UnsignedValue: 0 }]
            && p.Value.Count == 3 && p.Value[^1].OpCode == CilOpCodes.Stfld).ToArray();
        if (stores.Length == 0 || Arm64TransparentFinally.FindFieldCleanup(method) is not { FieldClear: { } clear } proof) return false;
        var tracing = Environment.GetEnvironmentVariable("CPP2IL_TRACE_FIELD_FINALLY") == "1";
        void Trace(string message) { if (tracing) Logging.Logger.InfoNewline($"0x{method.UnderlyingPointer:X}: {message}", "FieldFinally"); }
        Trace($"region native proof: {clear}");
        var layout = TypeMemoryLayoutIndex.GetOrCreate(method.AppContext).GetLayout(method.DeclaringType);
        var fields = layout.InstanceFields.Where(f => f.Offset == clear.Offset && f.Size == clear.Bytes).ToArray();
        Trace($"matching layout fields={fields.Length}; candidate stores={string.Join("; ", stores.Select(p => $"0x{p.Key.Address:X}: {p.Key}"))}");
        if (fields.Length != 1) return false;
        stores = stores.Where(p => p.Key.Operands[0] is FieldReference field && ReferenceEquals(field.Field, fields[0].Field)
            && p.Value[^1].Operand is IFieldDescriptor descriptor && descriptor.FullName == field.Field.ToFieldDescriptor().FullName).ToArray();
        Trace($"matching stores={stores.Length}");
        if (stores.Length != 1) return false;
        var cleanup = stores[0].Value;
        var code = body.Instructions.ToArray();
        var indices = new Dictionary<CilInstruction, int>(ReferenceEqualityComparer.Instance);
        for (var n = 0; n < code.Length; n++) if (!indices.TryAdd(code[n], n)) return false;
        var clean = indices.GetValueOrDefault(cleanup[0], -1);
        Trace($"cleanup index={clean}, instructions=[{string.Join("; ", cleanup)}]");
        if (clean < 0 || clean + 3 >= code.Length
            || cleanup.Where((i, n) => !ReferenceEquals(i, code[clean + n])).Any()) return false;
        var primary = proof.ProtectedRegions;
        bool Protected(ulong at) => primary.Any(s => at >= s.Start && at < s.End);
        var map = new Dictionary<CilInstruction, Instruction>(ReferenceEqualityComparer.Instance);
        foreach (var pair in generated)
        foreach (var instruction in pair.Value)
            if (!map.TryAdd(instruction, pair.Key)) return false;
        var starts = generated.Where(p => Protected(p.Key.Address) && p.Value.Count != 0)
            .Select(p => p.Value[0]).Where(indices.ContainsKey).OrderBy(i => indices[i]).ToArray();
        if (starts.Length == 0) return false;
        Trace($"try entry={indices[starts[0]]}: {starts[0]}, native 0x{map[starts[0]].Address:X}");
        bool Coverage(IReadOnlyList<CilInstruction> region, IReadOnlyList<CilInstruction> reachable)
        {
            var members = new HashSet<CilInstruction>(region, ReferenceEqualityComparer.Instance);
            var live = new HashSet<CilInstruction>(reachable, ReferenceEqualityComparer.Instance);
            // Every surviving operation in a native protected call-site must belong
            // to this try. Conversely, no unrelated throwing call may be pulled in.
            // The emitter may retain a synthetic default return after a terminal
            // throw. Such unreachable evidence is preserved outside the region.
            if (generated.Any(p => Protected(p.Key.Address) && p.Value.Any(i => live.Contains(i) && !members.Contains(i))))
            {
                foreach (var pair in generated.Where(p => Protected(p.Key.Address)))
                    foreach (var i in pair.Value.Where(i => live.Contains(i) && !members.Contains(i)))
                        Trace($"native protected operation outside CIL try: 0x{pair.Key.Address:X} {pair.Key}, CIL[{indices[i]}] {i}");
                return false;
            }
            foreach (var i in region)
                if (i.OpCode.FlowControl is CilFlowControl.Call or CilFlowControl.Throw
                    && (!map.TryGetValue(i, out var source) || !Protected(source.Address)))
                { Trace($"unprotected throwing operation {i}, native 0x{source?.Address:X}"); return false; }
            return true;
        }
        var applied = CilRegionFinally.TryApply(body, starts[0], cleanup[0], code[clean + 3],
            added => generated.Add(new Instruction(-1, OpCode.Nop) { Address = proof.LandingPads.Min() }, added.ToList()), Coverage, tracing ? Trace : null);
        Trace($"region CIL applied={applied}");
        if (applied) method.PutExtraData("NativeRegionFieldFinallyProof", proof);
        return applied;
    }
}
