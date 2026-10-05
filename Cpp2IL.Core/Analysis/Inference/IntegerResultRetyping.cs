using System.Collections.Generic;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.Inference;

/// <summary>Invalidate inferred integer widths downstream of an idiom that replaced machine-wide intermediates.</summary>
internal static class IntegerResultRetyping
{
    public static void Set(LocalVariable result, TypeAnalysisContext type, MatchContext context, bool propagate = true)
    {
        var old = result.Type;
        result.Type = type;
        if (old == null || Utils.TypeIdentity.Same(old, type)) return;
        var visited = new HashSet<LocalVariable> { result };
        var queue = new Queue<LocalVariable>();
        queue.Enqueue(result);
        while (queue.Count > 0)
        {
            foreach (var reader in context.DistinctReaders(queue.Dequeue()))
            {
                // Convert and call results have an explicit type/prototype. Never propagate through them.
                if (reader.OpCode is not (OpCode.Move or OpCode.Phi or OpCode.Add or OpCode.Subtract or OpCode.Multiply
                    or OpCode.Divide or OpCode.DivideUnsigned or OpCode.Modulo or OpCode.Negate or OpCode.And or OpCode.Or or OpCode.Xor
                    or OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned)
                    || reader.Destination is not LocalVariable dest || !visited.Add(dest)
                    || context.MultiplyDefined.Contains(dest) || context.Method.ParameterLocals.Contains(dest)
                    || dest.Type?.FullName is not ("System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64"))
                    continue;
                dest.Type = null;
                queue.Enqueue(dest);
            }
        }
        // Clear the whole dependent region first, so old phi/back-edge types cannot re-seed one another.
        if (propagate) LocalVariables.PropagateTypes(context.Method);
    }
}
