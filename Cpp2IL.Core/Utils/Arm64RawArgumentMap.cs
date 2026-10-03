using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

/// <summary>One complete ABI-location mapping, retaining every native lane until aggregate reconstruction.</summary>
internal sealed class Arm64RawArgumentMap
{
    internal List<IOperand[]> Arguments { get; } = [];
    private readonly record struct Part(long Offset, int Width, bool Floating);

    internal static Arm64RawArgumentMap? Read(Instruction call, MethodAnalysisContext target,
        Arm64CallingConventionResolver convention, ICollection<LocalVariable>? parameters)
    {
        if (!convention.HasRawArgumentLayout(call, target.AppContext, parameters)) return null;
        var first = call.OpCode == OpCode.CallVoid ? 1 : 2;
        var locations = convention.ResolveForManaged(target);
        var receiver = target.IsStatic ? 0 : 1;
        var count = receiver + target.Parameters.Count;
        if (locations.Length != count + 1) return null;
        var result = new Arm64RawArgumentMap();
        for (var argument = 0; argument < locations.Length; argument++)
        {
            var type = argument < receiver || argument == count ? null : target.Parameters[argument - receiver].ParameterType;
            var parts = Parts(type); if (parts == null) return null;
            var inputs = new List<IOperand>();
            for (var lane = 0; lane < parts.Length; lane++)
            {
                var part = parts[lane]; IOperand? input = null;
                if (locations[argument] is Register register && register.Name.Length > 1
                    && int.TryParse(register.Name[1..], out var index) && index >= 0 && index + lane < 8)
                {
                    var floating = register.Name[0] == 'V';
                    if ((floating || register.Name[0] == 'X') && floating == part.Floating)
                        input = call.Operands[first + (floating ? 8 : 0) + index + lane];
                }
                else if (locations[argument] is StackOffset stack)
                {
                    var offset = stack.Offset + part.Offset;
                    var matches = call.NativeStackArguments.Select((capture, i) => (capture, i))
                        .Where(p => p.capture.Offset == offset && p.capture.Floating == part.Floating
                            && p.capture.ByteCount >= part.Width && p.capture.ByteCount <= 8
                            && (!part.Floating || p.capture.ByteCount == part.Width)
                            && p.capture.RegisterWidth == (p.capture.ByteCount <= 4 ? 32 : 64)).ToArray();
                    if (matches.Length == 1) input = call.Operands[first + 16 + matches[0].i];
                }
                if (input == null)
                {
                    if (argument == count) break; // the hidden MethodInfo is not a managed argument
                    return null;
                }
                inputs.Add(input);
            }
            result.Arguments.Add(inputs.ToArray());
        }
        return result;
    }

    private static Part[]? Parts(TypeAnalysisContext? type)
    {
        if (type == null || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext || !type.IsValueType)
            return [new(0, 8, false)];
        if (Arm64HfaLayout.Get(type) is { } hfa)
            return hfa.Select(leaf => new Part(leaf.Offset, leaf.Type.FullName == "System.Single" ? 4 : 8, true)).ToArray();
        // An oversized non-HFA travels as one pointer. Its metadata extent proves this even when
        // an explicit-layout member prevents calculating the composite's natural alignment.
        if (TypeSizes.UnboxedSize(type, 8) > 16) return [new(0, 8, false)];
        var size = TypeSizes.SizeAndAlignment(type, 8)?.Size ?? 0;
        if (size == 0) return null;
        if (size > 16) return [new(0, 8, false)]; // caller-owned composite copy passed indirectly
        if (size <= 8) return [new(0, (int)size, BaseCallingConventionResolver.IsFloatingPoint(type))];
        return [new(0, 8, false), new(8, (int)size - 8, false)];
    }
}
