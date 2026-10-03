using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.InstructionSets;

/// <summary>
/// Decode fixed-width vector word operations independently of Disarm's mnemonic coverage.
/// Capture each source word first; metadata-based word extraction can remain pending until a later pass.
/// </summary>
internal static class Arm64VectorWordLifter
{
    internal static bool TryLift(uint word, ulong address, MethodAnalysisContext context,
        Func<ulong, OpCode, List<IOperand>, Instruction> add)
    {
        // SCVTF/UCVTF Vd.2S/4S,Vn.2S/4S (no fixed-point scale), or NEG Vd.2S/4S,Vn.2S/4S.
        var convert = (word & 0x9FFFFC00U) == 0x0E21D800U;
        var negate = (word & 0xBFFFFC00U) == 0x2EA0B800U;
        var binary = (word & 0x9FE0FC00U) switch
        {
            0x0EA08400U => (word & 0x20000000U) == 0 ? OpCode.Add : OpCode.Subtract,
            0x0EA09C00U when (word & 0x20000000U) == 0 => OpCode.Multiply,
            _ => (OpCode?)null
        };
        var unsignedOperation = (word & 0x20000000U) != 0;
        var comparison = (word & 0x9FE0FC00U) switch
        {
            0x0EA03400U => unsignedOperation ? OpCode.CheckGreaterUnsigned : OpCode.CheckGreater,
            0x0EA03C00U => unsignedOperation ? OpCode.CheckGreaterOrEqualUnsigned : OpCode.CheckGreaterOrEqual,
            0x0EA08C00U when unsignedOperation => OpCode.CheckEqual,
            _ => (OpCode?)null
        };
        var selection = (word & 0x9FE0FC00U) switch
        {
            0x0EA06400U => unsignedOperation ? OpCode.CheckGreaterUnsigned : OpCode.CheckGreater,
            0x0EA06C00U => unsignedOperation ? OpCode.CheckLessUnsigned : OpCode.CheckLess,
            _ => (OpCode?)null
        };
        if (!convert && !negate && binary == null && comparison == null && selection == null) return false;
        var quad = (word & 0x40000000U) != 0;
        var unsigned = (convert || comparison != null || selection != null) && unsignedOperation;
        var helpers = context.DeclaringType?.DeclaringAssembly.GetTypeByFullName(IlGenerator.HelpersFullName);
        var pair = helpers?.Methods.FirstOrDefault(m => m.Name == "SimdPAIR2");
        var join = helpers?.Methods.FirstOrDefault(m => m.Name == "SimdJOINPAIRS2");
        if (convert && (pair == null || quad && join == null)) return false;
        var t = context.AppContext.SystemTypes;
        var wordType = unsigned ? t.SystemUInt32Type : t.SystemInt32Type;
        var rn = (word >> 5) & 31U; var rd = word & 31U;
        var lanes = Enumerable.Range(0, quad ? 4 : 2).Select(i => new Register(null, "VECTOR_WORD_" + i)).ToArray();
        var right = lanes.Select((_, i) => new Register(null, "VECTOR_RIGHT_WORD_" + i)).ToArray();
        // Snapshot all lanes before writing any Vd alias, including when source == destination.
        for (var i = 0; i < lanes.Length; i++)
        {
            add(address, OpCode.ExtractIntegerWord, [lanes[i], wordType,
                new Register(null, i < 2 ? $"V{rn}" : $"V{rn}_H"), new Immediate(i % 2 * 4)]);
            if (binary != null || comparison != null || selection != null)
                add(address, OpCode.ExtractIntegerWord, [right[i], wordType,
                    new Register(null, i < 2 ? $"V{(word >> 16) & 31U}" : $"V{(word >> 16) & 31U}_H"), new Immediate(i % 2 * 4)]);
        }
        var halves = new[] { new Register(null, "VECTOR_RESULT_L"), new Register(null, "VECTOR_RESULT_H") };
        for (var i = 0; i < lanes.Length; i++)
        {
            if (convert) add(address, OpCode.Convert, [lanes[i], t.SystemSingleType, lanes[i], wordType]);
            else
            {
                if ((comparison ?? selection) is { } predicate)
                {
                    var mask = new Register(null, "VECTOR_COMPARE_MASK_" + i);
                    add(address, predicate, [mask, lanes[i], right[i]]).IntegerComparisonWidth = 32;
                    add(address, OpCode.Convert, [mask, t.SystemUInt32Type, mask]);
                    add(address, OpCode.Negate, [mask, mask]).IntegerArithmeticWidth = 32;
                    if (selection != null)
                    {
                        // Select entire word bit patterns; no signed widening or host overflow.
                        var inverse = new Register(null, "VECTOR_COMPARE_INVERSE_" + i);
                        add(address, OpCode.And, [lanes[i], lanes[i], mask]).IntegerArithmeticWidth = 32;
                        add(address, OpCode.Xor, [inverse, mask, new Immediate(-1)]).IntegerArithmeticWidth = 32;
                        add(address, OpCode.And, [right[i], right[i], inverse]).IntegerArithmeticWidth = 32;
                        add(address, OpCode.Or, [lanes[i], lanes[i], right[i]]).IntegerArithmeticWidth = 32;
                    }
                    else add(address, OpCode.Move, [lanes[i], mask]);
                }
                else if (binary is { } operation)
                    add(address, operation, [lanes[i], lanes[i], right[i]]).IntegerArithmeticWidth = 32;
                else add(address, OpCode.Negate, [lanes[i], lanes[i]]).IntegerArithmeticWidth = 32;
                // Widen the 32-bit bit pattern, not its signed mathematical value.
                add(address, OpCode.Convert, [lanes[i], t.SystemUInt32Type, lanes[i]]);
                add(address, OpCode.Convert, [lanes[i], t.SystemUInt64Type, lanes[i], t.SystemUInt32Type]);
            }
        }
        for (var half = 0; half < lanes.Length / 2; half++)
        {
            if (convert)
                add(address, OpCode.Call, [pair!, halves[half], lanes[half * 2], lanes[half * 2 + 1]])
                    .NativeSimdOperation = new(2, 32, 0, 0);
            else
            {
                add(address, OpCode.ShiftLeft, [halves[half], lanes[half * 2 + 1], new Immediate(32)]).IntegerShiftWidth = 64;
                add(address, OpCode.Or, [halves[half], halves[half], lanes[half * 2]]).IntegerArithmeticWidth = 64;
            }
        }
        add(address, OpCode.Move, [new Register(null, $"V{rd}_L"), halves[0]]);
        add(address, OpCode.Move, [new Register(null, $"V{rd}_H"), quad ? halves[1] : new Immediate(0)]);
        if (convert && quad)
            add(address, OpCode.Call, [join!, new Register(null, $"V{rd}"), halves[0], halves[1]])
                .NativeSimdOperation = new(4, 32, null, null);
        else add(address, OpCode.Move, [new Register(null, $"V{rd}"), halves[0]]);
        return true;
    }
}
