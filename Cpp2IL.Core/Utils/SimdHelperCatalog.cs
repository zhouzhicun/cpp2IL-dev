using System.Collections.Generic;
using System.Linq;

namespace Cpp2IL.Core.Utils;

/// <summary>
/// The Advanced SIMD (vector arrangement) instructions IL has no counterpart for, lifted as calls to injected
/// <c>Cpp2ILHelpers.Simd&lt;mnemonic&gt;&lt;arity&gt;(object...)</c> helpers so the surrounding code still decompiles.
/// Only data-processing instructions are listed: loads, stores and register moves keep their scalar lifting.
/// </summary>
public static class SimdHelperCatalog
{
    /// <summary>mnemonic → the source-operand counts it is lifted with</summary>
    public static readonly Dictionary<string, int[]> Mnemonics = new()
    {
        // Synthetic scalar lane read: explicit parent value and lane index survive SSA/register reuse.
        ["EXTRACTS"] = [2],
        ["INSERTS"] = [4],
        ["JOINPAIRS"] = [2],
        ["PAIR"] = [2],
        ["FMUL"] = [2], ["FADD"] = [2], ["FSUB"] = [2], ["FDIV"] = [2], ["FNEG"] = [1], ["FABS"] = [1], ["FSQRT"] = [1],
        ["FMLA"] = [3], ["FMLS"] = [3], ["FMIN"] = [2], ["FMAX"] = [2], ["FMINNM"] = [2], ["FMAXNM"] = [2], ["FMULX"] = [2],
        ["FRECPE"] = [1], ["FRSQRTE"] = [1], ["FRECPS"] = [2], ["FRSQRTS"] = [2], ["FABD"] = [2],
        ["ADD"] = [2], ["SUB"] = [2], ["MUL"] = [2], ["MLA"] = [3], ["MLS"] = [3], ["NEG"] = [1], ["ABS"] = [1],
        ["AND"] = [2], ["ORR"] = [2], ["EOR"] = [2], ["BIC"] = [2], ["ORN"] = [2], ["NOT"] = [1], ["MVN"] = [1],
        ["BSL"] = [3], ["BIT"] = [3], ["BIF"] = [3],
        ["SHL"] = [2], ["USHR"] = [2], ["SSHR"] = [2], ["USHL"] = [2], ["SSHL"] = [2], ["SSHLL"] = [2], ["USHLL"] = [2], ["SHRN"] = [2], ["SLI"] = [2], ["SRI"] = [2],
        ["SMIN"] = [2], ["SMAX"] = [2], ["UMIN"] = [2], ["UMAX"] = [2],
        ["CMEQ"] = [2], ["CMGT"] = [2], ["CMGE"] = [2], ["CMLT"] = [2], ["CMLE"] = [2], ["CMHI"] = [2], ["CMHS"] = [2], ["CMTST"] = [2],
        ["FCMEQ"] = [2], ["FCMGT"] = [2], ["FCMGE"] = [2], ["FCMLT"] = [2], ["FCMLE"] = [2],
        ["FCVTZS"] = [1], ["FCVTZU"] = [1], ["SCVTF"] = [1], ["UCVTF"] = [1], ["FCVTN"] = [1], ["FCVTL"] = [1], ["FCVTAS"] = [1], ["FCVTMS"] = [1], ["FCVTPS"] = [1], ["FCVTNS"] = [1],
        ["FRINTM"] = [1], ["FRINTP"] = [1], ["FRINTZ"] = [1], ["FRINTA"] = [1], ["FRINTN"] = [1], ["FRINTI"] = [1], ["FRINTX"] = [1],
        ["XTN"] = [1], ["SQXTN"] = [1], ["UQXTN"] = [1], ["SQXTUN"] = [1],
        ["UZP1"] = [2], ["UZP2"] = [2], ["ZIP1"] = [2], ["ZIP2"] = [2], ["TRN1"] = [2], ["TRN2"] = [2], ["EXT"] = [3], ["TBL"] = [2], ["TBX"] = [3],
        ["REV64"] = [1], ["REV32"] = [1], ["REV16"] = [1],
        ["DUP"] = [1], ["MOVI"] = [1], ["MVNI"] = [1],
        ["FADDP"] = [1, 2], ["ADDP"] = [1, 2], ["FMAXP"] = [1, 2], ["FMINP"] = [1, 2], ["FMAXNMP"] = [1, 2], ["FMINNMP"] = [1, 2],
        ["ADDV"] = [1], ["FMAXV"] = [1], ["FMINV"] = [1], ["FMAXNMV"] = [1], ["FMINNMV"] = [1], ["SADDLV"] = [1], ["UADDLV"] = [1], ["SMAXV"] = [1], ["SMINV"] = [1], ["UMAXV"] = [1], ["UMINV"] = [1],
        ["SMULL"] = [2], ["UMULL"] = [2], ["SMLAL"] = [3], ["UMLAL"] = [3], ["SADDLP"] = [1], ["UADDLP"] = [1], ["SADALP"] = [2], ["UADALP"] = [2],
        ["SQADD"] = [2], ["UQADD"] = [2], ["SQSUB"] = [2], ["UQSUB"] = [2], ["SHADD"] = [2], ["UHADD"] = [2], ["SHSUB"] = [2], ["UHSUB"] = [2], ["SRHADD"] = [2], ["URHADD"] = [2],
        ["CNT"] = [1], ["CLZ"] = [1], ["CLS"] = [1], ["RBIT"] = [1], ["PMUL"] = [2], ["PMULL"] = [2],
        ["SQDMULH"] = [2], ["SQRDMULH"] = [2], ["SABD"] = [2], ["UABD"] = [2], ["SABA"] = [3], ["UABA"] = [3],
    };

    public static string NameOf(string mnemonic, int arity) => $"Simd{mnemonic}{arity}";

    public static IEnumerable<(string Name, int Arity)> Helpers => Mnemonics.SelectMany(kv => kv.Value.Select(arity => (NameOf(kv.Key, arity), arity)));
}
