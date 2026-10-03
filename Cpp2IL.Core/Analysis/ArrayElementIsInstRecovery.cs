using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>Keep a covariant array's dynamic element test; its declared element type is only a bound.</summary>
internal static class ArrayElementIsInstRecovery
{
    internal static bool TryRewrite(MethodAnalysisContext method, Instruction call, IOperand klass, MatchContext context)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8 || call.Operands is not [_, LocalVariable result, LocalVariable value, _, ..]
            || !ArrayElementAddressRecovery.Stable(value, context) || !context.HomeBlock.TryGetValue(call, out var block)) return false;
        var chain = new HashSet<Instruction>(); var seen = new HashSet<LocalVariable>();
        IOperand? Resolve(IOperand operand, Instruction use)
        {
            if (operand is not LocalVariable local) return operand;
            if (seen.Count >= 32 || !seen.Add(local) || !ArrayElementAddressRecovery.Stable(local, context)
                || !context.Definitions.TryGetValue(local, out var definition) || !context.Dominates(definition, use)
                || definition is not { OpCode: OpCode.Move, IntegerMoveWidth: 0 or 64, MemoryAccessSize: 0 or 8,
                    FloatingMoveWidth: 0, IntegerToFloatBitMoveWidth: 0, Operands: [_, var source] }
                || definition.NativeMemoryAccess is { Ordered: true }) return null;
            chain.Add(definition); return Resolve(source, definition);
        }
        var offset = RuntimeLayoutContract.Offset(method.AppContext,"Il2CppClass.element_class",0x40);
        if (Resolve(klass,call) is not MemoryOperand { Index: null, Scale: 0, Base: { } classPointer } element || element.Addend != offset
            || Resolve(classPointer,call) is not MemoryOperand { Index: null, Scale: 0, Addend: 0, Base: LocalVariable array }
            || array.Type is not SzArrayTypeAnalysisContext { ElementType: { } elementType }
            || !Inference.ReferenceTypeConstraints.IsReference(elementType) || !ArrayElementAddressRecovery.Stable(array,context)) return false;
        // Preserve null-exception order: collapse only a same-block chain with no
        // intervening call, memory effect or potentially throwing computation.
        if (chain.Count == 0 || chain.Any(i => !ReferenceEquals(context.HomeBlock[i],block))) return false;
        var first=chain.Min(i=>block.Instructions.IndexOf(i));var last=block.Instructions.IndexOf(call);
        if (first<0 || last<=first) return false;
        for(var n=first;n<last;n++)
        {
            var i=block.Instructions[n];
            if(chain.Contains(i) || i.OpCode==OpCode.Nop)continue;
            if(i is not {OpCode:OpCode.Move,Operands:[LocalVariable,LocalVariable or Immediate]})return false;
        }
        foreach(var i in chain)
            if(i.Destination is LocalVariable local && context.DistinctReaders(local).Any(r=>!chain.Contains(r)&&!ReferenceEquals(r,call)))return false;
        call.OpCode=OpCode.ArrayElementIsInst;call.SetOperands(result,value,array);result.Type=elementType;
        foreach(var instruction in chain)
        {
            // Retirement archives the original operands/address before semantic replacement.
            instruction.OpCode=OpCode.Nop;instruction.SetOperands();
        }
        return true;
    }
}
