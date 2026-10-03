using System.Collections.Generic;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using Cpp2IL.Core.Analysis.Idioms;

namespace Cpp2IL.Core.Analysis;

/// <summary>Lower explicit SIMD word selections once their captured source has a known scalar type or layout.</summary>
internal static class IntegerWordExtractionRecovery
{
    internal static bool Run(MethodAnalysisContext method)
    {
        if (method.AppContext.Binary.PointerSizeBytes != 8 || !method.AppContext.Binary.IsLittleEndian
            || !method.ControlFlowGraph!.Instructions.Any(i => i.OpCode == OpCode.ExtractIntegerWord)) return false;
        var changed = false;
        var t = method.AppContext.SystemTypes;
        var definitions=method.ControlFlowGraph.Instructions.Where(i=>i.Destination is LocalVariable)
            .GroupBy(i=>(LocalVariable)i.Destination!).Where(g=>g.Count()==1).ToDictionary(g=>g.Key,g=>g.Single());
        foreach (var block in method.ControlFlowGraph.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            if(instruction is {OpCode:OpCode.ExtractIntegerWord,Operands:[_,_,LocalVariable captured,Immediate {Value:0 or 4} byteOffset]})
            {
                IOperand selected=captured; var position=byteOffset.Value; var visited=new HashSet<LocalVariable>();
                while(selected is LocalVariable local && visited.Add(local) && definitions.TryGetValue(local,out var definition))
                {
                    // W/S writes clear bits 63:32. Follow the read at the definition,
                    // not a wider source value whose high word never reached this register.
                    if (position == 4 && definition.OpCode == OpCode.Move
                        && (definition.IntegerMoveWidth == 32 || definition.FloatingMoveWidth == 32
                            || definition.IntegerToFloatBitMoveWidth == 32
                            || definition is { Operands: [LocalVariable, MemoryOperand], NativeMemoryAccess.RegisterWidth: 32 }))
                    { selected = new Immediate(0); break; }
                    if(definition is {OpCode:OpCode.Move,Operands:[_,LocalVariable moved], NativeMemoryAccess:null, MemoryAccessSize:0}) selected=moved;
                    else if(VectorIdioms.SimdName(definition)=="SimdJOINPAIRS2" && definition.Operands.Count==4)
                        selected=definition.Operands[2]; // A word offset 0/4 belongs to the captured low pair.
                    else if(VectorIdioms.SimdName(definition)=="SimdPAIR2" && definition.Operands.Count==4
                        && definition.NativeSimdOperation is {FirstLane:0 or 1,SecondLane:0 or 1} shape)
                    {
                        selected=definition.Operands[position==0?2:3];
                        position=4*(position==0?shape.FirstLane!.Value:shape.SecondLane!.Value);
                    }
                    else break;
                }
                if(!Equals(selected,captured) || position!=byteOffset.Value)
                {
                    instruction.SetOperand(2,selected);instruction.SetOperand(3,new Immediate(position));changed=true;
                }
            }
            if (instruction is { OpCode: OpCode.ExtractIntegerWord,
                    Operands: [LocalVariable literalDestination, TypeAnalysisContext { FullName: "System.Int32" or "System.UInt32" } literalType,
                        Immediate literal, Immediate { Value: 0 or 4 } literalOffset] })
            {
                var bits = unchecked((uint)((ulong)literal.Value >> (int)(literalOffset.Value * 8)));
                literalDestination.Type = literalType;
                instruction.OpCode = OpCode.Convert;
                instruction.SetOperands(literalDestination, literalType, new Immediate(bits));
                changed = true; continue;
            }
            if (instruction is { OpCode: OpCode.ExtractIntegerWord,
                    Operands: [LocalVariable floatDestination, TypeAnalysisContext { FullName: "System.Int32" or "System.UInt32" } floatWordType,
                        var literalValue, Immediate { Value: 0 or 4 } floatOffset] }
                && (literalValue is FloatLiteral && floatOffset.Value == 0 || literalValue is DoubleLiteral))
            {
                var bits = literalValue is FloatLiteral singleLiteral
                    ? unchecked((uint)System.BitConverter.SingleToInt32Bits(singleLiteral.Value))
                    : unchecked((ulong)System.BitConverter.DoubleToInt64Bits(((DoubleLiteral)literalValue).Value));
                floatDestination.Type = floatWordType;
                instruction.OpCode = OpCode.Convert;
                instruction.SetOperands(floatDestination, floatWordType,
                    new Immediate(unchecked((uint)(bits >> (int)(floatOffset.Value * 8)))));
                changed = true; continue;
            }
            if (instruction is not { OpCode: OpCode.ExtractIntegerWord,
                    Operands: [LocalVariable destination, TypeAnalysisContext { FullName: "System.Int32" or "System.UInt32" } resultType,
                        LocalVariable { Type: { } sourceType } source, Immediate { Value: 0 or 4 } offset] }) continue;
            var inserted = new List<Instruction>();
            IOperand word;
            if(offset.Value==0 && sourceType.FullName is "System.Single" or "System.Int32" or "System.UInt32"
                or "System.Boolean" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char")
            {
                destination.Type=resultType;
                instruction.OpCode=sourceType.FullName=="System.Single"?OpCode.BitCast:OpCode.Convert;
                instruction.SetOperands(destination,resultType,source,sourceType);
                changed=true;continue;
            }
            if (sourceType.FullName is "System.Int64" or "System.UInt64" or "System.Double")
            {
                word = source;
                if (sourceType.FullName == "System.Double")
                {
                    var bits = Local(t.SystemInt64Type);
                    inserted.Add(new(-1, OpCode.BitCast, bits, t.SystemInt64Type, source, sourceType)); word = bits;
                }
                if (offset.Value == 4)
                {
                    var high = Local(t.SystemUInt64Type);
                    inserted.Add(new(-1, OpCode.ShiftRightUnsigned, high, word, new Immediate(32)) { IntegerShiftWidth = 64 }); word = high;
                }
            }
            else
            {
                // The operand is an already captured value. Never replace it with a later reload of its origin.
                if (source.IsThis || sourceType.HasAnyGenericParameters() || !sourceType.IsValueType
                    || TypeSizes.UnboxedSize(sourceType, 8) < offset.Value + 4) continue;
                if (Path(sourceType, offset.Value, 0) is { } path)
                {
                    var owner = source;
                    foreach (var part in path.Take(path.Count - 1))
                    {
                        var nested = Local(part.Type);
                        inserted.Add(new(-1, OpCode.Move, nested, new FieldReference(part.Field, owner, (int)part.Offset)));
                        owner = nested;
                    }
                    var leaf = path[^1]; word = new FieldReference(leaf.Field, owner, (int)leaf.Offset);
                    if (leaf.Type.FullName == "System.Single")
                    {
                        // FCMGT/BSL consume the raw lane bits even when metadata names a float
                        // member. A numeric conv.u4 would destroy negatives, NaNs and -0.
                        var bits = Local(t.SystemUInt32Type);
                        inserted.Add(new(-1, OpCode.BitCast, bits, t.SystemUInt32Type, word, t.SystemSingleType));
                        word = bits;
                    }
                }
                else if (PackedWord(source, sourceType, offset.Value, inserted) is { } packed) word = packed;
                else continue;
            }
            destination.Type = resultType;
            instruction.OpCode = OpCode.Convert; instruction.SetOperands(destination, resultType, word);
            foreach (var added in inserted) added.Address = instruction.Address;
            block.Instructions.InsertRange(block.Instructions.IndexOf(instruction), inserted);
            changed = true;
        }
        return changed;

        IOperand? PackedWord(LocalVariable source, TypeAnalysisContext type, long start, List<Instruction> output)
        {
            // A union can expose both a private integer and public byte/halfword views.
            // Reconstruct the exact four bytes using accessible integral fields; do not
            // require one preferred member name or load padding/reference storage.
            var layout = GenericInstanceFieldLayout.Layout(type, 8).ToArray();
            var definition = type is GenericInstanceTypeAnalysisContext generic ? generic.GenericType : type;
            if (layout.Length != definition.Fields.Count(f => !f.IsStatic) || layout.Any(f => f.Offset < 0)) return null;
            var parts = new List<(FieldAnalysisContext Field, long Offset, int Size)>();
            for (var position = start; position < start + 4;)
            {
                var candidates = layout.Where(f => f.Offset == position
                    && (f.Field.Visibility == FieldAttributes.Public || ConstructorInitializationSummary.SameType(method.DeclaringType, f.Field.DeclaringType))
                    && f.Type.FullName is "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char" or "System.Int32" or "System.UInt32")
                    .Select(f => (f.Field, f.Offset, Size: (int)(TypeSizes.SizeAndAlignment(f.Type, 8)?.Size ?? 0)))
                    .Where(f => f.Size is 1 or 2 or 4 && position + f.Size <= start + 4).OrderByDescending(f => f.Size).ToArray();
                if (candidates.Length == 0) return null;
                parts.Add(candidates[0]); position += candidates[0].Size;
            }
            IOperand combined = new Immediate(0);
            foreach (var part in parts)
            {
                var bits = Local(t.SystemUInt32Type);
                output.Add(new(-1, OpCode.Convert, bits, t.SystemUInt32Type, new FieldReference(part.Field, source, (int)part.Offset)));
                if (part.Size < 4)
                {
                    var masked = Local(t.SystemUInt32Type);
                    output.Add(new(-1, OpCode.And, masked, bits, new Immediate((1L << (part.Size * 8)) - 1)) { IntegerArithmeticWidth = 32 });
                    bits = masked;
                }
                if (part.Offset > start)
                {
                    var shifted = Local(t.SystemUInt32Type);
                    output.Add(new(-1, OpCode.ShiftLeft, shifted, bits, new Immediate((part.Offset - start) * 8)) { IntegerShiftWidth = 32 });
                    bits = shifted;
                }
                var next = Local(t.SystemUInt32Type);
                output.Add(new(-1, OpCode.Or, next, combined, bits) { IntegerArithmeticWidth = 32 });
                combined = next;
            }
            return combined;
        }

        LocalVariable Local(TypeAnalysisContext type)
        {
            var local = new LocalVariable("wordBits", new Register(null, "WORD_BITS_" + method.Locals.Count), type);
            method.Locals.Add(local); return local;
        }
    }

    private static List<(FieldAnalysisContext Field, long Offset, TypeAnalysisContext Type)>? Path(TypeAnalysisContext type, long offset, int depth)
    {
        if (depth >= 8 || type.HasAnyGenericParameters()
            || type is GenericInstanceTypeAnalysisContext { GenericType.Definition.SpecifiedPackingSize: > 0 }) return null;
        var rawLayout = GenericInstanceFieldLayout.Layout(type, 8).ToArray();
        var definition = type is GenericInstanceTypeAnalysisContext instance ? instance.GenericType : type;
        if (rawLayout.Length != definition.Fields.Count(f => !f.IsStatic)
            || ScalarAliasLayout.Read(type, 8) is not { } canonical) return null;
        var layout = canonical.OrderBy(f => f.Offset).ToArray();
        long end = 0;
        var total = TypeSizes.UnboxedSize(type, 8);
        foreach (var field in layout)
        {
            var size = TypeSizes.SizeAndAlignment(field.Type, 8)?.Size ?? 0;
            if (size <= 0 || field.Offset < end || field.Offset + size > total) return null;
            end = field.Offset + size;
        }
        foreach (var field in layout)
        {
            var size = TypeSizes.SizeAndAlignment(field.Type, 8)?.Size ?? 0;
            if (offset < field.Offset || offset - field.Offset + 4 > size) continue;
            if (offset == field.Offset && size == 4 && field.Type.FullName is "System.Int32" or "System.UInt32" or "System.Single")
                return [(field.Field, field.Offset, field.Type)];
            if (field.Type.IsValueType && !ScalarMemoryRecovery.IsScalar(field.Type)
                && Path(field.Type, offset - field.Offset, depth + 1) is { } nested)
            { nested.Insert(0, (field.Field, field.Offset, field.Type)); return nested; }
        }
        return null;
    }
}
