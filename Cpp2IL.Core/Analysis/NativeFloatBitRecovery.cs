using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Inference;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis;

/// <summary>A proven native integer consumer observes a floating value's representation, not its numeric conversion.</summary>
internal static class NativeFloatBitRecovery
{
    public static bool Run(MethodAnalysisContext method)
    {
        MatchContext? context = null;
        HashSet<LocalVariable>? addressing = null;
        var changed = false;
        foreach (var block in method.ControlFlowGraph!.Blocks)
        foreach (var instruction in block.Instructions.ToArray())
        {
            var comparison = instruction.OpCode is >= OpCode.CheckEqual and <= OpCode.CheckLessOrEqual;
            var shift = instruction.OpCode is OpCode.ShiftLeft or OpCode.ShiftRight or OpCode.ShiftRightUnsigned;
            var width = comparison ? instruction.IntegerComparisonWidth : shift ? instruction.IntegerShiftWidth : instruction.IntegerArithmeticWidth;
            if (width is not (32 or 64) || instruction.Operands is not [LocalVariable result, var left, var right]
                || instruction.NativeMemoryAccess != null || instruction.MemoryAccessSize != 0
                || !(comparison || shift || instruction.OpCode is OpCode.And or OpCode.Or or OpCode.Xor or OpCode.Add or OpCode.Subtract or OpCode.Multiply)) continue;
            var floatingName = width == 32 ? "System.Single" : "System.Double";
            bool Floating(IOperand value) => value is LocalVariable { Type: { } type } && type.FullName == floatingName
                || width == 32 && value is FloatLiteral || width == 64 && value is DoubleLiteral;
            bool Integer(IOperand value) => value is Immediate || value is LocalVariable { Type.FullName:
                "System.Int32" or "System.UInt32" or "System.Int64" or "System.UInt64" or "System.Byte" or "System.SByte" or "System.Int16" or "System.UInt16" or "System.Char" or "System.Boolean" };
            if (!(Floating(left) || Floating(right)) || !(Floating(left) || Integer(left))
                || !(Integer(right) || !shift && Floating(right))) continue;
            context ??= new MatchContext(method);
            addressing ??= InferenceContext.Build(method).Addressing;
            if (context.MultiplyDefined.Contains(result) || method.ParameterLocals.Contains(result)
                || addressing.Contains(result)) continue;
            var types = method.AppContext.SystemTypes;
            var integerType = width == 32 ? types.SystemInt32Type : types.SystemInt64Type;
            var floatingType = width == 32 ? types.SystemSingleType : types.SystemDoubleType;
            var captures = new List<Instruction>();
            IOperand Bits(IOperand value)
            {
                if (value is FloatLiteral f) return new Immediate(BitConverter.ToInt32(BitConverter.GetBytes(f.Value), 0));
                if (value is DoubleLiteral d) return new Immediate(BitConverter.DoubleToInt64Bits(d.Value));
                if (!Floating(value)) return value;
                // Parameter binding still uses names during emission. A synthetic temporary must never
                // borrow an existing local or parameter name, including an unused signature parameter.
                var suffix = method.Locals.Count;
                var names = new HashSet<string>(method.Locals.Select(l => l.Name).Concat(method.Parameters.Select(p => p.ParameterName)));
                string name;
                do name = "FLOAT_BITS_" + suffix++; while (names.Contains(name));
                var local = new LocalVariable(name, new Register(null, name), integerType);
                method.Locals.Add(local);
                captures.Add(new Instruction(-1, OpCode.BitCast, local, integerType, value, floatingType) { Address = instruction.Address });
                return local;
            }
            var first = Bits(left);var second = Bits(right);
            if (captures.Count > 0)
            {
                block.Instructions.InsertRange(block.Instructions.IndexOf(instruction), captures);
                foreach (var branch in method.ControlFlowGraph.Instructions.Where(i => i.OpCode is OpCode.Jump or OpCode.ConditionalJump))
                    if (ReferenceEquals(branch.Operands[0], instruction)) branch.SetOperand(0, captures[0]);
            }
            instruction.SetOperand(1, first);instruction.SetOperand(2, second);
            IntegerResultRetyping.Set(result, comparison ? types.SystemBooleanType : integerType, context, propagate: false);
            changed = true;
        }
        return changed;
    }
}
