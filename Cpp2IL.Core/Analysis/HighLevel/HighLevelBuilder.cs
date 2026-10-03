using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Analysis.Unity;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Analysis.HighLevel;

public static class HighLevelBuilder
{
    public static HighLevelMethod Build(MethodAnalysisContext method)
    {
        var cfg = method.ControlFlowGraph ?? throw new InvalidOperationException("Analyze the method before building high-level expressions.");
        var map = UnityMemberMap.GetOrCreate(method.AppContext);
        var locals = new Dictionary<LocalVariable, HighLocal>();
        var diagnostics = new List<HighDiagnostic>();
        if (method.NativeUnwindIssue != null || method.NativeUnwindInfo is { } frame &&
            (frame.ExceptionDataIssue != null || frame.Lsda != 0 || frame.CallSites.Any(s => s.LandingPad != 0)))
            diagnostics.Add(new(method.UnderlyingPointer, "Native exception regions require structured exception recovery before C# emission"));
        HighLocal Local(LocalVariable local)
        {
            if (!locals.TryGetValue(local, out var result))
                locals[local] = result = new(locals.Count, local.Name, local.Type, local.ParameterIndex, local.IsThis);
            return result;
        }
        foreach (var local in method.ParameterLocals.Concat(method.Locals)) Local(local);
        var blocks = new List<HighBlock>();
        foreach (var block in cfg.Blocks)
        {
            var statements = new List<HighStatement>();
            foreach (var i in block.Instructions)
            {
                var evidence = new HighEvidence(i.Address, i.OpCode, i.IntegerArithmeticWidth, i.IntegerComparisonWidth,
                    i.FloatingArithmeticWidth, i.MemoryAccessSize, i.IntegerMoveWidth, i.FloatingMoveWidth,
                    i.IntegerToFloatBitMoveWidth, $"{i.NativeMemoryAccess};{i.NativeMemoryLane};{i.NativeSimdOperation}",
                    i.IntegerShiftWidth, i.NativeMemoryAccess is { Ordered: true } || i.NativeMemoryLane != null || i.NativeSimdOperation != null,
                    i.RequiresVirtualDispatch);
                HighValue? target = null, value = null; int? jump = null;
                var kind = HighStatementKind.Unsupported;
                switch (i.OpCode)
                {
                    case OpCode.Nop: kind = HighStatementKind.Nop; break;
                    case OpCode.Move when i.Operands.Count == 2:
                        kind = HighStatementKind.Assign; target = Value(i.Operands[0], true);
                        value = Value(i.Operands[1], false, target.Type); break;
                    case OpCode.Call: case OpCode.CallVoid:
                        var first = i.OpCode == OpCode.Call ? 2 : 1;
                        if (!i.HasSignatureArguments || i.Operands[0] is not MethodAnalysisContext callee
                            || i.Operands.Count != first + callee.Parameters.Count + (callee.IsStatic ? 0 : 1))
                        { value = Unknown("Call lacks an exact managed signature/argument layout"); break; }
                        var arguments = i.Operands.Skip(first).Select((o, n) => Value(o, false,
                            !callee.IsStatic && n == 0 ? callee.DeclaringType : callee.Parameters[n - (callee.IsStatic ? 0 : 1)].ParameterType)).ToList().AsReadOnly();
                        value = new(HighValueKind.Call, callee.ReturnType,
                            arguments.Aggregate(HighEffects.Call | HighEffects.MayThrow | HighEffects.ReadMemory | HighEffects.WriteMemory,
                                (effects, argument) => effects | argument.Effects), arguments)
                        { Method = callee, Accessor = map.Accessor(callee) };
                        kind = i.OpCode == OpCode.Call ? HighStatementKind.Assign : HighStatementKind.Evaluate;
                        if (kind == HighStatementKind.Assign) target = Value(i.Operands[1], true);
                        break;
                    case OpCode.Return:
                        kind = HighStatementKind.Return;
                        if (i.Operands.Count != 0) value = Value(i.Operands[0], false, method.ReturnType);
                        break;
                    case OpCode.Jump when i.Operands is [Block destination]:
                        kind = HighStatementKind.Jump; jump = destination.ID; break;
                    case OpCode.ConditionalJump when i.Operands is [Block destination, var condition]:
                        kind = HighStatementKind.ConditionalJump; jump = destination.ID;
                        value = Value(condition, false, method.AppContext.SystemTypes.SystemBooleanType); break;
                    case OpCode.Convert when i.Operands.Count >= 3 && i.Operands[1] is TypeAnalysisContext converted:
                        kind = HighStatementKind.Assign; target = Value(i.Operands[0], true);
                        var source = Value(i.Operands[2]);
                        value = new(HighValueKind.Convert, converted, source.Effects, new[] { source }); break;
                    case OpCode.Not: case OpCode.Negate:
                        if (i.Operands.Count != 2) { value = Unknown("Invalid unary operands"); break; }
                        kind = HighStatementKind.Assign; target = Value(i.Operands[0], true);
                        var input = Value(i.Operands[1]);
                        value = new(HighValueKind.Unary, target.Type, input.Effects, new[] { input }) { Operation = i.OpCode }; break;
                    default:
                        if (IsBinary(i.OpCode) && i.Operands.Count == 3)
                        {
                            kind = HighStatementKind.Assign; target = Value(i.Operands[0], true);
                            var args = new[] { Value(i.Operands[1]), Value(i.Operands[2]) };
                            value = new(HighValueKind.Binary, target.Type, args[0].Effects | args[1].Effects, args) { Operation = i.OpCode };
                        }
                        else value = Unknown("Unsupported instruction " + i.OpCode);
                        break;
                }
                var effects = (target?.Effects ?? HighEffects.None) | (value?.Effects ?? HighEffects.None);
                if (kind == HighStatementKind.Assign && target?.Kind is HighValueKind.Field or HighValueKind.ArrayElement) effects |= HighEffects.WriteMemory;
                statements.Add(new(kind, evidence, target, value, jump, effects));

                HighValue Unknown(string reason)
                {
                    diagnostics.Add(new(i.Address, reason));
                    return new(HighValueKind.Unsupported, null, HighEffects.Unknown, Array.Empty<HighValue>()) { Text = reason };
                }
                HighValue Value(IOperand operand, bool location = false, TypeAnalysisContext? hint = null)
                {
                    var none = Array.Empty<HighValue>();
                    switch (operand)
                    {
                        case LocalVariable local:
                            var symbol = Local(local);
                            if (symbol.Type == null) diagnostics.Add(new(i.Address, "Unresolved local type: " + symbol.Name));
                            return new(HighValueKind.Local, symbol.Type, HighEffects.None, none) { Local = symbol };
                        case Immediate integer:
                            return new(HighValueKind.Integer, hint, HighEffects.None, none) { Integer = integer.Value };
                        case FloatLiteral f:
                            return new(HighValueKind.Float, method.AppContext.SystemTypes.SystemSingleType, HighEffects.None, none) { Floating = f.Value };
                        case DoubleLiteral d:
                            return new(HighValueKind.Float, method.AppContext.SystemTypes.SystemDoubleType, HighEffects.None, none) { Floating = d.Value };
                        case StringLiteral s:
                            return new(HighValueKind.String, method.AppContext.SystemTypes.SystemStringType, HighEffects.None, none) { Text = s.Value };
                        case FieldReference field:
                            var owners = field.Field.IsStatic ? none : new[] { Value(field.Local) };
                            return new(HighValueKind.Field, field.Field.FieldType,
                                HighEffects.MayThrow | (location ? HighEffects.None : HighEffects.ReadMemory), owners)
                            { Field = field.Field, Integer = field.Offset };
                        case ArrayAccess access:
                            var a = Value(access.Array); var index = Value(access.Index, false, method.AppContext.SystemTypes.SystemInt32Type);
                            return new(HighValueKind.ArrayElement, (a.Type as SzArrayTypeAnalysisContext)?.ElementType,
                                HighEffects.MayThrow | (location ? HighEffects.None : HighEffects.ReadMemory) | a.Effects | index.Effects, new[] { a, index });
                        case ArrayLength length:
                            return new(HighValueKind.ArrayLength, method.AppContext.SystemTypes.SystemInt32Type,
                                HighEffects.MayThrow | HighEffects.ReadMemory, new[] { Value(length.Array) });
                        case AddressOf address:
                            var addressed = Value(address.Target, true);
                            return new(HighValueKind.Address, addressed.Type == null ? null : new ByRefTypeAnalysisContext(addressed.Type),
                                addressed.Effects, new[] { addressed });
                        default: return Unknown("Unsupported operand " + operand.GetType().Name + ": " + operand);
                    }
                }
            }
            blocks.Add(new(block.ID, block.Successors.Select(b => b.ID).ToList().AsReadOnly(), statements.AsReadOnly()));
        }
        return new(method, cfg.EntryBlock.ID, locals.Values.OrderBy(l => l.Id).ToList().AsReadOnly(), blocks.AsReadOnly(), diagnostics.AsReadOnly());
    }

    private static bool IsBinary(OpCode op) => op is OpCode.Add or OpCode.Subtract or OpCode.Multiply or OpCode.Divide
        or OpCode.DivideUnsigned or OpCode.Modulo or OpCode.And or OpCode.Or or OpCode.Xor or OpCode.ShiftLeft
        or OpCode.ShiftRight or OpCode.ShiftRightUnsigned or OpCode.CheckEqual or OpCode.CheckNotEqual
        or OpCode.CheckGreater or OpCode.CheckLess or OpCode.CheckGreaterOrEqual or OpCode.CheckLessOrEqual
        or OpCode.CheckGreaterUnsigned or OpCode.CheckLessUnsigned or OpCode.CheckGreaterOrEqualUnsigned or OpCode.CheckLessOrEqualUnsigned;
}
