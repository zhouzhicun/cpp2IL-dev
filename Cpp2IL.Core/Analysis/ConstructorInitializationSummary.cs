using System;
using System.Collections.Generic;
using System.Linq;
using System.Runtime.CompilerServices;
using System.Reflection;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;

namespace Cpp2IL.Core.Analysis;

/// <summary>A complete, linear native constructor: one base call and ordered field initializers on either side.
/// This reads the initial ISIL, before optimizations can discard unknown memory effects.</summary>
internal sealed record ConstructorInitializationSummary(MethodAnalysisContext BaseConstructor,
    ConstructorInitializationSummary.Value[] BaseArguments, ConstructorInitializationSummary.Store[] Stores)
{
    // Calls are replayed by the constructor, not discarded as bookkeeping. Keep
    // their order and arguments; no field store may move across this boundary.
    internal sealed record Call(MethodAnalysisContext Method, Value[] Arguments);
    internal Call[] PostInitializationCalls { get; init; } = [];
    internal sealed record Value(int Parameter, IOperand? Constant, int Width, long ThisOffset = 0); // -1 this, -2 constant, -3 unknown
    internal sealed record Store(FieldAnalysisContext Field, int Offset, NativeMemoryAccess Access, Value Value, bool BeforeBase = false);
    private sealed record Cached(ConstructorInitializationSummary? Summary);
    private static readonly ConditionalWeakTable<MethodAnalysisContext, Cached> Cache = new();

    internal static ConstructorInitializationSummary? Get(MethodAnalysisContext constructor) => Cache.GetValue(constructor, c =>
    {
        if (c.Definition == null || c.DeclaringType == null || c.UnderlyingPointer == 0
            || c.AppContext.InstructionSet is not NewArmV8InstructionSet) return new(null);
        // Never analyze or mutate a callee's shared CFG from within its caller's analysis.
        try
        {
            var isolated = new MethodAnalysisContext(c.Definition, c.DeclaringType);
            isolated.EnsureRawBytes();
            if (isolated.RawBytes.Length is <= 0 or > 1024) return new(null);
            var isa = new NewArmV8InstructionSet();
            return new(Read(c, isa.GetIsilFromMethod(isolated), isa.GetParameterOperandsFromMethod(isolated), UnusedHiddenInput));
        }
        catch (Exception) { return new(null); } // Missing/unsupported native evidence does not prove an initializer.
    }).Summary;

    private static bool UnusedHiddenInput(MethodAnalysisContext callee, IOperand input)
    {
        if (callee.Definition == null || callee.DeclaringType == null || callee.UnderlyingPointer == 0
            || callee.GenericParameters.Count != 0 || callee.DeclaringType.HasAnyGenericParameters()
            || input is not Register register) return false;
        // Query an isolated body and the actual ABI lane. A non-generic signature
        // alone does not prove that its hidden MethodInfo parameter is unread.
        var isolated = new MethodAnalysisContext(callee.Definition, callee.DeclaringType);
        isolated.EnsureRawBytes();
        var parameters = new NewArmV8InstructionSet().GetParameterOperandsFromMethod(isolated);
        return parameters.LastOrDefault() is Register hidden && hidden.Name == register.Name
            && hidden.Name.StartsWith("X") && int.TryParse(hidden.Name.Substring(1), out var number)
            && Arm64IncomingRegisterUse.IsUnused(isolated, number);
    }

    internal static bool SameType(TypeAnalysisContext? a, TypeAnalysisContext? b) => a != null && b != null
        && a.FullName == b.FullName && ReferenceEquals(a.DeclaringAssembly, b.DeclaringAssembly);
    internal static bool SameMethod(MethodAnalysisContext a, MethodAnalysisContext b) => ReferenceEquals(a, b)
        || a.Definition != null && ReferenceEquals(a.Definition, b.Definition) && SameType(a.DeclaringType, b.DeclaringType);

    internal static int Width(TypeAnalysisContext type)
    {
        if (type.HasAnyGenericParameters() || type is ByRefTypeAnalysisContext or PointerTypeAnalysisContext) return 0;
        if (!type.IsValueType) return 64;
        if (type.IsEnumType) return type.Fields.FirstOrDefault(f => !f.IsStatic) is { } f ? Width(f.FieldType) : 0;
        return type.FullName switch
        {
            "System.Boolean" or "System.Byte" or "System.SByte" or "System.Char" or "System.Int16" or "System.UInt16"
                or "System.Int32" or "System.UInt32" or "System.Single" => 32,
            "System.Int64" or "System.UInt64" or "System.Double" => 64,
            _ => 0
        };
    }
    private static bool Floating(TypeAnalysisContext type) => type.FullName is "System.Single" or "System.Double";

    internal static ConstructorInitializationSummary? Read(MethodAnalysisContext constructor, IReadOnlyList<Instruction> body,
        IReadOnlyList<IOperand> parameters, Func<MethodAnalysisContext, IOperand, bool>? unusedHidden = null)
    {
        var owner = constructor.DeclaringType;
        if (owner == null || owner.IsValueType || owner.IsInterface || owner.IsAbstract || owner.HasAnyGenericParameters()
            || constructor.Name != ".ctor" || constructor.IsStatic || !constructor.IsVoid || constructor.GenericParameters.Count != 0
            || body.Count is 0 or > 256 || parameters.Count < constructor.Parameters.Count + 1
            || (owner.Attributes & TypeAttributes.LayoutMask) == TypeAttributes.ExplicitLayout) return null;
        var registers = new Dictionary<string, Value>();
        for (var p = 0; p <= constructor.Parameters.Count; p++)
        {
            var width = p == 0 ? 64 : Width(constructor.Parameters[p - 1].ParameterType);
            if (width == 0 || parameters[p] is not Register reg || registers.ContainsKey(reg.Name)) return null;
            registers[reg.Name] = new(p - 1, null, width);
        }
        var stack = new Dictionary<(long Offset, int Size), Value>();
        var stores = new List<Store>();
        var calls = new List<Call>();
        long sp = 0;
        MethodAnalysisContext? baseConstructor = null;
        Value[]? baseArguments = null;
        var returned = false;
        void ClobberCallRegisters()
        {
            for (var r = 0; r <= 18; r++) registers.Remove("X" + r);
            registers.Remove("X30");
            for (var r = 0; r < 32; r++)
            {
                if (r < 8 || r >= 16)
                {
                    registers.Remove("V" + r);
                    registers.Remove("V" + r + "_L");
                }
                // AAPCS64 preserves only the low 64 bits of V8-V15. Synthetic
                // lane aliases must obey the same clobbers as the physical bank.
                registers.Remove("V" + r + "_H");
            }
        }
        Value Source(IOperand source) => source switch
        {
            Register r when registers.TryGetValue(r.Name, out var v) => v,
            Immediate i => new(-2, i, 64),
            FloatLiteral f => new(-2, f, 32),
            DoubleLiteral d => new(-2, d, 64),
            _ => new(-3, null, 0)
        };
        bool Compatible(Value value, TypeAnalysisContext type, bool allowThis = false)
        {
            if (allowThis && value is { Parameter: -1, ThisOffset: 0, Width: 64 })
            {
                for (var ancestor = owner; ancestor != null; ancestor = ancestor.BaseType)
                    if (SameType(ancestor, type)) return true;
                return false;
            }
            if (value.Parameter >= 0) return SameType(constructor.Parameters[value.Parameter].ParameterType, type)
                && value.Width >= Width(type);
            return value is { Parameter: -2, Constant: Immediate i } && !Floating(type)
                && (type.FullName != "System.Boolean" || i.Value is 0 or 1)
                && (type.IsValueType || i.Value == 0) && Width(type) != 0
                || value is { Parameter: -2, Constant: FloatLiteral } && type.FullName == "System.Single"
                || value is { Parameter: -2, Constant: DoubleLiteral } && type.FullName == "System.Double";
        }
        foreach (var instruction in body)
        {
            if (instruction.OpCode == OpCode.Nop)
            {
                // A proven GC helper has no managed effect, but its ABI clobbers still apply.
                if (instruction.ResolvedCallName != null) ClobberCallRegisters();
                continue;
            }
            if (returned) return null;
            if (instruction is { OpCode: OpCode.ShiftStack, Operands: [Immediate delta] })
            {
                sp += delta.Value;
                if (sp is > 0 or < -4096) return null;
                continue;
            }
            if (instruction.OpCode == OpCode.Return && instruction.Operands.Count == 0)
            {
                if (sp != 0) return null;
                returned = true; continue;
            }
            if (instruction.OpCode == OpCode.CallVoid)
            {
                var callee = instruction.Operands[0] as MethodAnalysisContext ?? instruction.PreResolvedMethod;
                if (baseConstructor != null && callee is { IsVoid: true, DeclaringType: { } declaring }
                    && callee.Name != ".ctor" && callee.GenericParameters.Count == 0
                    && !declaring.HasAnyGenericParameters())
                {
                    var argumentTypes = (callee.IsStatic ? Enumerable.Empty<TypeAnalysisContext>() : new[] { declaring })
                        .Concat(callee.Parameters.Select(p => p.ParameterType)).ToArray();
                    if (instruction.Operands.Count < argumentTypes.Length + 1
                        || instruction.Operands.Count > argumentTypes.Length + 2
                        || instruction.Operands.Count == argumentTypes.Length + 2
                            && Source(instruction.Operands[^1]) is not { Parameter: -2, Constant: Immediate { Value: 0 } }
                            && unusedHidden?.Invoke(callee, instruction.Operands[^1]) != true) return null;
                    var arguments = instruction.Operands.Skip(1).Take(argumentTypes.Length).Select(Source).ToArray();
                    if (arguments.Where((v, p) => !Compatible(v, argumentTypes[p], true)).Any()) return null;
                    calls.Add(new(callee, arguments));
                    ClobberCallRegisters();
                    continue;
                }
                if (baseConstructor != null || callee is not { Name: ".ctor", IsStatic: false, IsVoid: true }
                    || callee.DeclaringType == null || callee.GenericParameters.Count != 0 || callee.DeclaringType.HasAnyGenericParameters()) return null;
                var ancestor = owner.BaseType;
                while (ancestor != null && !SameType(ancestor, callee.DeclaringType)) ancestor = ancestor.BaseType;
                if (ancestor == null || instruction.Operands.Count < callee.Parameters.Count + 2
                    || instruction.Operands.Count > callee.Parameters.Count + 3
                    || Source(instruction.Operands[1]) is not { Parameter: -1, ThisOffset: 0, Width: 64 }) return null;
                if (instruction.Operands.Count == callee.Parameters.Count + 3
                    && Source(instruction.Operands[^1]) is not { Parameter: -2, Constant: Immediate { Value: 0 } }) return null;
                baseArguments = instruction.Operands.Skip(2).Take(callee.Parameters.Count).Select(Source).ToArray();
                if (baseArguments.Where((v, p) => !Compatible(v, callee.Parameters[p].ParameterType)).Any()) return null;
                baseConstructor = callee;
                // Calls invalidate volatile registers even when the current summary only consumes saved aliases.
                ClobberCallRegisters();
                continue;
            }
            // Managed Boolean parameters are canonical 0/1 values. An ARM64
            // AND #1 only preserves that value; it is not an arbitrary integer mask.
            if (instruction is { OpCode: OpCode.And, IntegerArithmeticWidth: 32,
                    Operands: [Register booleanResult, var booleanSource, Immediate { Value: 1 }] }
                && Source(booleanSource) is { Parameter: >= 0, Width: 32 } booleanValue
                && constructor.Parameters[booleanValue.Parameter].ParameterType.FullName == "System.Boolean")
            {
                registers[booleanResult.Name] = booleanValue;
                continue;
            }
            if (instruction is { OpCode: OpCode.Add, IntegerArithmeticWidth: 64,
                Operands: [Register adjusted, var origin, Immediate displacement] })
            {
                // Pre/post-indexed stores update the physical base. Keep the object-relative
                // address separate from the managed receiver and validate every subsequent store.
                var pointer = Source(origin);
                if (pointer is not { Parameter: -1, Width: 64 }
                    || displacement.Value is < -1048576 or > 1048576) return null;
                var offset = pointer.ThisOffset + displacement.Value;
                if (offset is < 0 or > 1048576) return null;
                registers[adjusted.Name] = pointer with { ThisOffset = offset };
                continue;
            }
            if (instruction is not { OpCode: OpCode.Move, Operands: [var destination, var input] }) return null;
            var value = Source(input);
            if (instruction.NativeMemoryAccess is { } memory)
            {
                if (memory.Ordered || memory.Signed || memory.ByteCount != instruction.MemoryAccessSize
                    || memory.ByteCount is not (1 or 2 or 4 or 8) || memory.RegisterWidth is not (32 or 64)) return null;
                if (destination is StackOffset saved)
                {
                    var offset = sp + saved.Offset;
                    if (offset < sp || offset + memory.ByteCount > 0) return null;
                    foreach (var key in stack.Keys.Where(k => k.Offset < offset + memory.ByteCount && offset < k.Offset + k.Size).ToArray()) stack.Remove(key);
                    stack[(offset, memory.ByteCount)] = value.Width <= memory.ByteCount * 8 ? value : new(-3, null, 0);
                    continue;
                }
                if (input is StackOffset loaded && destination is Register restored)
                {
                    registers[restored.Name] = stack.TryGetValue((sp + loaded.Offset, memory.ByteCount), out var savedValue) ? savedValue : new(-3, null, 0);
                    continue;
                }
                if (destination is not MemoryOperand { Base: var through, Index: null, Scale: 0 } address
                    || through == null || Source(through).Parameter != -1 || address.Addend < 0 || address.Addend > int.MaxValue) return null;
                if (calls.Count != 0) return null;
                var fieldOffset = Source(through).ThisOffset + address.Addend;
                var fields = new List<FieldAnalysisContext>();
                for (var type = owner; type != null; type = type.BaseType)
                    fields.AddRange(type.Fields.Where(f => !f.IsStatic && f.Offset >= 0 && f.Offset <= fieldOffset
                        && fieldOffset - f.Offset < (TypeSizes.SizeAndAlignment(f.FieldType, 8)?.Size ?? 0)));
                if (fields.Count != 1) return null;
                var field = fields[0];
                if (field.Offset != fieldOffset || TypeSizes.SizeAndAlignment(field.FieldType, 8)?.Size != memory.ByteCount
                    || Floating(field.FieldType) != memory.Floating || !Compatible(value, field.FieldType)) return null;
                stores.Add(new(field, (int)fieldOffset, memory, value, baseConstructor == null));
                continue;
            }
            if (instruction.MemoryAccessSize != 0 || destination is not Register result || input is not (Register or Immediate or FloatLiteral or DoubleLiteral)) return null;
            var moveWidth = instruction.IntegerMoveWidth != 0 ? instruction.IntegerMoveWidth
                : instruction.FloatingMoveWidth != 0 ? instruction.FloatingMoveWidth : instruction.SimdMoveWidth;
            // Unproved pure register copies may be irrelevant (e.g. generated SIMD aliases).
            // Kill their destination fact; a later semantic use must still have a proved value.
            if (moveWidth is not (32 or 64 or 128)) { registers[result.Name] = new(-3, null, 0); continue; }
            if (value is { Parameter: -2, Constant: Immediate immediate })
                value = new(-2, new Immediate(moveWidth == 32 ? unchecked((long)(uint)immediate.Value) : immediate.Value), moveWidth);
            else if (value.Width > moveWidth) value = new(-3, null, 0);
            registers[result.Name] = value;
        }
        return returned && baseConstructor != null ? new(baseConstructor, baseArguments!, stores.ToArray())
            { PostInitializationCalls = calls.ToArray() } : null;
    }
}
