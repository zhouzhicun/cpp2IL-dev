using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

public abstract class BaseCallingConventionResolver
{
    /// <summary>Known power-of-two alignment of SP at method entry; 1 makes no alignment assumption.</summary>
    public virtual int EntryStackPointerAlignment => 1;

    public static bool IsFloatingPoint(TypeAnalysisContext type)
        => type == type.AppContext.SystemTypes.SystemSingleType || type == type.AppContext.SystemTypes.SystemDoubleType;

    protected static bool IsFloatingPoint(ParameterAnalysisContext par) => IsFloatingPoint(par.ParameterType);

    /// <summary>The register class a parameter travels in and how many consecutive registers of it the parameter
    /// occupies (a small struct spans two integer registers, a homogeneous float aggregate one float register per
    /// field). Only the first register is the ISIL operand; the rest are consumed so the following arguments map.</summary>
    protected virtual (bool IsFloat, int Count) ParameterRegisterSlots(ParameterAnalysisContext par) => (IsFloatingPoint(par), 1);

    public abstract Register ReturnRegister(MethodAnalysisContext ctx);

    public abstract bool ReturnsViaHiddenBuffer(MethodAnalysisContext ctx);

    /// <summary>A small composite (9..16 bytes, not all-float) comes back in two integer registers.</summary>
    public virtual bool ReturnsInRegisterPair(MethodAnalysisContext ctx) => false;

    public abstract Register? HiddenReturnBufferRegister(MethodAnalysisContext ctx);

    public abstract IOperand[] ResolveForManaged(MethodAnalysisContext ctx);

    /// <summary>Incoming implementation ABI. Indirect MethodInfo adapters retain ResolveForManaged.</summary>
    public virtual IOperand[] ResolveForNativeBody(MethodAnalysisContext ctx) => ResolveForManaged(ctx);
    public virtual IOperand? NativeBodyReturnBuffer(MethodAnalysisContext ctx) => HiddenReturnBufferRegister(ctx);

    protected abstract (string[] Integer, string[] Float) RawRegisters(ApplicationAnalysisContext app);

    // MSVC style: argument slot n is integer register n or float register n, not both
    protected virtual bool UsesShadowedArgumentSlots(ApplicationAnalysisContext app) => false;

    // false when the return buffer pointer lives outside the argument registers (e.g. arm64 uses x8)
    protected virtual bool HiddenBufferConsumesArgumentSlot => true;

    public IOperand[] ResolveForUnmanaged(ApplicationAnalysisContext app, ulong target)
    {
        // We don't know the callee's signature, so preserve every argument register.

        var (integerRegisters, floatRegisters) = RawRegisters(app);
        return integerRegisters.Concat(floatRegisters).Select(name => (IOperand)new Register(null, name)).ToArray();
    }

    public bool HasRawArgumentLayout(Instruction call, ApplicationAnalysisContext app) => HasRawArgumentLayout(call, app, null);

    /// <param name="parameterLocals">The calling method's own parameter locals: they keep their incoming register's
    /// name for good, so one of them forwarded into another argument slot (mov x1, x2 before the call) is a value,
    /// not a shuffled layout.</param>
    public bool HasRawArgumentLayout(Instruction call, ApplicationAnalysisContext app, ICollection<LocalVariable>? parameterLocals)
    {
        var (integerRegisters, floatRegisters) = RawRegisters(app);
        var argBase = ArgBase(call);

        if (call.Operands.Count != argBase + integerRegisters.Length + floatRegisters.Length + call.NativeStackArguments.Count)
            return false;

        if (call.CallArgumentLayout == CallArgumentLayout.Signature) return false;
        if (call.CallArgumentLayout == CallArgumentLayout.NativeRegisters) return true;

        // the operands are positional: copy propagation may have put the value's own local (this, a cast result) in a
        // slot, so a name that is not an argument register at all is fine; a different argument register is not
        for (var i = 0; i < integerRegisters.Length; i++)
        {
            var operand = call.Operands[argBase + i];
            var name = RegisterName(operand);
            if (name != integerRegisters[i] && name != null && integerRegisters.Contains(name) && !IsParameterValue(operand, parameterLocals))
                return false;
        }

        for (var i = 0; i < floatRegisters.Length; i++)
        {
            var operand = call.Operands[argBase + integerRegisters.Length + i];
            var name = RegisterName(operand);
            if (name != floatRegisters[i] && name != null && floatRegisters.Contains(name) && !IsParameterValue(operand, parameterLocals))
                return false;
        }

        return true;
    }

    private static bool IsParameterValue(IOperand operand, ICollection<LocalVariable>? parameterLocals) =>
        operand is LocalVariable local && (local.IsThis || parameterLocals?.Contains(local) == true);

    public void RemapRawArguments(Instruction call, MethodAnalysisContext resolved) => RemapRawArguments(call, resolved, null);

    // TODO Fix handling of params on the stack here
    public void RemapRawArguments(Instruction call, MethodAnalysisContext resolved, ICollection<LocalVariable>? parameterLocals)
    {
        if (MappedArguments(call, resolved, parameterLocals) is not { } operands) return;
        call.SetOperands(operands);
        call.CallArgumentLayout = CallArgumentLayout.Signature;
    }

    internal bool CanRemapRawArguments(Instruction call, MethodAnalysisContext resolved, ICollection<LocalVariable>? parameterLocals)
        => MappedArguments(call, resolved, parameterLocals) != null;

    private List<IOperand>? MappedArguments(Instruction call, MethodAnalysisContext resolved, ICollection<LocalVariable>? parameterLocals)
    {
        var app = resolved.AppContext;

        if (!HasRawArgumentLayout(call, app, parameterLocals))
            return null;

        if (this is Arm64CallingConventionResolver arm64)
        {
            if (Arm64RawArgumentMap.Read(call, resolved, arm64, parameterLocals) is not { } map) return null;
            return call.Operands.Take(ArgBase(call)).Concat(map.Arguments.Where(a => a.Length != 0).Select(a => a[0])).ToList();
        }

        var (integerRegisters, floatRegisters) = RawRegisters(app);
        var argBase = ArgBase(call);

        var slots = new List<(bool IsFloat, bool Emit)>();
        if (ReturnsViaHiddenBuffer(resolved) && HiddenBufferConsumesArgumentSlot)
            slots.Add((false, false));
        if (!resolved.IsStatic)
            slots.Add((false, true));
        foreach (var parameter in resolved.Parameters)
        {
            var (isFloat, count) = ParameterRegisterSlots(parameter);
            slots.Add((isFloat, true));
            for (var extra = 1; extra < count; extra++)
                slots.Add((isFloat, false)); // the rest of a multi-register parameter
        }
        slots.Add((false, true)); // the MethodInfo argument

        var operands = new List<IOperand>(argBase + slots.Count);
        for (var i = 0; i < argBase; i++)
            operands.Add(call.Operands[i]);

        if (UsesShadowedArgumentSlots(app))
        {
            if (slots.Count - 1 > integerRegisters.Length) return null;
            for (var slot = 0; slot < slots.Count && slot < integerRegisters.Length; slot++)
                if (slots[slot].Emit)
                    operands.Add(call.Operands[argBase + (slots[slot].IsFloat ? integerRegisters.Length + slot : slot)]);
        }
        else
        {
            // independent integer/float counters
            var (integer, floating) = (0, 0);

            for (var slot = 0; slot < slots.Count; slot++)
            {
                var (isFloat, emit) = slots[slot];
                if (isFloat ? floating >= floatRegisters.Length : integer >= integerRegisters.Length)
                {
                    // Only the final hidden MethodInfo may be omitted. A missing real argument or aggregate
                    // lane means stack evidence is required; leave the entire original call untouched.
                    if (slot == slots.Count - 1) break;
                    return null;
                }

                var operand = call.Operands[argBase + (isFloat ? integerRegisters.Length + floating++ : integer++)];
                if (emit)
                    operands.Add(operand);
            }
        }

        return operands;
    }

    protected static int ArgBase(Instruction call) => call.OpCode is OpCode.CallVoid ? 1 : 2;

    private static string? RegisterName(IOperand operand) => operand switch
    {
        Register register => register.Name,
        LocalVariable { Register.Name: var name } => name,
        _ => null
    };
}
