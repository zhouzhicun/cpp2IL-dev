using Cpp2IL.Core.Analysis;
using System.Linq;
using System.Collections.Generic;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;

namespace Cpp2IL.Core.Utils;

// integer args in X0-X7, fp args in V0-V7 (independent counters), rest on the stack.
// Oversized struct returns go via a pointer in X8, which is not an argument register.
public class Arm64CallingConventionResolver : BaseCallingConventionResolver
{
    // AAPCS64 6.4.5.2: SP mod 16 = 0 at a public interface. Frame offsets are
    // relative to that entry SP, including after constant stack adjustments.
    public override int EntryStackPointerAlignment => 16;

    private const int PtrSize = 8;

    private static readonly string[] IntegerRegisters = ["X0", "X1", "X2", "X3", "X4", "X5", "X6", "X7"];
    private static readonly string[] FloatRegisters = ["V0", "V1", "V2", "V3", "V4", "V5", "V6", "V7"];

    public override Register ReturnRegister(MethodAnalysisContext ctx)
        => new(null, IsFloatingPoint(ctx.ReturnType) || Arm64HfaLayout.Get(ctx.ReturnType) != null ? "V0" : "X0");

    public override Register? HiddenReturnBufferRegister(MethodAnalysisContext ctx)
        => ReturnsViaHiddenBuffer(ctx) ? new Register(null, "X8") : null;

    public override bool ReturnsViaHiddenBuffer(MethodAnalysisContext ctx)
    {
        if (ctx.IsVoid)
            return false;

        var returnType = ctx.ReturnType;
        if (!returnType.IsValueType || IsFloatingPoint(returnType) || Arm64HfaLayout.Get(returnType) != null)
            return false;

        var size = TypeSizes.UnboxedSize(returnType, PtrSize);
        if (size == 0)
            return false; // unknown size (e.g. generic), assume a register return

        return size > 16;
    }

    /// <summary>A shared generic body's T, or a struct of unknown size: the instantiation may return in x0:x1.</summary>
    public bool MayReturnInRegisterPair(MethodAnalysisContext ctx) =>
        !ctx.IsVoid && (ctx.ReturnType is GenericParameterTypeAnalysisContext
            || ctx.ReturnType.IsValueType && !ctx.ReturnType.IsEnumType && !IsFloatingPoint(ctx.ReturnType) && TypeSizes.UnboxedSize(ctx.ReturnType, PtrSize) == 0);

    // AAPCS64: a composite of up to 16 bytes that is not a homogeneous floating-point aggregate returns in x0:x1
    public override bool ReturnsInRegisterPair(MethodAnalysisContext ctx)
    {
        if (ctx.IsVoid)
            return false;

        var returnType = ctx.ReturnType;


        if (!returnType.IsValueType || returnType.IsEnumType || IsFloatingPoint(returnType))
            return false;

        var size = TypeSizes.UnboxedSize(returnType, PtrSize);
        if (size is <= 8 or > 16)
            return false;

        // all-float fields (Vector2/3/4, Rect...) are an HFA returned in the vector registers instead
        return Arm64HfaLayout.Get(returnType) == null;
    }

    protected override (string[] Integer, string[] Float) RawRegisters(ApplicationAnalysisContext app)
        => (IntegerRegisters, FloatRegisters);

    protected override bool HiddenBufferConsumesArgumentSlot => false;

    // AAPCS64 composites: up to 16 bytes in two integer registers, a homogeneous floating-point aggregate of up to
    // four members in that many float registers, anything larger by reference in one integer register
    protected override (bool IsFloat, int Count) ParameterRegisterSlots(ParameterAnalysisContext par)
    {
        var type = par.ParameterType;
        if (IsFloatingPoint(type))
            return (true, 1);
        if (Arm64HfaLayout.Get(type) is { } hfa)
            return (true, hfa.Count);
        if (!type.IsValueType || type.IsEnumType || type is GenericParameterTypeAnalysisContext)
            return (false, 1);

        var size = TypeSizes.UnboxedSize(type, PtrSize);
        return size is <= 8 or > 16 ? (false, 1) : (false, 2);
    }

    /// <summary>How many consecutive float registers a homogeneous float aggregate parameter (Vector2/3/4, Rect...) spans; 0 for anything else.</summary>
    public int HfaLanes(ParameterAnalysisContext par)
    {
        return Arm64HfaLayout.Get(par.ParameterType)?.Count ?? 0;
    }

    public int IntegerLanes(ParameterAnalysisContext par)
    {
        var (isFloat, count) = ParameterRegisterSlots(par);
        return isFloat ? 0 : count;
    }

    public override IOperand[] ResolveForManaged(MethodAnalysisContext ctx)
        => Resolve(ctx, null, out _);

    public override IOperand[] ResolveForNativeBody(MethodAnalysisContext ctx)
        => Resolve(ctx, Arm64FullySharedBody.Find(ctx), out _);

    public override IOperand? NativeBodyReturnBuffer(MethodAnalysisContext ctx)
    {
        var shared = Arm64FullySharedBody.Find(ctx);
        if (shared == null) return HiddenReturnBufferRegister(ctx);
        Resolve(ctx, shared, out var buffer);
        return buffer;
    }

    private IOperand[] Resolve(MethodAnalysisContext ctx, ConcreteGenericMethodAnalysisContext? shared, out IOperand? returnBuffer)
    {
        var args = new List<IOperand>();
        returnBuffer = null;

        var integer = 0;
        var floating = 0;
        var stack = 0;

        void AddParameter(ParameterAnalysisContext? par, bool indirect = false)
        {
            var (isFloat, count) = par == null || indirect ? (false, 1) : ParameterRegisterSlots(par);
            if (isFloat)
            {
                if (floating + count <= FloatRegisters.Length)
                {
                    args.Add(new Register(null, FloatRegisters[floating]));
                    floating += count;
                    return;
                }
                // AAPCS64 C.3: an HFA that does not fit goes wholly on the stack, and
                // subsequent FP parameters cannot reuse the remaining vector registers.
                floating = FloatRegisters.Length;
            }
            else if (integer + count <= IntegerRegisters.Length)
            {
                args.Add(new Register(null, IntegerRegisters[integer]));
                integer += count;
                return;
            }

            else
            {
                // AAPCS64 C.13: after a GP argument spills, later GP arguments cannot reuse a leftover register.
                // https://github.com/ARM-software/abi-aa/blob/main/aapcs64/aapcs64.rst
                integer = IntegerRegisters.Length;
            }

            args.Add(new StackOffset(stack));
            // A stacked HFA retains its memory layout, not one 8-byte slot per register lane.
            // E.g. Vector3 occupies 12 bytes rounded to 16, leaving the next argument at +0x10.
            stack += isFloat && par != null && Arm64HfaLayout.Get(par.ParameterType) is { } layout
                ? checked((int)((Arm64HfaLayout.Size(layout) + PtrSize - 1) / PtrSize * PtrSize))
                : PtrSize * count;
        }

        if (!ctx.IsStatic)
            AddParameter(null);

        for (var i = 0; i < ctx.Parameters.Count; i++)
            AddParameter(ctx.Parameters[i], shared != null && Arm64FullySharedBody.VariableSize(shared.Parameters[i].ParameterType));

        if (shared != null && !shared.IsVoid && Arm64FullySharedBody.VariableSize(shared.ReturnType))
        {
            // IL2CPP's explicit void* result precedes MethodInfo and consumes a normal GP
            // slot (or stack slot). It is not an AAPCS64 aggregate result in X8 and is not
            // an extra C# parameter. Remove it from the logical argument list only.
            AddParameter(null);
            returnBuffer = args[^1];
            args.RemoveAt(args.Count - 1);
        }
        else if (ReturnsViaHiddenBuffer(ctx)) returnBuffer = HiddenReturnBufferRegister(ctx);

        AddParameter(null); // The MethodInfo argument

        return args.ToArray();
    }
}
