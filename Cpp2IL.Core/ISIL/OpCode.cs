using Cpp2IL.Core.Analysis;

namespace Cpp2IL.Core.ISIL;

/// <summary>
/// If changing this, also update <see cref="Instruction"/>
/// </summary>
public enum OpCode
{
    /// <summary>Invalid instruction, op 1 is the debug string</summary>
    Invalid,

    /// <summary>Not implemented instruction, op 1 is the debug string</summary>
    NotImplemented,

    /// <summary>
    /// Interrupt, kept for stack analysis
    /// </summary>
    Interrupt,
    /// <summary>An explicit non-fallthrough native trap boundary; operands retain the native instruction.</summary>
    NativeTrap,

    /// <summary>
    /// No operation
    /// </summary>
    Nop,

    /// <summary>Moves op 2 into op 1</summary>
    Move,

    /// <summary>Moves the result of phi function into op 1, other operands are inputs</summary>
    Phi,

    /// <summary>Calls a method @ op 1, moves the result into op 2, and the rest are params</summary>
    Call,

    /// <summary>Calls a method @ op 1, the rest are params</summary>
    CallVoid,

    /// <summary>Calls a method @ op 1, the rest are params</summary>
    IndirectCall,

    /// <summary>Returns from the method, op 1 is the value to return (optional)</summary>
    Return,

    /// <summary>Jumps to op 1</summary>
    Jump,

    /// <summary>Jumps to op 1</summary>
    IndirectJump,

    /// <summary><c>If op 2 is true, jumps to op 1</summary>
    ConditionalJump,

    /// <summary>Adds op 1 to stack pointer</summary>
    ShiftStack,

    /// <summary>Adds op 2 and op 3, and moves the result into op 1</summary>
    Add,

    /// <summary>Subtracts op 3 from op 2, and moves the result into op 1</summary>
    Subtract,

    /// <summary>Multiplies op 2 by op 3, and moves the result into op 1</summary>
    Multiply,

    /// <summary>Divides op 2 by op 3, and moves the result into op 1</summary>
    Divide,
    /// <summary>Unsigned native integer division; a zero divisor yields zero (ARM64 UDIV).</summary>
    DivideUnsigned,

    /// <summary>Divides op 2 by op 3, and moves the remainder into op 1</summary>
    Modulo,

    /// <summary>Shifts the bits of op 2 left by op 3, and moves the result into op 1</summary>
    ShiftLeft,

    /// <summary>Shifts the bits of op 2 right by op 3, and moves the result into op 1</summary>
    ShiftRight,
    ShiftRightUnsigned,

    /// <summary>Bitwise AND on op 2 and op 3, moves the result into op 1</summary>
    And,

    /// <summary>Bitwise OR on op 2 and op 3, moves the result into op 1</summary>
    Or,

    /// <summary>Bitwise XOR on op 2 and op 3, moves the result into op 1</summary>
    Xor,

    /// <summary>Logical not on op 2, moves the result into op 1</summary>
    Not,

    /// <summary>Negates op 2, moves the result into op 1</summary>
    Negate,

    /// <summary>Moves 1 into op 1, if op 2 and op 3 are equal</summary>
    CheckEqual,

    /// <summary>Moves 1 into op 1, if op 2 is greater than op 3</summary>
    CheckGreater,

    /// <summary>Moves 1 into op 1, if op 2 is less than op 3</summary>
    CheckLess,

    /// <summary>Moves 1 into op 1, if op 2 and op 3 are not equal</summary>
    CheckNotEqual,

    /// <summary>Moves 1 into op 1, if op 2 is greater than or equal to op 3</summary>
    CheckGreaterOrEqual,

    /// <summary>Moves 1 into op 1, if op 2 is less than or equal to op 3</summary>
    CheckGreaterUnsigned,
    CheckLessUnsigned,
    CheckGreaterOrEqualUnsigned,
    CheckLessOrEqualUnsigned,
    CheckLessOrEqual,

    /// <summary>
    /// Allocates a new, uninitialized instance of the type described by op 2 and moves it into op 1.
    /// </summary>
    Newobj,

    /// <summary>Construct op 1 with the proven constructor in op 2 and arguments op 3 onwards.</summary>
    ConstructObject,

    /// <summary>
    /// Allocates a new array of the type described by op 2, with the length in op 3, into op 1.
    /// </summary>
    NewArr,

    /// <summary>
    /// Boxes the value at op 3 as the type described by op 2, and moves the result into op 1.
    /// </summary>
    Box,

    /// <summary>
    /// Throws a new instance of the exception type described by op 1.
    /// </summary>
    Throw,

    /// <summary>
    /// Moves op 3 into op 1 if it is an instance of the type described by op 2, else moves null into op 1 (IL isinst).
    /// </summary>
    IsInst,
    /// <summary>Op1 receives op2 or null after testing against op3's actual runtime array element type.</summary>
    ArrayElementIsInst,

    /// <summary>
    /// Unboxes op 3 as the value type described by op 2 and moves the value into op 1 (IL unbox.any).
    /// </summary>
    Unbox,

    /// <summary>Get a managed reference to the boxed value in op 3 as type op 2 (IL unbox).</summary>
    UnboxAddress,

    /// <summary>
    /// Converts op 3 (of the numeric type described by op 4, when known) to the numeric type described by op 2 and
    /// moves the result into op 1: a C# numeric cast, (int)f or (float)i. Not a copy - the result's type is op 2.
    /// </summary>
    Convert,

    /// <summary>ARM FP-to-integer value conversion: destination, integer type, input, FP type, rounding (0=zero,1=minus,2=plus,3=even,4=away), binary scale.</summary>
    FloatToInteger,
    /// <summary>Scalar integer/fixed-point to FP under round-to-nearest-even: destination, target, input, source, fractional bits.</summary>
    IntegerToFloat,
    /// <summary>Round FP to integral FP: destination, target, input, source, explicit rounding mode (0=zero,1=minus,2=plus,3=even,4=away).</summary>
    RoundFloat,
    /// <summary>Scalar ARM min/max under default FPCR: destination, FP type, left, right, mode (min,max,minNum,maxNum).</summary>
    FloatMinMax,

    /// <summary>Reinterpret op 3's bits from the scalar type in op 4 as the equal-width scalar type in op 2.</summary>
    BitCast,

    /// <summary>Build op 1 as the value type in op 2 from little-endian 64-bit integer lanes op 3 and op 4.</summary>
    PackIntegerPair,
    // Explicit ABI lanes of one homogeneous floating aggregate, and one member of a returned aggregate.
    PackFloatAggregate,
    ExtractFloatAggregate,
    /// <summary>Extract a 32-bit word at byte offset op 4 from the low 64 bits of op 3, as Int32/UInt32 in op 2.</summary>
    ExtractIntegerWord,
    /// <summary>Capture FP return lane op 3 of call instruction op 2 into op 1; resolved once its signature is known.</summary>
    ReadCallResult,

    /// <summary>Read the native scalar at address op 3 into op 1, with managed result type op 2.</summary>
    ReadMemory,

    /// <summary>Write op 3 to address op 2 using the native transfer width, with storage view type op 1.</summary>
    WriteMemory,

    /// <summary>Capture the current complete value of local storage op 2 in SSA value op 1.</summary>
    ReadLocal,

    /// <summary>Write op 2 into local storage op 1. This is a memory effect, not an SSA definition.</summary>
    WriteLocal,
    /// <summary>Read one of the exhaustive static metadata fields in op 3, selected by native offset op 2.</summary>
    ReadSelectedStaticField,
    AddressSelectedStaticField
}
