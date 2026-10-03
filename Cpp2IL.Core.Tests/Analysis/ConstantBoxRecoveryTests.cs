using System;
using System.IO;
using System.Linq;
using System.Reflection;
using System.Runtime.CompilerServices;
using AsmResolver.DotNet;
using AsmResolver.DotNet.Code.Cil;
using AsmResolver.DotNet.Signatures;
using AsmResolver.PE.DotNet.Cil;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Utils;
using MethodFlags = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using TypeFlags = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;
using FieldFlags = AsmResolver.PE.DotNet.Metadata.Tables.FieldAttributes;
using OpCode = Cpp2IL.Core.ISIL.OpCode;

namespace Cpp2IL.Core.Tests.Analysis;

public class ConstantBoxRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private sealed record Graph(InjectedMethodAnalysisContext Method, LocalVariable Slot, Instruction Store, Instruction Box);
    private static LocalVariable L(string name, string register, TypeAnalysisContext? type = null) => new(name, new Register(null, register), type);
    private Graph Build(TypeAnalysisContext type, long bits)
    {
        var owner = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "BoxHost", _app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Read", _app.SystemTypes.SystemObjectType, MethodAttributes.Static);
        var slot = L("slot", "stack_-28", _app.SystemTypes.SystemBooleanType);
        var result = L("result", "X0", _app.SystemTypes.SystemObjectType);
        var size = (int)(TypeSizes.SizeAndAlignment(type, 8)?.Size ?? 0);
        var store = new Instruction(0, OpCode.Move, slot, new Immediate(bits)) { MemoryAccessSize = size, NativeMemoryAccess = new(size, 64, false, false, false) };
        var box = new Instruction(1, OpCode.Box, result, type, new AddressOf(slot));
        method.ControlFlowGraph = new ISILControlFlowGraph([store, box, new(2, OpCode.Return, result)]);
        method.Locals = [slot, result]; method.ParameterLocals = []; method.AnalysisWarnings = [];
        return new(method, slot, store, box);
    }

    [TestCase("unknown_width")] [TestCase("partial_write")] [TestCase("conflicting_width")]
    [TestCase("multiple_definitions")] [TestCase("escape")] [TestCase("other_frame_escape")]
    [TestCase("unknown_memory_write")] [TestCase("overlapping_store")] [TestCase("wide_overlap")]
    [TestCase("unknown_frame_width")] [TestCase("store_after_box")] [TestCase("copy_source_modified")]
    [TestCase("wrong_type")] [TestCase("non_frame_constant")]
    [TestCase("earlier_narrow_store")] [TestCase("typed_partial_write")] [TestCase("late_typed_source")]
    public void UnprovedOrMutableStorageIsNotReplaced(string shape)
    {
        var graph = Build(_app.SystemTypes.SystemUInt16Type, -1);
        var block = graph.Method.ControlFlowGraph!.Blocks.Single(b => b.Instructions.Contains(graph.Box));
        if (shape == "unknown_width") graph.Store.MemoryAccessSize = 0;
        if (shape == "partial_write") graph.Store.MemoryAccessSize = 1;
        if (shape == "conflicting_width") graph.Store.NativeMemoryAccess = new(4, 32, false, false, false);
        if (shape == "multiple_definitions") block.Instructions.Insert(1, new(3, OpCode.Move, graph.Slot, new Immediate(7)));
        if (shape is "escape" or "other_frame_escape") block.Instructions.Insert(1, new(3, OpCode.CallVoid,
            new Immediate(0x12345), new AddressOf(shape == "escape" ? graph.Slot : L("other", "stack_-30"))));
        if (shape == "unknown_memory_write") block.Instructions.Insert(1, new(3, OpCode.Move,
            new MemoryOperand(L("pointer", "X5")), new Immediate(0)));
        if (shape is "overlapping_store" or "wide_overlap" or "unknown_frame_width") block.Instructions.Insert(1,
            new(3, OpCode.Move, L("overlap", shape == "wide_overlap" ? "stack_-2C" : "stack_-27"), new Immediate(0))
                { MemoryAccessSize = shape == "unknown_frame_width" ? 0 : shape == "wide_overlap" ? 8 : 1 });
        if (shape == "store_after_box") { block.Instructions.Remove(graph.Store); block.Instructions.Add(graph.Store); }
        if (shape == "copy_source_modified")
        {
            var source = L("source", "X4", _app.SystemTypes.SystemUInt16Type);
            graph.Store.SetOperand(1, source);
            block.Instructions.Insert(0, new(4, OpCode.Move, source, new Immediate(1)));
            block.Instructions.Insert(2, new(5, OpCode.Move, source, new Immediate(2)));
        }
        if (shape is "earlier_narrow_store" or "typed_partial_write" or "late_typed_source")
        {
            var source = L("source", shape == "earlier_narrow_store" ? "stack_-40" : "X4",
                shape == "earlier_narrow_store" ? null : _app.SystemTypes.SystemUInt16Type);
            graph.Store.SetOperand(1, source);
            if (shape == "typed_partial_write") graph.Store.MemoryAccessSize = 1;
            else
            {
                var definition = new Instruction(4, OpCode.Move, source, new Immediate(0x12345))
                    { MemoryAccessSize = shape == "earlier_narrow_store" ? 1 : 0 };
                if (shape == "late_typed_source") block.Instructions.Add(definition);
                else block.Instructions.Insert(0, definition);
            }
        }
        if (shape == "wrong_type") graph.Box.SetOperand(1, _app.SystemTypes.SystemObjectType);
        if (shape == "non_frame_constant")
        {
            var local = L("notFrame", "X4"); graph.Store.SetOperand(0, local); graph.Box.SetOperand(2, new AddressOf(local));
        }
        var before = string.Join("\n", graph.Method.ControlFlowGraph.Instructions);
        Assert.That(BoxValueRecovery.Run(graph.Method), Is.False);
        Assert.That(string.Join("\n", graph.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }

    [TestCase(false, false, true)] [TestCase(true, false, false)] [TestCase(false, true, false)]
    public void EveryIncomingPathMustPreserveTheCapturedStore(bool bypass, bool overlap, bool expected)
    {
        var graph = Build(_app.SystemTypes.SystemUInt16Type, 42);
        var cfg = new ISILControlFlowGraph([]);
        var left = new Block { ID = 2 }; var right = new Block { ID = 3 }; var merge = new Block { ID = 4 };
        static void Edge(Block from, Block to) { from.Successors.Add(to); to.Predecessors.Add(from); }
        (bypass ? left : cfg.EntryBlock).Instructions.Add(graph.Store);
        if (overlap) left.Instructions.Add(new(4, OpCode.Move, L("overlap", "stack_-27"), new Immediate(0)) { MemoryAccessSize = 1 });
        merge.Instructions.Add(graph.Box);
        merge.Instructions.Add(new(2, OpCode.Return, graph.Box.Operands[0]));
        Edge(cfg.EntryBlock, left); Edge(cfg.EntryBlock, right); Edge(left, merge); Edge(right, merge); Edge(merge, cfg.ExitBlock);
        cfg.Blocks.AddRange([left, right, merge]); graph.Method.ControlFlowGraph = cfg;
        Assert.That(BoxValueRecovery.Run(graph.Method), Is.EqualTo(expected));
    }

    [TestCase("Byte")] [TestCase("SByte")] [TestCase("UInt16")] [TestCase("Int16")] [TestCase("Char")]
    [TestCase("UInt32")] [TestCase("Int32")] [TestCase("UInt64")] [TestCase("Int64")]
    [TestCase("Boolean")] [TestCase("Single")] [TestCase("Double")]
    [TestCase("IntPtr")] [TestCase("UIntPtr")] [TestCase("Enum64")]
    public void ActualGeneratedBoxKeepsRuntimeTypeAndEveryStoredBit(string kind)
    {
        var assembly = new AssemblyDefinition("NativeBox" + Guid.NewGuid().ToString("N"), new Version(1, 0));
        var module = new ModuleDefinition("box.dll", new AssemblyReference("mscorlib", new Version(4, 0, 0, 0)));
        assembly.Modules.Add(module); var factory = module.CorLibTypeFactory;
        var core = ModuleDefinition.FromFile(typeof(object).Assembly.Location);
        var owner = new TypeDefinition("Independent", "BoxHost", TypeFlags.Public | TypeFlags.Class) { BaseType = factory.Object.Type };
        module.TopLevelTypes.Add(owner);
        InjectedTypeAnalysisContext Map(string name) {
            var type = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "System", name,
                name == "Object" ? null : _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public);
            type.PutExtraData("AsmResolverType", core.TopLevelTypes.Single(t => t.FullName == "System." + name)); return type;
        }
        var objectType = Map("Object");
        TypeAnalysisContext target = kind == "Enum64" ? Map("UInt64") : Map(kind);
        if (kind == "Enum64")
        {
            var enumBase = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "System", "Enum", _app.SystemTypes.SystemValueTypeType, TypeAttributes.Public);
            var enumContext = new InjectedTypeAnalysisContext(_app.Assemblies.First(), "Independent", "Numbers", enumBase, TypeAttributes.Public);
            enumContext.InjectFieldContext("value__", target, FieldAttributes.Public);
            var definition = new TypeDefinition("Independent", "Numbers", TypeFlags.Public | TypeFlags.Sealed) { BaseType = module.DefaultImporter.ImportType(typeof(Enum)) };
            definition.Fields.Add(new FieldDefinition("value__", FieldFlags.Public | FieldFlags.SpecialName | FieldFlags.RuntimeSpecialName, new FieldSignature(factory.UInt64)));
            module.TopLevelTypes.Add(definition); enumContext.PutExtraData("AsmResolverType", definition); target = enumContext;
        }
        var size = (int)TypeSizes.SizeAndAlignment(target, 8)!.Value.Size;
        var random = new Random(23351);
        long[] edges = [0, 1, 2, -1, 0x80, 0x8000, 0xFFFF, 0x80000000, 0x100000001,
            long.MinValue, long.MaxValue, 0x7FC12345, unchecked((long)0x8000000000000000UL), 0x7FF8123456789ABC];
        var values = Enumerable.Range(0, 128).Select(i => i < edges.Length ? edges[i] : random.NextInt64() ^ (i % 2 == 0 ? long.MinValue : 0)).ToArray();
        for (int n = 0; n < values.Length; n++)
        {
            var graph = Build(target, values[n]);
            Assert.That(BoxValueRecovery.Run(graph.Method), Is.True, kind);
            Assert.That(graph.Slot.Type, Is.SameAs(_app.SystemTypes.SystemBooleanType), "do not retype previous storage uses");
            Assert.That(BoxValueRecovery.Run(graph.Method), Is.False);
            DeadCodeEliminator.Run(graph.Method); LocalVariables.RemoveUnused(graph.Method);
            foreach (var local in graph.Method.Locals) local.Type = objectType;
            var method = new MethodDefinition("Read" + n, MethodFlags.Public | MethodFlags.Static, MethodSignature.CreateStatic(factory.Object));
            owner.Methods.Add(method); IlGenerator.GenerateIl(graph.Method, method);
            method.CilMethodBody!.ComputeMaxStackOnBuild = true;
            foreach (var local in method.CilMethodBody.LocalVariables) local.VariableType = module.DefaultImporter.ImportTypeSignature(local.VariableType);
            foreach (var instruction in method.CilMethodBody.Instructions)
                if (instruction.Operand is ITypeDefOrRef type) instruction.Operand = module.DefaultImporter.ImportType(type);
            Assert.That(method.CilMethodBody.Instructions.Count(i => i.OpCode == CilOpCodes.Box), Is.EqualTo(1));
        }
        using var stream = new MemoryStream(); module.Write(stream);
        var runtime = Assembly.Load(stream.ToArray()).GetType("Independent.BoxHost")!;
        for (int n = 0; n < values.Length; n++)
        {
            var actual = runtime.GetMethod("Read" + n)!.Invoke(null, null)!;
            Assert.That(actual.GetType().FullName, Is.EqualTo(target.FullName));
            var bits = actual switch {
                byte v => (ulong)v, sbyte v => unchecked((ulong)(byte)v), ushort v => v, short v => unchecked((ulong)(ushort)v), char v => v,
                uint v => v, int v => unchecked((ulong)(uint)v), ulong v => v, long v => unchecked((ulong)v),
                float v => unchecked((ulong)(uint)BitConverter.SingleToInt32Bits(v)), double v => unchecked((ulong)BitConverter.DoubleToInt64Bits(v)),
                bool => Unsafe.As<bool, byte>(ref Unsafe.Unbox<bool>(actual)), IntPtr v => unchecked((ulong)v.ToInt64()), UIntPtr v => v.ToUInt64(),
                _ when actual.GetType().IsEnum => Convert.ToUInt64(actual), _ => throw new Exception("unexpected type") };
            var mask = size == 8 ? ulong.MaxValue : (1UL << (size * 8)) - 1;
            Assert.That(bits, Is.EqualTo(unchecked((ulong)values[n]) & mask), $"{kind}: pattern 0x{values[n]:X}");
        }
    }
}
