using System;
using System.Collections.Generic;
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
using Cpp2IL.Core.Utils.AsmResolver;
using AMethod = AsmResolver.PE.DotNet.Metadata.Tables.MethodAttributes;
using AType = AsmResolver.PE.DotNet.Metadata.Tables.TypeAttributes;
using OpCode = Cpp2IL.Core.ISIL.OpCode;

namespace Cpp2IL.Core.Tests.Analysis;

public class FrameScalarBoxRecoveryTests
{
    private ApplicationAnalysisContext _app = null!;
    [OneTimeSetUp] public void Load() => _app = TestGameLoader.LoadSimple2019Game();
    private static LocalVariable L(string name, TypeAnalysisContext? type = null, string? register = null) => new(name, new Register(null, register ?? name), type);
    private sealed record Flow(MethodAnalysisContext Method, Block Left, Block Right, Block Merge,
        Instruction LeftAddress, Instruction LeftStore, Instruction RightStore, Instruction PointerPhi, Instruction ClassPhi, Instruction Box);

    private Flow Build(TypeAnalysisContext type, bool call = true, bool sameSlot = false)
    {
        var size=(int)TypeSizes.SizeAndAlignment(type,8)!.Value.Size;
        var inputType=type.FullName=="System.Single"?_app.SystemTypes.SystemInt32Type:_app.SystemTypes.SystemInt64Type;
        var owner=new InjectedTypeAnalysisContext(_app.Assemblies.First(),"Independent","SelectedFrame",_app.SystemTypes.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Choose",_app.SystemTypes.SystemObjectType,MethodAttributes.Public|MethodAttributes.Static,
            _app.SystemTypes.SystemInt32Type,inputType,inputType);
        var condition=L(method.Parameters[0].ParameterName,_app.SystemTypes.SystemInt32Type);
        var a=L(method.Parameters[1].ParameterName,inputType);var b=L(method.Parameters[2].ParameterName,inputType);
        var old=L("old",null,"stack_-28");var leftSlot=L("writtenLeft",null,"stack_-28");
        var rightSlot=L("writtenRight",null,sameSlot?"stack_-28":"stack_-40");
        var leftPointer=L("leftPointer");var rightPointer=L("rightPointer");var pointer=L("pointer");var klass=L("klass");var result=L("result",_app.SystemTypes.SystemObjectType);
        var leftAddress=new Instruction(1,OpCode.Move,leftPointer,new AddressOf(old));
        var leftStore=new Instruction(2,OpCode.Move,leftSlot,a){MemoryAccessSize=size,NativeMemoryAccess=new(size,64,false,false,false)};
        var rightStore=new Instruction(4,OpCode.Move,rightSlot,b){MemoryAccessSize=size,NativeMemoryAccess=new(size,64,false,false,false)};
        var left=new Block{Instructions=[leftAddress,leftStore]};
        var right=new Block{Instructions=[rightStore,new(5,OpCode.Move,rightPointer,new AddressOf(rightSlot))]};
        var pointerPhi=new Instruction(7,OpCode.Phi,pointer,leftPointer,rightPointer);
        var classPhi=new Instruction(8,OpCode.Phi,klass,type,type);
        var box=call?new Instruction(9,OpCode.Call,new StringLiteral("il2cpp_vm_object_box"),result,klass,pointer)
            :new Instruction(9,OpCode.Box,result,type,new MemoryOperand(pointer));
        var merge=new Block{Instructions=[pointerPhi,classPhi,box,new(10,OpCode.Return,result)]};
        var entry=new Block{Instructions=[new(0,OpCode.ConditionalJump,left,condition)]};
        left.Instructions.Add(new(3,OpCode.Jump,merge));right.Instructions.Add(new(6,OpCode.Jump,merge));
        var cfg=new ISILControlFlowGraph([]);cfg.EntryBlock.Successors.Clear();cfg.ExitBlock.Predecessors.Clear();
        cfg.Blocks=[cfg.EntryBlock,entry,left,right,merge,cfg.ExitBlock];
        static void Link(Block from,Block to){from.Successors.Add(to);to.Predecessors.Add(from);}
        Link(cfg.EntryBlock,entry);Link(entry,left);Link(entry,right);Link(left,merge);Link(right,merge);Link(merge,cfg.ExitBlock);
        for(var i=0;i<cfg.Blocks.Count;i++){cfg.Blocks[i].ID=i;cfg.Blocks[i].CalculateBlockType();}
        method.ControlFlowGraph=cfg;method.ParameterLocals=[condition,a,b];method.Locals=[condition,a,b,old,leftSlot,rightSlot,leftPointer,rightPointer,pointer,klass,result];method.AnalysisWarnings=[];
        return new(method,left,right,merge,leftAddress,leftStore,rightStore,pointerPhi,classPhi,box);
    }

    private TypeAnalysisContext Type(string name) => _app.AllTypes.First(t=>t.FullName=="System."+name);

    private Flow DifferentFrameClasses()
    {
        var flow = Build(Type("Double"));
        flow.ClassPhi.SetOperand(1, Type("Boolean"));
        flow.LeftStore.MemoryAccessSize = 1;
        flow.LeftStore.NativeMemoryAccess = new(1, 32, false, false, false);
        return flow;
    }

    [TestCase(false)] [TestCase(true)]
    public void SelectedBoxPairsItsRuntimeClassWithTheLatestBytesOfThatFramePath(bool oldAddressAlreadyTyped)
    {
        var flow = DifferentFrameClasses();
        if (oldAddressAlreadyTyped) ((LocalVariable)((AddressOf)flow.LeftAddress.Operands[1]).Target).Type = Type("Boolean");
        Assert.That(SsaPathDependentBoxRecovery.Run(flow.Method), Is.True);
        Assert.That(flow.Method.ControlFlowGraph!.Instructions.Count(i => i.OpCode == OpCode.Box), Is.EqualTo(2));
        Assert.That(SsaPathDependentBoxRecovery.Run(flow.Method), Is.False);
        var run = Emit(flow.Method); var random = new Random(306);
        long[] edges = [0, 1, -1, long.MinValue, long.MaxValue, 0x7FF8123456789ABC, 0x7FF0000000000000];
        for (var trial = 0; trial < 6000; trial++)
        {
            var bits = trial < edges.Length ? edges[trial] : random.NextInt64(long.MinValue, long.MaxValue);
            var condition = trial % 2; var actual = run.Invoke(null, [condition, bits, bits])!;
            Assert.That(actual.GetType(), Is.EqualTo(condition == 0 ? typeof(double) : typeof(bool)));
            Assert.That(Bits(actual), Is.EqualTo(condition == 0 ? unchecked((ulong)bits) : (byte)bits));
        }
    }

    [TestCase("partial")] [TestCase("ordered")] [TestCase("unknown_width")] [TestCase("escape")]
    [TestCase("call_after_store")] [TestCase("call_at_merge")] [TestCase("unknown_pointer")]
    [TestCase("overlap")] [TestCase("missing_store")] [TestCase("late_pointer")]
    public void SelectedBoxDoesNotCommitAnyCaptureUntilBothPathsAreProven(string kind)
    {
        var flow = DifferentFrameClasses(); var body = flow.Left.Instructions;
        switch (kind)
        {
            case "partial": flow.RightStore.MemoryAccessSize = 4; break;
            case "ordered": flow.RightStore.NativeMemoryAccess = new(8, 64, false, false, true); break;
            case "unknown_width": flow.RightStore.MemoryAccessSize = 0; break;
            case "escape": body.Insert(0, new(22, OpCode.CallVoid, new Immediate(0x100), flow.LeftAddress.Operands[1])); break;
            case "call_after_store": body.Insert(body.Count - 1, new(22, OpCode.CallVoid, new Immediate(0x100))); break;
            case "call_at_merge": flow.Merge.Instructions.Insert(2, new(22, OpCode.CallVoid, new Immediate(0x100))); break;
            case "unknown_pointer": flow.PointerPhi.SetOperand(2, L("foreign")); break;
            case "overlap": body.Insert(body.Count - 1, new(22, OpCode.Move, L("overlap", null, "stack_-2A"), new Immediate(0)) { MemoryAccessSize = 8 }); break;
            case "missing_store": flow.Right.Instructions.Remove(flow.RightStore); break;
            case "late_pointer": body.Remove(flow.LeftAddress); flow.Merge.Instructions.Add(flow.LeftAddress); break;
        }
        var before = string.Join("\n", flow.Method.ControlFlowGraph!.Instructions);
        Assert.That(SsaPathDependentBoxRecovery.Run(flow.Method), Is.False);
        Assert.That(string.Join("\n", flow.Method.ControlFlowGraph.Instructions), Is.EqualTo(before));
    }

    [TestCase("Boolean",false)] [TestCase("Boolean",true)]
    [TestCase("Byte",false)] [TestCase("SByte",true)] [TestCase("UInt16",false)] [TestCase("Int16",true)]
    [TestCase("Char",false)] [TestCase("UInt32",true)] [TestCase("Int32",false)]
    [TestCase("UInt64",true)] [TestCase("Int64",false)] [TestCase("IntPtr",true)] [TestCase("UIntPtr",false)]
    [TestCase("Single",true)] [TestCase("Double",false)]
    public void ActualBoxKeepsTypeAndBitsWhenOneBranchTakesTheAddressBeforeWriting(string kind,bool call)
    {
        var flow=Build(Type(kind),call);
        Assert.That(FrameScalarBoxRecovery.Run(flow.Method),Is.True);
        Assert.That(flow.Merge.Instructions.Contains(flow.Box),Is.True,"allocation remains at the original use point");
        Assert.That(flow.Method.ControlFlowGraph!.Instructions.Count(i=>i.OpCode==OpCode.Box),Is.EqualTo(1));
        Assert.That(FrameScalarBoxRecovery.Run(flow.Method),Is.False);
        var run=Emit(flow.Method);var random=new Random(272);
        var size=(int)TypeSizes.SizeAndAlignment(Type(kind),8)!.Value.Size;
        long[] edges=[0,1,2,-1,0x80,0x8000,0xFFFF,0x80000000,0x100000001,long.MinValue,long.MaxValue,0x7FC12345,0x7FF8123456789ABC];
        for(var trial=0;trial<3000;trial++)
        {
            var a=trial<edges.Length?edges[trial]:random.NextInt64(long.MinValue,long.MaxValue);
            var b=trial<edges.Length?edges[edges.Length-trial-1]:random.NextInt64(long.MinValue,long.MaxValue);
            var condition=trial%2;object argument(long bits)=>kind=="Single"?(object)unchecked((int)bits):bits;
            var actual=run.Invoke(null,[condition,argument(a),argument(b)])!;
            Assert.That(actual.GetType().FullName,Is.EqualTo("System."+kind));
            var mask=size==8?ulong.MaxValue:(1UL<<(size*8))-1;
            Assert.That(Bits(actual)&mask,Is.EqualTo(unchecked((ulong)(condition!=0?a:b))&mask),$"{kind} {trial}");
        }
    }

    [TestCase(false)] [TestCase(true)]
    public void SamePhysicalFrameSlotAndABoxSeparatedFromItsPointerPhiAreSupported(bool separateUse)
    {
        var flow=Build(Type("Int32"),sameSlot:true);
        if(separateUse)
        {
            var cfg=flow.Method.ControlFlowGraph!;var later=new Block{ID=99,Instructions=[flow.Box,new(20,OpCode.Return,flow.Box.Operands[1])]};
            flow.Merge.Instructions.Remove(flow.Box);flow.Merge.Instructions.RemoveAt(flow.Merge.Instructions.Count-1);
            flow.Merge.Instructions.Add(new(21,OpCode.Jump,later));flow.Merge.Successors.Clear();flow.Merge.Successors.Add(later);
            cfg.ExitBlock.Predecessors.Remove(flow.Merge);cfg.ExitBlock.Predecessors.Add(later);later.Predecessors.Add(flow.Merge);later.Successors.Add(cfg.ExitBlock);cfg.Blocks.Insert(cfg.Blocks.Count-1,later);
        }
        Assert.That(FrameScalarBoxRecovery.Run(flow.Method),Is.True);
        var run=Emit(flow.Method);
        for(int i=0;i<3000;i++)Assert.That(run.Invoke(null,[i%2,(long)i,-(long)i]),Is.EqualTo(i%2!=0?i:-i));
    }

    [TestCase("missing_write")] [TestCase("partial")] [TestCase("wide")] [TestCase("unknown_width")]
    [TestCase("conflicting_width")] [TestCase("ordered")] [TestCase("overlap")] [TestCase("unknown_frame_write")]
    [TestCase("call_after_write")] [TestCase("call_at_merge")] [TestCase("unknown_store")] [TestCase("escape")]
    [TestCase("other_frame_escape")] [TestCase("unknown_pointer")] [TestCase("different_class")]
    [TestCase("late_pointer")] [TestCase("late_value")] [TestCase("unknown_value")] [TestCase("multiple_value_definitions")]
    [TestCase("wrong_phi_arity")] [TestCase("pointer_cycle")] [TestCase("partial_after_write")]
    [TestCase("call_writing_other_frame")] [TestCase("ordered_other_frame")]
    [TestCase("late_class")] [TestCase("unavailable_class_input")] [TestCase("other_frame_field_escape")]
    [TestCase("pointer_field_read")] [TestCase("pointer_array_read")]
    public void UnprovedAddressSelectionOrReachingBytesDoNotChangeTheGraph(string kind)
    {
        var flow=Build(Type("Int32"));var body=flow.Left.Instructions;var at=body.IndexOf(flow.LeftStore)+1;
        switch(kind)
        {
            case "missing_write":body.Remove(flow.LeftStore);break;
            case "partial":flow.LeftStore.MemoryAccessSize=2;break;
            case "wide":flow.LeftStore.MemoryAccessSize=8;break;
            case "unknown_width":flow.LeftStore.MemoryAccessSize=0;break;
            case "conflicting_width":flow.LeftStore.NativeMemoryAccess=new(8,64,false,false,false);break;
            case "ordered":flow.LeftStore.NativeMemoryAccess=new(4,32,false,false,true);break;
            case "overlap":body.Insert(at,new(22,OpCode.Move,L("overlap",null,"stack_-2A"),new Immediate(0)){MemoryAccessSize=8});break;
            case "unknown_frame_write":body.Insert(at,new(22,OpCode.Move,L("other",null,"stack_-50"),new Immediate(0)));break;
            case "partial_after_write":body.Insert(at,new(22,OpCode.Move,L("part",null,"stack_-27"),new Immediate(0)){MemoryAccessSize=1});break;
            case "call_after_write":body.Insert(at,new(22,OpCode.CallVoid,new Immediate(0x100)));break;
            case "call_at_merge":flow.Merge.Instructions.Insert(2,new(22,OpCode.CallVoid,new Immediate(0x100)));break;
            case "call_writing_other_frame":body.Insert(at,new(22,OpCode.Call,new Immediate(0x100),L("other",Type("Int64"),"stack_-50")){MemoryAccessSize=8});break;
            case "ordered_other_frame":body.Insert(at,new(22,OpCode.Move,L("other",Type("Int64"),"stack_-50"),new Immediate(0)){MemoryAccessSize=8,NativeMemoryAccess=new(8,64,false,false,true)});break;
            case "unknown_store":body.Insert(at,new(22,OpCode.Move,new MemoryOperand(L("foreign")),new Immediate(0)));break;
            case "escape":body.Insert(0,new(22,OpCode.CallVoid,new Immediate(0x100),flow.LeftAddress.Operands[1]));break;
            case "other_frame_escape":body.Insert(0,new(22,OpCode.CallVoid,new Immediate(0x100),new AddressOf(L("other",null,"stack_-50"))));break;
            case "unknown_pointer":flow.PointerPhi.SetOperand(1,L("foreign"));break;
            case "different_class":flow.ClassPhi.SetOperand(1,Type("Int64"));break;
            case "late_pointer":body.Remove(flow.LeftAddress);flow.Merge.Instructions.Add(flow.LeftAddress);break;
            case "late_value":
                var value=L("value",Type("Int64"));flow.LeftStore.SetOperand(1,value);body.Add(new(22,OpCode.Move,value,new Immediate(7)));break;
            case "unknown_value":flow.LeftStore.SetOperand(1,L("uninitialized",Type("Int64")));break;
            case "multiple_value_definitions":
                var modified=flow.Method.ParameterLocals[1];body.Insert(0,new(22,OpCode.Move,modified,new Immediate(3)));body.Insert(at,new(23,OpCode.Move,modified,new Immediate(4)));break;
            case "wrong_phi_arity":flow.PointerPhi.SetOperands(flow.PointerPhi.Operands[0],flow.PointerPhi.Operands[1]);break;
            case "pointer_cycle":flow.PointerPhi.SetOperand(1,flow.PointerPhi.Operands[0]);break;
            case "late_class":flow.Merge.Instructions.Remove(flow.ClassPhi);flow.Merge.Instructions.Add(flow.ClassPhi);break;
            case "unavailable_class_input":
                var klass=L("branchClass");flow.Right.Instructions.Insert(0,new(22,OpCode.Move,klass,Type("Int32")));flow.ClassPhi.SetOperand(1,klass);break;
            case "other_frame_field_escape":
                var field=Type("Int32").Fields.First(f=>!f.IsStatic);
                body.Insert(0,new(22,OpCode.CallVoid,new Immediate(0x100),new AddressOf(new FieldReference(field,L("other",Type("Int32"),"stack_-50"),0))));break;
            case "pointer_field_read":
                body.Insert(at,new(22,OpCode.Move,L("fieldValue",Type("Int32")),new FieldReference(Type("Int32").Fields.First(f=>!f.IsStatic),(LocalVariable)flow.LeftAddress.Operands[0],0)));break;
            case "pointer_array_read":
                body.Insert(at,new(22,OpCode.Move,L("element",Type("Int32")),new ArrayAccess((LocalVariable)flow.LeftAddress.Operands[0],new Immediate(0))));break;
        }
        var before=string.Join("\n",flow.Method.ControlFlowGraph!.Instructions);
        Assert.That(FrameScalarBoxRecovery.Run(flow.Method),Is.False);
        Assert.That(string.Join("\n",flow.Method.ControlFlowGraph.Instructions),Is.EqualTo(before));
    }

    private MethodInfo Emit(MethodAnalysisContext method)
    {
        // Eliminate address-only webs before mapping the remaining scalar model to independent CLR metadata.
        for(var i=0;i<3;i++){SsaSimplifier.Run(method);DeadCodeEliminator.Run(method);}
        SsaForm.Remove(method);CopyCoalescer.Run(method);Simplifier.Simplify(method);DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);
        var module=new ModuleDefinition("box.dll",new AssemblyReference("mscorlib",new Version(4,0,0,0)));
        var core=ModuleDefinition.FromFile(typeof(object).Assembly.Location);var mapped=new Dictionary<string,TypeAnalysisContext>();
        TypeAnalysisContext Map(TypeAnalysisContext type)
        {
            if(mapped.TryGetValue(type.FullName,out var known))return known;
            var copy=new InjectedTypeAnalysisContext(_app.Assemblies.First(),type.Namespace,type.Name,type.FullName=="System.Object"?null:_app.SystemTypes.SystemValueTypeType,TypeAttributes.Public);
            copy.PutExtraData("AsmResolverType",core.TopLevelTypes.Single(t=>t.FullName==type.FullName));mapped[type.FullName]=copy;return copy;
        }
        var owner=new TypeDefinition("Independent","Functions",AType.Public|AType.Abstract|AType.Sealed){BaseType=module.CorLibTypeFactory.Object.Type};module.TopLevelTypes.Add(owner);
        var signature=MethodSignature.CreateStatic(module.CorLibTypeFactory.Object,
            method.Parameters.Select(p=>module.DefaultImporter.ImportTypeSignature(Map(p.ParameterType).ToTypeSignature())).ToArray());
        var definition=new MethodDefinition("Choose",AMethod.Public|AMethod.Static,signature);owner.Methods.Add(definition);
        for(var i=0;i<method.Parameters.Count;i++)definition.ParameterDefinitions.Add(new((ushort)(i+1),method.Parameters[i].ParameterName,0));
        foreach(var local in method.Locals.Concat(method.ParameterLocals).Distinct())if(local.Type!=null)local.Type=Map(local.Type);
        foreach(var instruction in method.ControlFlowGraph!.Instructions)
            for(var i=0;i<instruction.Operands.Count;i++)if(instruction.Operands[i] is TypeAnalysisContext type)instruction.SetOperand(i,Map(type));
        method.ReturnType=Map(method.ReturnType);IlGenerator.GenerateIl(method,definition);definition.CilMethodBody!.ComputeMaxStackOnBuild=true;
        foreach(var local in definition.CilMethodBody.LocalVariables)local.VariableType=module.DefaultImporter.ImportTypeSignature(local.VariableType);
        foreach(var instruction in definition.CilMethodBody.Instructions)if(instruction.Operand is ITypeDefOrRef type)instruction.Operand=module.DefaultImporter.ImportType(type);
        Assert.That(method.AnalysisWarnings,Is.Empty);
        var assembly=new AssemblyDefinition("SelectedBox"+Guid.NewGuid().ToString("N"),new Version(1,0));assembly.Modules.Add(module);
        using var stream=new MemoryStream();module.Write(stream);
        return Assembly.Load(stream.ToArray()).GetType("Independent.Functions")!.GetMethod("Choose")!;
    }

    private static ulong Bits(object actual)=>actual switch
    {
        byte v=>v,sbyte v=>unchecked((byte)v),ushort v=>v,short v=>unchecked((ushort)v),char v=>v,
        uint v=>v,int v=>unchecked((uint)v),ulong v=>v,long v=>unchecked((ulong)v),
        float v=>unchecked((uint)BitConverter.SingleToInt32Bits(v)),double v=>unchecked((ulong)BitConverter.DoubleToInt64Bits(v)),
        bool=>Unsafe.As<bool,byte>(ref Unsafe.Unbox<bool>(actual)),IntPtr v=>unchecked((ulong)v.ToInt64()),UIntPtr v=>v.ToUInt64(),
        _=>throw new Exception(actual.GetType().FullName),
    };
}
