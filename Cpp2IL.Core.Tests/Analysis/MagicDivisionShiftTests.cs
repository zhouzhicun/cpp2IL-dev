using System.Collections.Generic;
using System;
using System.Linq;
using System.Reflection;
using Cpp2IL.Core.Analysis.Idioms;
using Cpp2IL.Core.Analysis.Patterns;
using Cpp2IL.Core.Graphs;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Cpp2IL.Core.Analysis;
using Cpp2IL.Core.InstructionSets;
using Disarm;

namespace Cpp2IL.Core.Tests.Analysis;

public class MagicDivisionShiftTests
{
    [Test]
    public void DecodedUnsignedMultiplyCorrectionExecutesDivisionBySeven()
    {
        var app=TestGameLoader.LoadSimple2019Game();var t=app.SystemTypes;
        var owner=new InjectedTypeAnalysisContext(app.Assemblies.First(),"Tests","UnsignedMagic",t.SystemObjectType,TypeAttributes.Public);
        var method=owner.InjectMethodContext("Run",t.SystemUInt32Type,MethodAttributes.Public|MethodAttributes.Static,t.SystemUInt32Type);
        var n=new LocalVariable(method.Parameters[0].ParameterName,new Register(null,"X0"),t.SystemUInt32Type){ParameterIndex=0};
        var native=Disassembler.Disassemble(BitConverter.GetBytes(0x9BA17C02U),0).ToList(); // UMULL X2,W0,W1
        List<Instruction> body=[];new NewArmV8InstructionSet().ConvertInstructionStatement(native[0],native,0,body,[],method);
        var registers=new Dictionary<string,IOperand>{["X0"]=n,["X1"]=new Immediate(0x24924925)};
        method.Locals=[n];method.ParameterLocals=[n];method.AnalysisWarnings=[];
        LocalVariable Local(string name,TypeAnalysisContext type){var l=new LocalVariable(name,new Register(null,name),type);method.Locals.Add(l);return l;}
        foreach(var instruction in body)
        {
            var dest=(Register)instruction.Operands[0];
            for(var i=1;i<instruction.Operands.Count;i++)if(instruction.Operands[i] is Register source)instruction.SetOperand(i,registers[source.Name]);
            var local=Local(dest.Name,instruction.OpCode==OpCode.Convert?(TypeAnalysisContext)instruction.Operands[1]:t.SystemUInt64Type);
            instruction.SetOperand(0,local);registers[dest.Name]=local;
        }
        var anchor=body.Single(i=>i.OpCode==OpCode.Multiply);
        var high=Local("high",t.SystemUInt32Type);var difference=Local("difference",t.SystemUInt32Type);
        var half=Local("half",t.SystemUInt32Type);var sum=Local("sum",t.SystemUInt32Type);var result=Local("result",t.SystemUInt32Type);
        body.Add(new(10,OpCode.ShiftRightUnsigned,high,registers["X2"],new Immediate(32)){IntegerShiftWidth=64});
        body.Add(new(11,OpCode.Subtract,difference,n,high){IntegerArithmeticWidth=32});
        body.Add(new(12,OpCode.ShiftRightUnsigned,half,difference,new Immediate(1)){IntegerShiftWidth=32});
        body.Add(new(13,OpCode.Add,sum,half,high){IntegerArithmeticWidth=32});
        var final=new Instruction(14,OpCode.ShiftRightUnsigned,result,sum,new Immediate(2)){IntegerShiftWidth=32};
        body.Add(final);body.Add(new(15,OpCode.Return,result));method.ControlFlowGraph=new(body);
        for(var round=0;round<8 && ConstantFolder.Run(method);round++)SsaSimplifier.Run(method);
        var context=new MatchContext(method){Current=anchor};
        Assert.That(ArithmeticIdioms.All.Single(i=>i.Name=="magic-division").Rewrite(anchor,context),Is.True);
        Assert.That(final.OpCode,Is.EqualTo(OpCode.DivideUnsigned));
        DeadCodeEliminator.Run(method);LocalVariables.RemoveUnused(method);
        var run=new AggregateExecutionHarness(app).Emit(method).GetMethod("Run")!.CreateDelegate<Func<uint,uint>>();
        foreach(var value in new uint[]{0,1,6,7,8,60,65535,0x7FFFFFFF,0x80000000,0xFFFFFFFF})
            Assert.That(run(value),Is.EqualTo(value/7));
    }

    [TestCase(false, false, false)]
    [TestCase(true, false, false)]
    [TestCase(false, true, false)]
    [TestCase(false, true, true)]
    public void RecognizesDivisionBy60ThroughLifterWidthCastsOnly(bool unrelatedCast, bool decoded, bool wideSource)
    {
        var app = TestGameLoader.LoadSimple2019Game();
        var owner = new InjectedTypeAnalysisContext(app.Assemblies.First(), "Tests", "MagicShift", app.SystemTypes.SystemObjectType, TypeAttributes.Public);
        var method = owner.InjectMethodContext("Test", app.SystemTypes.SystemInt32Type, MethodAttributes.Static);
        var instructions = new List<Instruction>();
        LocalVariable Local(string name, TypeAnalysisContext type) => new(name, new Register(null, name), type);
        var n = Local("n", wideSource ? app.SystemTypes.SystemInt64Type : app.SystemTypes.SystemInt32Type);
        var product = Local("product", app.SystemTypes.SystemInt64Type);
        var corrected = Local("corrected", app.SystemTypes.SystemInt32Type);
        var result = Local("result", app.SystemTypes.SystemInt64Type); // stale machine-intermediate type must be replaced
        var anchor = new Instruction(0, OpCode.Multiply, product, n, new Immediate(-2004318071));
        if (!decoded) instructions.Add(anchor);
        else
        {
            var native = Disassembler.Disassemble(BitConverter.GetBytes(0x9B217C02U),0).ToList(); // SMULL X2,W0,W1
            new NewArmV8InstructionSet().ConvertInstructionStatement(native[0],native,0,instructions,[],method);
            var registers = new Dictionary<string,IOperand> { ["X0"]=n, ["X1"]=new Immediate(-2004318071) };
            foreach(var instruction in instructions)
            {
                var destination = (Register)instruction.Operands[0];
                for(var i=1;i<instruction.Operands.Count;i++)
                    if(instruction.Operands[i] is Register source) instruction.SetOperand(i,registers[source.Name]);
                var local = instruction.OpCode==OpCode.Convert ? Local(destination.Name,(TypeAnalysisContext)instruction.Operands[1]) : product;
                instruction.SetOperand(0,local);registers[destination.Name]=local;
            }
            anchor=instructions.Single(i=>i.OpCode==OpCode.Multiply);
        }
        LocalVariable Shift(LocalVariable source, int amount, bool logical, TypeAnalysisContext type)
        {
            var cast = new LocalVariable("cast", new Register(null, unrelatedCast ? "USERCAST" : "SHIFTINPUT", instructions.Count), type);
            var shifted = Local($"shifted{instructions.Count}", type);
            instructions.Add(new(instructions.Count, OpCode.Convert, cast, type, source));
            instructions.Add(new(instructions.Count, logical ? OpCode.ShiftRightUnsigned : OpCode.ShiftRight, shifted, cast, new Immediate(amount)));
            return shifted;
        }
        var high = Shift(product, 32, true, app.SystemTypes.SystemUInt64Type);
        instructions.Add(new(instructions.Count, OpCode.Add, corrected, high, n));
        var quotientPart = Shift(corrected, 5, false, app.SystemTypes.SystemInt32Type);
        var sign = Shift(corrected, 31, true, app.SystemTypes.SystemUInt32Type);
        var sum = new Instruction(instructions.Count, OpCode.Add, result, quotientPart, sign);
        instructions.Add(sum);
        var choice = Local("choice", app.SystemTypes.SystemInt64Type);
        var scaled = Local("scaled", app.SystemTypes.SystemInt64Type);
        var explicitWide = Local("explicitWide", app.SystemTypes.SystemInt64Type);
        instructions.Add(new(instructions.Count, OpCode.Phi, choice, result, new Immediate(-2147483)));
        instructions.Add(new(instructions.Count, OpCode.Multiply, scaled, choice, new Immediate(5)));
        instructions.Add(new(instructions.Count, OpCode.Convert, explicitWide, app.SystemTypes.SystemInt64Type, result));
        instructions.Add(new(instructions.Count, OpCode.Return, scaled));
        method.ControlFlowGraph = new ISILControlFlowGraph(instructions);
        if(decoded)
            for(var i=0;i<8 && ConstantFolder.Run(method);i++) SsaSimplifier.Run(method);
        var context = new MatchContext(method) { Current = anchor };
        var idiom = ArithmeticIdioms.All.Single(i => i.Name == "magic-division");
        Assert.That(idiom.Rewrite(anchor, context), Is.EqualTo(!unrelatedCast && !wideSource));
        if (unrelatedCast || wideSource) return;
        Assert.That(sum.OpCode, Is.EqualTo(OpCode.Divide));
        Assert.That(sum.Operands[1], Is.SameAs(n));
        Assert.That(((Immediate)sum.Operands[2]).Value, Is.EqualTo(60));
        Assert.That(result.Type, Is.SameAs(app.SystemTypes.SystemInt32Type));
        Assert.That(choice.Type, Is.SameAs(app.SystemTypes.SystemInt32Type));
        Assert.That(scaled.Type, Is.SameAs(app.SystemTypes.SystemInt32Type));
        Assert.That(explicitWide.Type, Is.SameAs(app.SystemTypes.SystemInt64Type), "an explicit cast remains a type boundary");
    }
}
