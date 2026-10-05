using System;
using System.Collections.Generic;
using System.Linq;
using Cpp2IL.Core.InstructionSets;
using Cpp2IL.Core.ISIL;
using Cpp2IL.Core.Model.Contexts;
using Disarm;
using Disarm.InternalDisassembly;

namespace Cpp2IL.Core.Utils;

/// <summary>Private native exception cells, proved independently of the handler
/// interpreter. Stack addresses passed to a callee need both an exact metadata
/// extent and an independent native footprint proof; a ref prototype alone is
/// never a bounded memory contract. The normal-only certificate used by the
/// handler interpreter is conditional on that interpreter accounting for every
/// exceptional effect; it cannot independently authorize removing a handler.</summary>
internal sealed class NativeExceptionStackFrame
{
    internal readonly record struct Pointer(int Kind, long Offset = 0); // 0 other, 1 frame, 2 conflicting origin
    private static readonly Dictionary<long, Pointer> NoSpills = new();
    private sealed record State(long Sp, Pointer[] Registers)
    {
        internal Dictionary<long, Pointer> Spills { get; init; } = NoSpills;
    }
    private sealed record Body(List<Arm64Instruction> Code, byte[] Bytes, Arm64CallPreanalysis Calls,
        NativeExceptionRegionGraph Graph);
    private const int MaxBufferCallDepth = 16;
    private sealed class ProofCache
    {
        internal readonly Dictionary<(ulong,Arm64Register,long,int),Pointer[]?> Exits=new();
        internal readonly Dictionary<ulong,Body?> Bodies=new();
    }
    private readonly record struct Access(ulong At, long Start, int Bytes, bool Normal, bool Spill);
    private readonly IReadOnlyList<Arm64Instruction> _code;
    private readonly State?[] _before;
    private readonly Access[] _accesses;
    private readonly (long Start, long Bytes)[] _buffers;
    private NativeExceptionStackFrame(IReadOnlyList<Arm64Instruction> code, State?[] before,
        Access[] accesses, (long, long)[] buffers)
    { _code=code;_before=before;_accesses=accesses;_buffers=buffers; }

    internal long? Cell(ulong at)
    {
        var index=Index(_code,at);
        if(index<0 || _before[index] is not { } state) return null;
        var i=_code[index];var start=state.Sp+i.MemOffset;
        if(i.MemBase!=Arm64Register.X31 || i.MemIndexMode!=Arm64MemoryIndexMode.Offset
            || i.MemAddendReg!=Arm64Register.INVALID || i.Mnemonic is not (Arm64Mnemonic.STR or Arm64Mnemonic.LDR)
            || i.Op0Reg is < Arm64Register.X0 or > Arm64Register.X31
            || state.Sp>=0 || start<state.Sp || start+8>0 || start%8!=0
            || _buffers.Any(b=>Overlap(start,8,b.Start,b.Bytes))
            || _accesses.Any(a=>Overlap(start,8,a.Start,a.Bytes) && (a.Normal || !a.Spill || a.Start!=start || a.Bytes!=8))) return null;
        return start;
    }

    internal long? BufferArgument(ulong at, int bytes)
    {
        var index=Index(_code,at);
        if(bytes<=0 || index<0 || _before[index] is not { } state
            || state.Registers[0] is not {Kind:1} pointer
            || !_buffers.Any(b=>b.Start==pointer.Offset && b.Bytes>=bytes))return null;
        return pointer.Offset;
    }

    internal long? StackAddress(ulong producer, int bytes)
    {
        var index=Index(_code,producer);
        if(bytes<=0 || index<0 || _before[index] is not { } state)return null;
        var instruction=_code[index];
        if(instruction.Mnemonic!=Arm64Mnemonic.ADD || instruction.Op1Reg!=Arm64Register.X31
            || instruction.Op2Kind!=Arm64OperandKind.Immediate)return null;
        var start=state.Sp+instruction.Op2Imm;
        return state.Sp<0 && start>=state.Sp && start+bytes<=0
            && _buffers.Any(b=>b.Start==start && b.Bytes>=bytes)?start:null;
    }

    // Cheap candidate coordinates only. Normal aliases/escaped buffers have not
    // yet been excluded. A caller must validate every used coordinate with Cell
    // after its complete handler-semantics proof succeeds.
    internal static IReadOnlyDictionary<ulong,long>? CandidateCells(IReadOnlyList<Arm64Instruction> code,
        NativeExceptionRegionGraph graph,Func<ulong,uint> word)
    {
        if(!graph.IsComplete || code.Count is 0 or >4096 || StackDepths(code,graph,word) is not { } depths)return null;
        var result=new Dictionary<ulong,long>();
        for(var n=0;n<code.Count;n++)
        {
            var i=code[n];if(depths[n] is not { } sp)continue;
            var start=sp+i.MemOffset;
            if(i.MemBase==Arm64Register.X31 && i.MemIndexMode==Arm64MemoryIndexMode.Offset
                && i.MemAddendReg==Arm64Register.INVALID && i.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.LDR
                && i.Op0Reg is >=Arm64Register.X0 and <=Arm64Register.X31
                && sp<0 && start>=sp && start+8<=0 && start%8==0)result.Add(i.Address,start);
        }
        return result;
    }

    internal static NativeExceptionStackFrame? Find(MethodAnalysisContext method, List<Arm64Instruction> code,
        Func<ulong,bool> empty)
    {
        if(method.NativeExceptionFlow?.Regions is not { IsComplete:true } graph) return null;
        var app=method.AppContext;var pre=Arm64CallPreanalysis.For(app,code,method);
        const string cacheKey="NativeExceptionStackFrame.BufferExits";
        ProofCache cache;
        lock(app)
        {
            cache=app.GetExtraData<ProofCache>(cacheKey)??new();
            app.PutExtraData(cacheKey,cache);
        }
        var tracing=Environment.GetEnvironmentVariable("CPP2IL_TRACE_NATIVE_FRAME")=="1";
        void Trace(string message){if(tracing)Logging.Logger.InfoNewline($"0x{method.UnderlyingPointer:X}: {message}","NativeFrame");}
        uint Word(ulong at)=>BitConverter.ToUInt32(method.RawBytes.AsSpan().Slice((int)(at-method.UnderlyingPointer),4));
        var wrapperTypes=method.NativeExceptionFlow.Frame?.ActionChains.Values.SelectMany(a=>a)
            .Where(a=>a.TypeInfo is >0).Select(a=>a.TypeInfo!.Value).Distinct().ToArray()??[];
        int? RuntimeInputs(Arm64CallPreanalysis.CallSite call)
        {
            var operation=Arm64ExceptionRuntimeProof.Known(call.Target.ImportName)
                ??(call.Target.Address is { } target?Arm64ExceptionRuntimeProof.Find(app,target)?.Operation:null);
            if(operation is NativeExceptionOperation.EndCatch or NativeExceptionOperation.Terminate or NativeExceptionOperation.Rethrow)return 0;
            if(operation is NativeExceptionOperation.BeginCatch or NativeExceptionOperation.BeginCatchAndTerminate or NativeExceptionOperation.ResumeUnwind)return 1;
            if(call.Target.Address is { } rethrow && wrapperTypes.Any(t=>Arm64ExceptionRethrowProof.Find(app,rethrow,t)!=null))return 1;
            return null;
        }
        IReadOnlyDictionary<Arm64Register,long>? Contract(ulong at)
        {
            if(!pre.Calls.TryGetValue(at,out var call)) return null;
            return MetadataContract(call);
        }
        IReadOnlyDictionary<Arm64Register,long>? MetadataContract(Arm64CallPreanalysis.CallSite call)
        {
            if(call.Target.Address is { } target && empty(target)) return new Dictionary<Arm64Register,long>();
            if(RuntimeInputs(call) is { } count)return Enumerable.Range(0,count).ToDictionary(n=>Arm64Register.X0+n,_=>0L);
            // A complete native proof establishes frame isolation even when
            // stripped runtime helpers have no name in the helper catalog.
            if(call.Target.Address is { } barrier && Arm64GlobalMemoryOnlyProof.Find(app,barrier))
                return new Dictionary<Arm64Register,long>();
            if(call.Methods.Count==0) return null;
            Dictionary<Arm64Register,long>? agreed=null;
            foreach(var callee in call.Methods)
            {
                if(callee.AppContext.InstructionSet.CallingConventionResolver is not Arm64CallingConventionResolver abi) return null;
                var args=abi.ResolveForNativeBody(callee);var types=new List<TypeAnalysisContext?>();
                if(!callee.IsStatic) types.Add(callee.DeclaringType!.IsValueType ? callee.DeclaringType : null);
                types.AddRange(callee.Parameters.Select(p=>p.ParameterType));types.Add(null); // MethodInfo
                if(args.Length!=types.Count) return null;
                var contract=new Dictionary<Arm64Register,long>();
                for(var n=0;n<args.Length;n++)
                {
                    if(args[n] is not Register r || !Enum.TryParse<Arm64Register>(r.Name,out var register)) continue;
                    var type=types[n];
                    if(type is ByRefTypeAnalysisContext byref) type=byref.ElementType;
                    else if(n>=(callee.IsStatic?0:1) && (type is not {IsValueType:true} || TypeSizes.UnboxedSize(type,8)<=16)) type=null;
                    var bytes=type is {IsValueType:true} && !type.HasAnyGenericParameters() ? TypeSizes.UnboxedSize(type,8) : 0;
                    contract[register]=bytes;
                }
                if(abi.NativeBodyReturnBuffer(callee) is Register buffer && Enum.TryParse<Arm64Register>(buffer.Name,out var hidden))
                    contract[hidden]=callee.ReturnType.HasAnyGenericParameters()?0:TypeSizes.UnboxedSize(callee.ReturnType,8);
                if(agreed!=null && (contract.Count!=agreed.Count || contract.Any(p=>!agreed.TryGetValue(p.Key,out var size)||size!=p.Value))) return null;
                agreed=contract;
            }
            return agreed;
        }
        bool Bounded(ulong at,Arm64Register register,long bytes)
        {
            if(bytes is <=0 or >4096 || !pre.Calls.TryGetValue(at,out var call) || call.Target.Address is not { } target) return false;
            lock(cache) return ProveBuffer(target,register,bytes,0)!=null;
        }
        Body? Read(ulong target)
        {
            if(cache.Bodies.TryGetValue(target,out var existing))return existing;
            cache.Bodies[target]=null;
            var prober=Arm64FunctionBoundaryProber.GetOrCreate(app);var boundary=prober.Probe(target);
            if(boundary.UnwindIssue!=null || boundary.Unwind is not {ExceptionDataIssue:null,ActionDataIssue:null} frame
                || frame.Start!=target || frame.End-target is 0 or >4096 || frame.CallSites.Any(s=>s.LandingPad!=0)
                || !app.Binary.TryMapVirtualAddressToRaw(target,out var raw) || raw<0 || raw+(long)(frame.End-target)>app.Binary.RawLength) return null;
            var data=app.Binary.GetRawBinaryContent().Slice((int)raw,(int)(frame.End-target)).ToArray();
            var instructions=Disassembler.Disassemble(data,target,new(true,true,false)).ToList();
            var native=Arm64CallPreanalysis.For(app,instructions);
            var flow=NativeExceptionFlow.Describe(frame,null,instructions,native.Calls,
                address=>Arm64ExceptionRuntimeProof.Find(app,address)?.Operation,prober.IsNoReturnTarget);
            var calleeGraph=NativeExceptionRegionGraph.Describe(frame,null,instructions,flow.Calls,prober.IsNoReturnTarget);
            return cache.Bodies[target]=new(instructions,data,native,calleeGraph);
        }
        Pointer[]? Transfer(Arm64CallPreanalysis calls,ulong at,Pointer[] input,bool tail,int depth)
        {
            var output=(Pointer[])input.Clone();
            if(!input.Take(19).Any(p=>p.Kind!=0))
            {
                for(var r=0;r<19;r++)output[r]=default;
                if(!tail)output[30]=default;
                return output;
            }
            if(calls.Calls.GetValueOrDefault(at) is {Target.Address:{ } destination} call)
            {
                if(empty(destination)){if(!tail)output[30]=default;return output;}
                if(RuntimeInputs(call) is { } count)
                {
                    // Proven exception ABI consumes only these inputs. Other
                    // volatile registers remain uncertain; they are not silently
                    // reclassified as non-frame values after a void call.
                    if(input.Take(count).Any(p=>p.Kind!=0))return null;
                    for(var r=0;r<19;r++)output[r]=new(2);
                    var operation=Arm64ExceptionRuntimeProof.Known(call.Target.ImportName)
                        ??Arm64ExceptionRuntimeProof.Find(app,destination)?.Operation;
                    if(operation==NativeExceptionOperation.BeginCatch)output[0]=default;
                    if(!tail)output[30]=default;
                    return output;
                }
                if(Arm64GlobalMemoryOnlyProof.FindExit(app,destination) is { } global)
                {
                    for(var r=0;r<31;r++)output[r]=global.Sources[r] is >=0 and <31 ? input[global.Sources[r]]
                        :global.Sources[r]==-2 && input.Where((p,n)=>p.Kind!=0 && (global.Inputs[r]&(1U<<n))!=0).Any()?new(2):default;
                    if(!tail)output[30]=default;
                    return output;
                }
                var args=MetadataContract(call);
                if(input.Take(19).Any(p=>p.Kind!=0))
                {
                    for(var r=0;r<19;r++)output[r]=default;
                    for(var r=0;r<19;r++)
                    {
                        if(input[r].Kind==0)continue;
                        if(input[r].Kind!=1)return null;
                        // Even a non-argument volatile register can retain a frame
                        // address. A zero extent proves it is never dereferenced.
                        var reg=Arm64Register.X0+r;var extent=args?.GetValueOrDefault(reg)??0;
                        if(extent is <0 or >4096 || ProveBuffer(destination,reg,extent,depth+1) is not { } exits)return null;
                        for(var result=0;result<19;result++)
                        {
                            if(exits[result].Kind==0)continue;
                            var fact=exits[result].Kind==1?new Pointer(1,input[r].Offset+exits[result].Offset):new(2);
                            output[result]=output[result].Kind==0?fact:output[result]==fact?fact:new(2);
                        }
                    }
                    output[30]=tail?input[30]:default;
                    return output;
                }
            }
            if(input.Take(19).Any(p=>p.Kind!=0))return null;
            for(var r=0;r<19;r++)output[r]=default;
            if(!tail)output[30]=default;
            return output;
        }
        Pointer[]? ProveBuffer(ulong target,Arm64Register register,long bytes,int depth)
        {
            if(depth>MaxBufferCallDepth || bytes is <0 or >4096)return null;
            Trace($"buffer 0x{target:X} {register}, {bytes} bytes, depth {depth}");
            var key=(target,register,bytes,MaxBufferCallDepth-depth);
            if(cache.Exits.TryGetValue(key,out var result))return result;
            cache.Exits[key]=null;
            if(Read(target) is not { } body)return null;
            var instructions=body.Code;var calleeGraph=body.Graph;
            uint CalleeWord(ulong address)=>BitConverter.ToUInt32(body.Bytes,(int)(address-target));
            Pointer[]? Effects(ulong address,Pointer[] input,bool tail)=>Transfer(body.Calls,address,input,tail,depth);
            var states=Flow(instructions,calleeGraph,CalleeWord,register,false,Effects);
            if(states==null || instructions.Where((i,n)=>states[n] is { } state && Store(i)
                && (Get(state,i.Op0Reg).Kind!=0 || Pair(i)&&Get(state,i.Op1Reg).Kind!=0)
                && PrivateSpill(i,state)).Any())
                states=Flow(instructions,calleeGraph,CalleeWord,register,false,Effects,privateSpills:true);
            if(states==null){Trace("buffer origin flow failed");return null;}
            var exits=new List<Pointer[]>();
            for(var n=0;n<instructions.Count;n++)
            {
                if(states[n] is not { } state) continue;
                var i=instructions[n];var pointer=Get(state,i.MemBase);
                if(pointer.Kind==2) return null;
                if(pointer.Kind==1 && i.MemBase!=Arm64Register.INVALID)
                {
                    var width=Width(i);
                    var start=pointer.Offset+(i.MemIndexMode==Arm64MemoryIndexMode.PostIndex?0:i.MemOffset);
                    if(width==0 || i.MemAddendReg!=Arm64Register.INVALID
                        || start<0 || start+width>bytes) return null;
                }
                if(Store(i) && (Get(state,i.Op0Reg).Kind!=0 || Pair(i)&&Get(state,i.Op1Reg).Kind!=0)
                    && !PrivateSpill(i,state)) return null;
                var tail=i.Mnemonic==Arm64Mnemonic.B && !calleeGraph.Nodes[i.Address].Successors.Contains(i.BranchTarget);
                if(i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR || tail)
                {
                    var nested=body.Calls.Calls.GetValueOrDefault(i.Address);
                    var arguments=nested==null?null:MetadataContract(nested);
                    if(arguments!=null)foreach(var (argument,extent) in arguments)
                    {
                        var origin=Get(state,argument);if(origin.Kind==0)continue;
                        Trace($"nested 0x{i.Address:X} {argument}: origin {origin}, extent {extent}");
                        if(origin.Kind!=1 || extent<=0 || origin.Offset<0 || origin.Offset+extent>bytes
                            || nested!.Target.Address is not { } destination
                            || ProveBuffer(destination,argument,extent,depth+1)==null)return null;
                    }
                    if(tail)
                    {
                        if(Effects(i.Address,state.Registers,true) is not { } tailExit)return null;
                        exits.Add(tailExit);
                    }
                }
                if(i.Mnemonic==Arm64Mnemonic.RET)
                {
                    if(CalleeWord(i.Address)!=0xd65f03c0)return null;
                    exits.Add(state.Registers);
                }
                if(i.Mnemonic==Arm64Mnemonic.BR && state.Registers.Take(19).Any(p=>p.Kind!=0))return null;
            }
            if(exits.Count==0)
            {
                // A native no-return contract has no register result. Its full
                // body was still checked above for memory accesses and escapes.
                // Callers' topology, not these placeholder outputs, removes the
                // normal edge. Unproved non-returning loops are refused.
                if(!Arm64FunctionBoundaryProber.GetOrCreate(app).IsNoReturnTarget(target))return null;
                return cache.Exits[key]=new Pointer[31];
            }
            var joined=(Pointer[])exits[0].Clone();
            foreach(var exit in exits.Skip(1))for(var r=0;r<31;r++)if(joined[r]!=exit[r])joined[r]=new(2);
            Trace($"buffer 0x{target:X} proved, {exits.Count} normal exits");
            return cache.Exits[key]=joined;
        }
        NativeExceptionStackFrame? result;
        lock(cache)result=Describe(code,graph,Word,Contract,Bounded,method.IsVoid,
            (at,input,tail)=>Transfer(pre,at,input,tail,-1),normalOnly:true);
        Trace($"private stack frame proved={result!=null}");
        return result;
    }

    internal static NativeExceptionStackFrame? Describe(IReadOnlyList<Arm64Instruction> code,NativeExceptionRegionGraph graph,
        Func<ulong,uint> word,Func<ulong,IReadOnlyDictionary<Arm64Register,long>?> contract,
        Func<ulong,Arm64Register,long,bool> bounded,bool returnsVoid=false,
        Func<ulong,Pointer[],bool,Pointer[]?>? callEffects=null,bool normalOnly=false)
    {
        var states=Flow(code,graph,word,null,true,callEffects,includeExceptions:!normalOnly);if(states==null) return null;
        if(normalOnly)
        {
            // SP is restored by unwinding at each landing pad. Its depth still
            // has to agree along every native edge, including secondary cleanup.
            // Register/exception-value semantics are checked by Run, not merged
            // back into the independent normal-execution address analysis.
            var depths=StackDepths(code,graph,word);if(depths==null)return null;
            for(var n=0;n<code.Count;n++)if(states[n]==null && depths[n] is { } depth)
                states[n]=new(depth,new Pointer[31]);
        }
        var accesses=new List<Access>();var buffers=new List<(long,long)>();
        for(var n=0;n<code.Count;n++)
        {
            if(states[n] is not { } state) continue;
            var i=code[n];var pointer=i.MemBase==Arm64Register.X31 ? new Pointer(1,state.Sp) : Get(state,i.MemBase);
            if(pointer.Kind==2) return null;
            if(pointer.Kind==1 && i.MemBase!=Arm64Register.INVALID)
            {
                var width=Width(i);
                if(width==0 || i.MemAddendReg!=Arm64Register.INVALID) return null;
                var start=pointer.Offset+(i.MemIndexMode==Arm64MemoryIndexMode.PostIndex?0:i.MemOffset);
                accesses.Add(new(i.Address,start,width,graph.Nodes[i.Address].MayReachNormally,
                    i.MemBase==Arm64Register.X31 && i.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.STR
                    && i.Op0Reg is >=Arm64Register.X0 and <=Arm64Register.X31 && i.MemIndexMode==Arm64MemoryIndexMode.Offset));
            }
            if(normalOnly && !graph.Nodes[i.Address].MayReachNormally)continue;
            if(Store(i) && (Get(state,i.Op0Reg).Kind!=0 || Pair(i)&&Get(state,i.Op1Reg).Kind!=0)) return null;
            if(!returnsVoid && i.Mnemonic==Arm64Mnemonic.RET && Get(state,Arm64Register.X0).Kind!=0) return null;
            if(i.Mnemonic==Arm64Mnemonic.BR && state.Registers.Take(9).Any(p=>p.Kind!=0))return null;
            if(i.Mnemonic==Arm64Mnemonic.B && !graph.Nodes[i.Address].Successors.Contains(i.BranchTarget)
                && state.Registers.Take(9).Any(p=>p.Kind!=0)) return null;
            if(i.Mnemonic is not (Arm64Mnemonic.BL or Arm64Mnemonic.BLR)) continue;
            var arguments=contract(i.Address);
            if(arguments==null)
            {
                if(callEffects==null && state.Registers.Take(19).Any(p=>p.Kind!=0)) return null;
                continue;
            }
            foreach(var (register,bytes) in arguments)
            {
                var argument=Get(state,register);if(argument.Kind==0)continue;
                if(argument.Kind!=1 || bytes<=0 || argument.Offset<state.Sp || argument.Offset+bytes>0
                    || !bounded(i.Address,register,bytes)) return null;
                buffers.Add((argument.Offset,bytes));
            }
        }
        return new(code,states,accesses.ToArray(),buffers.ToArray());
    }

    // Shared origin-flow machinery for this frame and independently checked
    // callee buffers. Conflicting origins are retained, never erased to "other".
    private static State?[]? Flow(IReadOnlyList<Arm64Instruction> code,NativeExceptionRegionGraph graph,
        Func<ulong,uint> word,Arm64Register? incoming,bool frame,
        Func<ulong,Pointer[],bool,Pointer[]?>? callEffects=null,bool includeExceptions=true,bool privateSpills=false)
    {
        if(!graph.IsComplete || code.Count is 0 or >4096) return null;
        var states=new State?[code.Count];var first=new Pointer[31];
        if(incoming is { } r) first[r-Arm64Register.X0]=new(1);
        states[0]=new(0,first);var pending=new Queue<int>();pending.Enqueue(0);var queued=new bool[code.Count];queued[0]=true;var work=0;
        while(pending.TryDequeue(out var n))
        {
            if(++work>131072) return null;
            queued[n]=false;var before=states[n]!;var spills=privateSpills?new Dictionary<long,Pointer>(before.Spills):NoSpills;var registers=(Pointer[])before.Registers.Clone();var sp=before.Sp;var i=code[n];
            if(!Arm64TransparentFinally.KnownEffects(i)) return null;
            var result=default(Pointer);var bits=word(i.Address);
            var immediate=i.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.MOV
                && (bits&0x1f000000)==0x11000000;
            var fromSp=immediate && ((bits>>5)&31)==31;
            if(i.Mnemonic==Arm64Mnemonic.MOV && i.Op1Kind==Arm64OperandKind.Register)
                result=fromSp && frame ? new(1,sp) : Get(before,i.Op1Reg);
            else if(immediate && i.Op2Kind==Arm64OperandKind.Immediate)
            {
                var basis=fromSp && frame ? new Pointer(1,sp) : Get(before,i.Op1Reg);
                var delta=(i.Mnemonic==Arm64Mnemonic.SUB?-1:1)*i.Op2Imm;
                if(basis.Kind==1) result=new(1,basis.Offset+delta);
                else if(basis.Kind==2) result=basis;
            }
            // The callee's frame is disjoint from the caller buffer being proved.
            // Only direct SP-relative private slots are admitted: taking their
            // address would require a separate escape/alias proof.
            if(privateSpills && fromSp && (bits&31)!=31) return null;
            if(privateSpills && i.MemBase==Arm64Register.X31 && Width(i)>0)
            {
                var start=before.Sp+(i.MemIndexMode==Arm64MemoryIndexMode.PostIndex?0:i.MemOffset);
                var activeSp=i.MemIndexMode==Arm64MemoryIndexMode.PreIndex?before.Sp+i.MemOffset:before.Sp;
                var width=Width(i);
                if(activeSp>=0 || start<activeSp || start+width>0 || i.MemAddendReg!=Arm64Register.INVALID)return null;
                if(Store(i))
                {
                    foreach(var cell in spills.Keys.Where(k=>Overlap(k,8,start,width)).ToArray())
                        spills[cell]=new(2);
                    if(i.Op0Reg is >=Arm64Register.X0 and <=Arm64Register.X31 && start%8==0
                        && width==(Pair(i)?16:8))
                    {
                        spills[start]=Get(before,i.Op0Reg);
                        if(Pair(i))spills[start+8]=Get(before,i.Op1Reg);
                    }
                }
                else if(i.Mnemonic is Arm64Mnemonic.LDR or Arm64Mnemonic.LDUR or Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP)
                {
                    result=i.Op0Reg is >=Arm64Register.X0 and <=Arm64Register.X30 && start%8==0
                        && width==(Pair(i)?16:8)?spills.GetValueOrDefault(start,new(2))
                        :spills.Any(c=>c.Value.Kind!=0&&Overlap(c.Key,8,start,width))?new(2):default;
                }
                else return null;
                if(!Store(i) && result.Kind!=0 && i.Op0Reg is not (>=Arm64Register.X0 and <=Arm64Register.X30))return null;
            }
            if(immediate && result.Kind!=0 && (bits&((1U<<22)|(1U<<29)))!=0) return null;
            // Pointer-consuming operations outside this vocabulary cannot be
            // silently treated as arithmetic which kills the origin.
            if(!immediate && i.Mnemonic is not (Arm64Mnemonic.MOV or Arm64Mnemonic.BL or Arm64Mnemonic.BLR
                or Arm64Mnemonic.B or Arm64Mnemonic.RET or Arm64Mnemonic.NOP or Arm64Mnemonic.CBZ or Arm64Mnemonic.CBNZ)
                && Width(i)==0 && new[]{i.Op1Reg,i.Op2Reg,i.Op3Reg}.Any(r=>Get(before,r).Kind!=0)) return null;
            if((bits&0x80000000)==0 && result.Kind!=0) return null; // W truncation destroys the address contract.
            if(immediate && (bits&31)==31)
            {
                if((bits&(1U<<29))!=0 || !fromSp) return null;
                if(frame) {if(result.Kind!=1)return null;sp=result.Offset;}
                else sp+=(i.Mnemonic==Arm64Mnemonic.SUB?-1:1)*i.Op2Imm;
            }
            if(i.MemBase==Arm64Register.X31 && i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex)
                sp+=i.MemOffset;
            if((frame || privateSpills) && (sp>0 || sp < -65536 || sp%16!=0)) return null;
            if(privateSpills)foreach(var slot in spills.Keys.Where(k=>k<sp).ToArray())spills.Remove(slot);
            for(var reg=Arm64Register.X0;reg<=Arm64Register.X30;reg++)
                if(Arm64TransparentFinally.Writes(i,reg)) registers[reg-Arm64Register.X0]=default;
            if(i.Op0Reg is >=Arm64Register.X0 and <=Arm64Register.X30 && Arm64TransparentFinally.Writes(i,i.Op0Reg))
                registers[i.Op0Reg-Arm64Register.X0]=result;
            if(privateSpills && i.MemBase==Arm64Register.X31 && i.Mnemonic is Arm64Mnemonic.LDP or Arm64Mnemonic.LDNP
                && i.Op1Reg is >=Arm64Register.X0 and <=Arm64Register.X30)
            {
                var start=before.Sp+(i.MemIndexMode==Arm64MemoryIndexMode.PostIndex?0:i.MemOffset);
                registers[i.Op1Reg-Arm64Register.X0]=before.Spills.GetValueOrDefault(start+8,new(2));
            }
            if(i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex
                && i.MemBase is >=Arm64Register.X0 and <=Arm64Register.X30)
            {
                var basis=Get(before,i.MemBase);
                registers[i.MemBase-Arm64Register.X0]=basis.Kind==1?new(1,basis.Offset+i.MemOffset):basis;
            }
            var node=graph.Nodes[i.Address];
            var tail=i.Mnemonic==Arm64Mnemonic.B && !node.Successors.Contains(i.BranchTarget);
            if(i.Mnemonic is Arm64Mnemonic.BL or Arm64Mnemonic.BLR || tail)
            {
                // A callee may return/copy an address even when the managed
                // signature is void. Until register-exit summaries are proved,
                // preserve that uncertainty instead of inventing non-frame
                // outputs from a clobber. Consumers must overwrite/refine them.
                if(callEffects!=null)
                {
                    if(callEffects(i.Address,before.Registers,tail) is not {Length:31} outputs)return null;
                    registers=outputs;
                }
                else
                {
                    var pointerInput=before.Registers.Take(19).Any(p=>p.Kind!=0);
                    for(var reg=0;reg<19;reg++)registers[reg]=pointerInput?new(2):default;
                    if(!tail)registers[30]=default;
                }
            }
            var after=new State(sp,registers){Spills=spills};
            foreach(var address in node.Successors.Concat(includeExceptions && node.ExceptionalSuccessor is { } exceptional?[exceptional]:Array.Empty<ulong>()))
            {
                var at=Index(code,address);if(at<0)return null;var changed=false;
                var output=(Pointer[])after.Registers.Clone();
                if(node.ExceptionalSuccessor==address)
                {
                    output=(Pointer[])before.Registers.Clone();
                    var pointerInput=before.Registers.Take(19).Any(p=>p.Kind!=0);
                    for(var volatileRegister=0;volatileRegister<19;volatileRegister++)output[volatileRegister]=pointerInput?new(2):default;
                    output[0]=default;output[1]=default;output[30]=default;
                }
                if(states[at] is not { } prior){states[at]=new(after.Sp,output){Spills=privateSpills?new(after.Spills):NoSpills};changed=true;}
                else
                {
                    if(prior.Sp!=after.Sp)return null;
                    if(privateSpills)foreach(var slot in prior.Spills.Keys.Union(after.Spills.Keys).ToArray())
                    {
                        var previous=prior.Spills.GetValueOrDefault(slot,new(2));
                        var next=after.Spills.GetValueOrDefault(slot,new(2));
                        if(!prior.Spills.ContainsKey(slot) || previous!=next && previous.Kind!=2)
                        {prior.Spills[slot]=new(2);changed=true;}
                    }
                    for(var reg=0;reg<31;reg++)if(prior.Registers[reg]!=output[reg] && prior.Registers[reg].Kind!=2)
                    {prior.Registers[reg]=new(2);changed=true;}
                }
                if(changed&&!queued[at]){pending.Enqueue(at);queued[at]=true;}
            }
        }
        return states;
    }

    private static bool PrivateSpill(Arm64Instruction i,State state)
    {
        var start=state.Sp+(i.MemIndexMode==Arm64MemoryIndexMode.PostIndex?0:i.MemOffset);
        var activeSp=i.MemIndexMode==Arm64MemoryIndexMode.PreIndex?state.Sp+i.MemOffset:state.Sp;
        return i.MemBase==Arm64Register.X31 && i.MemAddendReg==Arm64Register.INVALID
            && i.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STUR or Arm64Mnemonic.STP or Arm64Mnemonic.STNP
            && i.Op0Reg is >=Arm64Register.X0 and <=Arm64Register.X31
            && Width(i)==(Pair(i)?16:8) && activeSp<0 && start>=activeSp && start+Width(i)<=0 && start%8==0;
    }

    internal static Pointer[][]? CalleeOrigins(IReadOnlyList<Arm64Instruction> code,NativeExceptionRegionGraph graph,
        Func<ulong,uint> word,Arm64Register incoming)
        =>Flow(code,graph,word,incoming,false,privateSpills:true)?.Select(s=>s?.Registers??Array.Empty<Pointer>()).ToArray();

    private static long?[]? StackDepths(IReadOnlyList<Arm64Instruction> code,NativeExceptionRegionGraph graph,Func<ulong,uint> word)
    {
        var depths=new long?[code.Count];depths[0]=0;var pending=new Queue<int>();pending.Enqueue(0);
        while(pending.TryDequeue(out var n))
        {
            var i=code[n];var sp=depths[n]!.Value;var bits=word(i.Address);
            if(i.Op0Reg is Arm64Register.X31 or Arm64Register.W31 && i.Mnemonic is Arm64Mnemonic.ADD or Arm64Mnemonic.SUB or Arm64Mnemonic.MOV)
            {
                if((bits&0x9f60001fU)!=0x9100001fU || ((bits>>5)&31)!=31
                    || i.Op2Kind!=Arm64OperandKind.Immediate)return null;
                sp+=(i.Mnemonic==Arm64Mnemonic.SUB?-1:1)*i.Op2Imm;
            }
            if(i.MemBase==Arm64Register.X31 && i.MemIndexMode is Arm64MemoryIndexMode.PreIndex or Arm64MemoryIndexMode.PostIndex)
                sp+=i.MemOffset;
            if(sp>0 || sp < -65536 || sp%16!=0)return null;
            var node=graph.Nodes[i.Address];
            foreach(var address in node.Successors.Concat(node.ExceptionalSuccessor is { } exceptional?[exceptional]:Array.Empty<ulong>()))
            {
                var at=Index(code,address);if(at<0)return null;
                if(depths[at] is { } previous){if(previous!=sp)return null;}
                else{depths[at]=sp;pending.Enqueue(at);}
            }
        }
        return depths;
    }

    private static Pointer Get(State state,Arm64Register r)=>r is >=Arm64Register.X0 and <=Arm64Register.X30
        ?state.Registers[r-Arm64Register.X0]:r is >=Arm64Register.W0 and <=Arm64Register.W30
            && state.Registers[r-Arm64Register.W0].Kind!=0?new(2):default;
    private static int Index(IReadOnlyList<Arm64Instruction> code,ulong at)=>code.Count!=0 && at>=code[0].Address
        && (at-code[0].Address)%4==0 && (at-code[0].Address)/4<(ulong)code.Count?(int)((at-code[0].Address)/4):-1;
    private static int Width(Arm64Instruction i)=>Arm64MemoryAccessWidth.Of(i) is var width && width!=0
        ?(i.Op0Reg is >=Arm64Register.V0 and <=Arm64Register.V31?16:width)*(Pair(i)?2:1):0;
    private static bool Pair(Arm64Instruction i)=>i.Mnemonic is Arm64Mnemonic.STP or Arm64Mnemonic.LDP or Arm64Mnemonic.STNP or Arm64Mnemonic.LDNP or Arm64Mnemonic.LDPSW;
    private static bool Store(Arm64Instruction i)=>i.Mnemonic is Arm64Mnemonic.STR or Arm64Mnemonic.STRB or Arm64Mnemonic.STRH or Arm64Mnemonic.STUR or Arm64Mnemonic.STURB or Arm64Mnemonic.STURH or Arm64Mnemonic.STP or Arm64Mnemonic.STNP or Arm64Mnemonic.STLR;
    private static bool Overlap(long a,long bytes,long b,long size)=>a<b+size && b<a+bytes;
}
