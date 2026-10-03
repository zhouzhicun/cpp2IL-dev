using AssetRipper.Primitives;
using Cpp2IL.Core;
using Cpp2IL.PostProcessing;
if(args.Length!=2){Console.Error.WriteLine("Run from game workspace: PostProcessing.Runner <input-dll-directory> <new-output-directory>");return 2;}
Cpp2IlApi.Init();
Cpp2IlApi.RuntimeOptions=new(){
    PathToAssembly=Path.GetFullPath("android_tower.defense.ant.conquer.games/v1.45/binary/libil2cpp.so"),
    PathToMetadata=Path.GetFullPath("android_tower.defense.ant.conquer.games/v1.45/binary/global-metadata.decrypted.dat"),
    UnityVersion=new UnityVersion(2021,3,56,UnityVersionType.Final,2)};
Cpp2IlApi.InitializeLibCpp2Il(Cpp2IlApi.RuntimeOptions.PathToAssembly,Cpp2IlApi.RuntimeOptions.PathToMetadata,Cpp2IlApi.RuntimeOptions.UnityVersion);
PostProcessor.Run(Cpp2IlApi.CurrentAppContext!,args[0],args[1]);return 0;
