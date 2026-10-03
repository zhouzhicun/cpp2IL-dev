# Ctree evidence pilot

This game-specific pilot extends the existing targeted Cpp2IL runner. It exports native ranges, typed ISIL facts, managed field metadata, and DLLs; IDA exports ctree, optimized microcode, CFG, native bytes, and pseudocode. The comparator checks input/run identity and method boundaries before corroborating individual direct call targets. It never certifies whole methods or writes IDA-inferred types into the recovery pipeline.

The runner currently uses the tower.defense.ant.conquer.games v1.45 inputs and Unity 2021.3.56f2 relative to the workspace root. Its second argument is a comma-separated list of **fully qualified** types; nested types are included. The runner records attempted methods, including capture failures, in its result inventory.

From the workspace root:

```sh
python3 -m unittest discover -s Cpp2IL-development/tools/ctree-evidence -p 'test*.py'
dotnet build Cpp2IL-development/tools/ctree-evidence/runner/runner.csproj -c Release -o 0928/ctree-crosscheck/runner-bin
CPP2IL_SEQUENTIAL=1 dotnet 0928/ctree-crosscheck/runner-bin/runner.dll 0928/ctree-crosscheck/probe CommonGameModule.Activity.ActivityItemData,Proj_hczzq.LevelControl,CommonGameModule.Debugger.UGUI.ConsoleWindow.ConsoleSearchCtrl
```

Make a separate copy of the matching IDA database. Run the following with absolute paths substituted; `export_ida.py` takes the trial output directory and input binary as arguments:

```text
idat -A -L/path/to/ida.log '-S/path/to/export_ida.py /path/to/ctree-crosscheck /path/to/libil2cpp.so' /path/to/database-copy.i64
```

Then run:

```sh
python3 Cpp2IL-development/tools/ctree-evidence/evidence.py 0928/ctree-crosscheck
```

The output is `reports/INDEX.md`, `reports/evidence.json`, and `reports/summary.json`. `ida/explicit-range-probe.json` records the separate snippet-mode boundary experiment. IDA 9.3's convenience wrapper shadows its range overload, so the probe calls that version's generated SWIG entry point; portability to other versions has not been tested.

`target_difference_requires_review` includes legitimate native-to-managed lowering and condition inversions. `external_branch` conservatively blocks automatic corroboration, including for potential tail calls. Missing node addresses and synthetic ISIL instructions are not silently treated as matches. Every run regenerates evidence; cached results are not reused yet.

The trial report is at `0928/ctree-crosscheck/REPORT.md` in the workspace.

## Structural address evidence

Schema version 2 exports explicit `x/y/z` child IDs, local-variable IDs and call-argument node IDs. `semantics.py` recognizes the conservative inline path `ref → memref* → idx → memptr → var`; it does not parse printed C++ names, cross pointer loads, or ignore casts. It checks parent links, cycles and member storage ranges. Candidate layouts record array header, element stride, field displacement and leaf width.

The runner exports managed array-field address chains from final ISIL with actual field owners and names. Comparisons use the same native address, or the same direct-call address/target/argument position when ISIL has inlined the expression. `layout_corroborated` means these four layout quantities agree after boundary and byte checks. It does **not** establish array/index identity, exception behavior or whole-method equivalence. Open layouts, absent structure and ambiguous evidence remain unconfirmed.

The core recovery rule independently requires managed metadata layout, native pointer-width arithmetic and copies, a dominating unsigned array-range proof, and consumers of the exact managed ref type. Ctree provides an external check when developing the rule; ordinary Cpp2IL exports do not need IDA or consume its JSON. The follow-up experiment and six-assembly A/B results are under `0928/ctree-semantic/`.
