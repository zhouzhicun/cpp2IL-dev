# ELF unwind audit

Run from the workspace root. This game-specific audit initializes the existing v1.45 game with Unity 2021.3.56f2; it does not invoke a full DLL export.

```sh
dotnet build Cpp2IL-development/tools/unwind-audit/unwind-audit.csproj -c Release -o 0928/eh-frame-boundaries/runner-bin
dotnet 0928/eh-frame-boundaries/runner-bin/unwind-audit.dll 0928/eh-frame-boundaries/all-current android_tower.defense.ant.conquer.games/v1.45/binary/libil2cpp.so android_tower.defense.ant.conquer.games/v1.45/binary/global-metadata.decrypted.dat 400000 --all
CPP2IL_ARM64_UNWIND=0 dotnet 0928/eh-frame-boundaries/runner-bin/unwind-audit.dll 0928/eh-frame-boundaries/all-baseline android_tower.defense.ant.conquer.games/v1.45/binary/libil2cpp.so android_tower.defense.ant.conquer.games/v1.45/binary/global-metadata.decrypted.dat 400000 --all
```

The display delta `400000` is hexadecimal and only affects displayed addresses; parsing and ownership use ELF addresses. Omit `--all` for the three-class and 100-LSDA-method sample. The audit adds the user example at ELF `0xBB3A74`.

`compare.py <audit-root>` checks matching completed manifests, binary/Core hashes, all boundary rows, independently captured LLVM FDE ranges, IDA instruction bytes, and three independent pyelftools LSDA samples. It requires pyelftools, `llvm-fde-ranges.json` containing `[start,end]` pairs from `llvm-dwarfdump --eh-frame`, and `ida-check.json`. The independent artifacts for this run are retained under `0928/eh-frame-boundaries`.

`ida_check.py <audit-root>` runs inside IDA against a separate database copy, reads existing function boundaries and the differing instruction ranges listed in `boundary-changes.json`, and exits without forcing function ranges or saving the database. It does not treat IDA's inferred function ownership as an oracle.

`NativeUnwindInfo` is native exception evidence. This change does not generate CIL catch/finally handlers or automatically merge non-contiguous FDE fragments into a managed function.
