"""Validate and recount the three-class pilot after probe + IDA export."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from evidence import analyze

root = Path(sys.argv[1]).resolve()
workspace = root.parent.parent
analyze(root)
read = lambda p: json.loads(p.read_text())
sha = lambda p: hashlib.sha256(p.read_bytes()).hexdigest()
probe = read(root/'probe/manifest.json')
export = read(root/'ida/manifest.json')
methods = read(root/'probe/methods.json')
assert len(methods) == probe['attempted_methods'] == 80
assert all(not m.get('error') for m in methods)
assert len(export['methods']) == 80 and all(not m['error'] for m in export['methods'])
assert probe['core_sha256'] == sha(root/'runner-bin/Cpp2IL.Core.dll') == sha(workspace/'Cpp2IL-development/Cpp2IL.Core.Tests/bin/Release/net10.0/Cpp2IL.Core.dll')
for method in methods:
    data = read(root/'ida'/f"{method['native_va']:X}.json")
    assert data['bytes_match'] and data['run_id'] == probe['run_id']
    assert data['nodes'] and data['microcode']
    assert len({n['id'] for n in data['nodes']}) == len(data['nodes'])
snippet = read(root/'ida/explicit-range-probe.json')
assert not snippet.get('error') and snippet['is_snippet'] and snippet['node_addresses_within_requested_range']
counts = []
for target in read(root/'probe/target-descriptors.json'):
    dll = root/'probe/dll'/f"{target['assembly']}.dll"
    path = root/'reports'/f"{target['name']}.cs"
    result = subprocess.run(['ilspycmd','--disable-updatecheck','-t',target['name'],'-r',str(root/'probe/dll'),str(dll)],capture_output=True,text=True)
    assert result.returncode == 0, result.stderr
    path.write_text(result.stdout)
    counts.append(dict(type=target['name'], assembly=target['assembly'], warnings=result.stdout.count('//IL_'),
                       helpers=len(re.findall(r'Cpp2ILHelpers\.\w+\(', result.stdout)), dll_sha256=sha(dll)))
(root/'reports/counts.json').write_text(json.dumps(counts,indent=2))
text = (root/'logs/test-core-full.log').read_text()
failures = re.findall(r'^失败 (.+?) \(',text,re.M)
assert set(failures) == {f'DecodedFpPairsAddressBothScalarFields({a},{b})' for a in ('False','True') for b in ('False','True')}
tests = {k:int(re.findall(label+r': (\d+)',text)[-1]) for k,label in [('total','总计'),('passed','成功'),('failed','失败')]}
tests['known_failures'] = failures
assert read(root/'reports/startup-failure-test.json')['passed']
source = Path(__file__).parent
tool_test = subprocess.run([sys.executable,'-m','unittest','discover','-s',str(source),'-p','test_evidence.py'],capture_output=True,text=True)
(root/'logs/test.log').write_text(tool_test.stdout+tool_test.stderr)
assert tool_test.returncode == 0, tool_test.stderr
verification = dict(methods=len(methods), export_failures=0, range_probe_passed=True,
    range_start=hex(snippet['start']),range_end=hex(snippet['end']), raw_bytes_verified=True,
    matched_run_id=probe['run_id'],core_sha256=probe['core_sha256'],core_tests=tests,
    tool_tests_passed=True,startup_failure_test_passed=True,
    source_hashes={str(p.relative_to(workspace)):sha(p) for p in source.rglob('*') if p.is_file() and not any(s in ('obj','bin','__pycache__') for s in p.parts)})
(root/'reports/verification.json').write_text(json.dumps(verification,indent=2))
print(json.dumps(counts,indent=2))
