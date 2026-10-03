"""Conservative native-address evidence comparison. No whole-method equivalence claim."""
import argparse
import collections
import json
from pathlib import Path
from semantics import array_field_addresses, compare_layout, managed_candidates


def validate_manifests(probe, ida, count):
    if probe.get('status') != 'complete' or ida.get('status') != 'complete':
        raise ValueError('Incomplete probe or IDA export')
    if not probe.get('run_id') or probe['run_id'] != ida.get('run_id'):
        raise ValueError('Stale IDA export')
    if not probe.get('binary_sha256') or probe['binary_sha256'] != ida.get('input_sha256'):
        raise ValueError('Different native inputs')
    if probe.get('attempted_methods') != count:
        raise ValueError('Missing method results')


def boundary_status(start, end, ida_start, chunks, external_branches, bytes_match):
    if not bytes_match:
        return 'byte_mismatch'
    if start != ida_start:
        return 'entry_mismatch'
    cursor = start
    for a, b in sorted(chunks):
        if a != cursor or b <= a:
            return 'range_mismatch'
        cursor = b
    if end <= start or cursor != end:
        return 'range_mismatch'
    if external_branches:
        return 'external_branch'
    return 'exact'


def compare_call(boundary, isil_target, ctree_targets, native_targets):
    if boundary != 'exact':
        return 'boundary_blocked'
    if not isil_target or len(ctree_targets) != 1 or len(native_targets) != 1:
        return 'unproven'
    if isil_target == ctree_targets[0] == native_targets[0]:
        return 'target_corroborated'
    return 'target_difference_requires_review'


def analyze(root):
    methods = json.loads((root/'probe/methods.json').read_text())
    probe = json.loads((root/'probe/manifest.json').read_text())
    export = json.loads((root/'ida/manifest.json').read_text())
    validate_manifests(probe, export, len(methods))
    output = []
    for method in methods:
        if method.get('error'):
            output.append(dict(method=method, status='probe_error', error=method['error']))
            continue
        ea = method['native_va']
        p = root/'ida'/f'{ea:X}.json'
        if not p.exists():
            output.append(dict(method=method, status='missing_ida'))
            continue
        ida = json.loads(p.read_text())
        if ida.get('run_id') != probe['run_id'] or ida.get('input_sha256') != probe['binary_sha256']:
            raise ValueError(f'Stale or mismatched per-method evidence: {p}')
        if ida.get('error'):
            output.append(dict(method=method, status='ida_error', error=ida['error']))
            continue
        boundary = boundary_status(ea, method['native_end'], ida['entry'], ida['chunks'],
                                   ida['external_branches'], ida['bytes_match'])
        by_address = collections.defaultdict(list)
        for node in ida['nodes']:
            if node['ea'] is not None:
                by_address[node['ea']].append(node)
        asm = {i['ea']: i for i in ida['instructions']}
        sites = []
        synthetic_unresolved = 0
        facts = json.loads((root/'probe/facts'/f"{method['stem']}.json").read_text())
        for fact in facts:
            address = fact['ea']
            if not address:
                synthetic_unresolved += int(bool(fact['unresolved_memory'] or 'Cpp2ILHelpers' in fact['text'] or fact['unknown']))
                continue
            nodes = by_address.get(address, [])
            instruction = asm.get(address, {})
            calls = [n['target'] for n in nodes if n['op'] == 'call' and n.get('target') is not None]
            verdict = None
            if fact.get('call_target'):
                verdict = compare_call(boundary, fact['call_target'], calls, instruction.get('call_targets', []))
            unresolved = fact['unresolved_memory'] or 'Cpp2ILHelpers' in fact['text'] or fact['unknown']
            if unresolved or verdict:
                sites.append(dict(ea=hex(address), isil=fact, native=instruction, ctree=nodes,
                                  verdict=verdict, unresolved=bool(unresolved),
                                  has_ctree_evidence=bool(nodes)))
        semantic_sites = []
        for candidate in array_field_addresses(ida['nodes']):
            managed = managed_candidates(candidate, facts)
            semantic_sites.append(dict(ctree=candidate, managed=managed, verdict=compare_layout(boundary,candidate,managed)))
        output.append(dict(method=method, status=boundary, chunks=ida['chunks'], semantic_sites=semantic_sites,
                           ctree_nodes=len(ida['nodes']), synthetic_unresolved=synthetic_unresolved, sites=sites))
    summary = dict(methods=len(methods), boundary_counts=dict(collections.Counter(m['status'] for m in output)),
                   comparison_unit='individual direct call target; not arguments, side effects or whole-method equivalence',
                   whole_methods_verified=0,
                   semantic_unit='array-field address layout at the same native site or direct-call argument; not array/index identity or whole-method equivalence',
                   semantic_verdicts=dict(collections.Counter(s['verdict'] for m in output for s in m.get('semantic_sites', []))),
                   residual_unit='ISIL instructions with nonzero native address; multiple instructions may share an address',
                   synthetic_unresolved_instructions=sum(m.get('synthetic_unresolved',0) for m in output),
                   call_verdicts=dict(collections.Counter(s['verdict'] for m in output for s in m.get('sites', []) if s['verdict'])),
                   unresolved_sites=sum(s['unresolved'] for m in output for s in m.get('sites', [])),
                   unresolved_sites_with_ctree=sum(s['unresolved'] and s['has_ctree_evidence'] for m in output for s in m.get('sites', [])))
    (root/'reports/evidence.json').write_text(json.dumps(output, ensure_ascii=False, indent=2))
    (root/'reports/summary.json').write_text(json.dumps(summary, ensure_ascii=False, indent=2))
    lines = ['# Ctree 与 ISIL 证据索引', '',
             '调用目标一致只验证这一项事实；不代表参数、内存副作用或整方法已经等价。跨范围分支可能是合法尾调用，当前保守阻止自动确认。', '',
             '| 方法入口 | 类型 / 方法 | 边界状态 | 残留指令数 | 证据 |', '|---|---|---|---:|---|']
    for row in sorted(output, key=lambda m: -sum(s['unresolved'] for s in m.get('sites', []))):
        method = row['method']; address = f"{method['native_va']:X}"
        label = method['type'] + '::' + method['name']
        label = ''.join(c if c.isprintable() else f'\\u{ord(c):04X}' for c in label).replace('|','\\|')
        lines.append(f"| `0x{address}` | {label} | {row['status']} | {sum(s['unresolved'] for s in row.get('sites', []))} | [CTREE/CFG/microcode](../ida/{address}.json) · [伪代码](../ida/{address}.pseudo.c) · [ISIL](../probe/isil/{method['stem']}.txt) |")
    lines += ['', '## 待人工复核的调用目标差异', '']
    for row in output:
        for site in row.get('sites', []):
            if site['verdict'] != 'target_difference_requires_review': continue
            lines += [f"### {site['ea']} / 方法 `{row['method']['stem']}`", '', '```text', site['native'].get('text',''), site['isil']['text']]
            lines += [n['text'] for n in site['ctree'] if n['op']=='call']
            lines += ['```', '']
    lines += ['', '## 数组元素字段取址：结构化布局比较', '',
              '只有函数边界及字节校验通过，才比较数组头、元素步长、累计字段偏移和叶字段宽度。调用参数按原生调用地址、目标和参数位置定位。布局一致不等于已证明数组/索引变量身份或整方法等价。', '',
              '| 方法 | 取址 EA | 调用 EA / 参数 | 状态 | 头 / 步长 / 字段偏移 / 宽度 | 托管字段 |', '|---|---|---|---|---|---|']
    for row in output:
        for site in row.get('semantic_sites', []):
            c=site['ctree']; m=site['managed']
            field='; '.join('.'.join(f['name'] for f in p.get('fields', [])) for p in m)
            lines.append(f"| `{row['method']['stem']}` | `{hex(c['ea']) if c['ea'] is not None else '?'}` | `{hex(c['call_ea']) if c.get('call_ea') is not None else '?'}` / {c.get('argument_slot','?')} | {site['verdict']} | {c['header']} / {c['stride']} / {c['field_offset']} / {c['leaf_size']} | {field} |")
    (root/'reports/INDEX.md').write_text('\n'.join(lines)+'\n')
    print(json.dumps(summary, indent=2))


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('output', type=Path)
    analyze(parser.parse_args().output)
