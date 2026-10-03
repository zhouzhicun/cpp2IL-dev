"""Structural ctree evidence; printed C++ names are display-only, never managed identities."""


def array_field_addresses(nodes):
    by_id = {n['id']: n for n in nodes}
    if len(by_id) != len(nodes):
        return []
    results = []
    for root in nodes:
        if root.get('op') != 'ref':
            continue
        seen = {root['id']}

        def child(parent, role):
            node = by_id.get(parent.get(role))
            if node is None or node.get('parent') != parent['id'] or node['id'] in seen or len(seen) > 32:
                raise ValueError('Missing, cyclic or inconsistent expression edge')
            seen.add(node['id'])
            return node

        try:
            node = child(root, 'x')
            leaf = node
            offset = 0
            fields = 0
            while node.get('op') == 'memref':
                owner = child(node, 'x')
                position, width, available = node.get('member_offset'), node.get('size'), owner.get('size')
                if not all(isinstance(v, int) for v in (position, width, available)) or position < 0 or width <= 0 or position + width > available:
                    raise ValueError('Field outside inline storage')
                offset += position
                fields += 1
                node = owner
            if not fields or node.get('op') != 'idx':
                continue
            stride = node.get('size')
            if not isinstance(stride, int) or stride <= 0 or offset + leaf['size'] > stride:
                continue
            data, index = child(node, 'x'), child(node, 'y')
            if data.get('op') != 'memptr' or index.get('op') != 'var':
                continue
            array = child(data, 'x')
            if array.get('op') != 'var' or not isinstance(data.get('member_offset'), int):
                continue
            if not all(isinstance(n.get('local_id'), int) and n['local_id'] >= 0 for n in (array, index)):
                continue
            result = dict(ea=root.get('ea'), node_id=root['id'], header=data['member_offset'], stride=stride,
                          field_offset=offset, leaf_size=leaf['size'], array_local=array['local_id'],
                          index_local=index['local_id'], native_leaf_type=leaf.get('type'),
                          source_nodes=sorted(seen), text=root.get('text'))
            # Direct call argument only. Do not infer argument roles through arbitrary casts/operators.
            parent = by_id.get(root.get('parent'))
            if parent and parent.get('op') == 'call':
                slots = [i for i, a in enumerate(parent.get('arguments', [])) if a.get('node_id') == root['id']]
                if len(slots) == 1:
                    result.update(call_ea=parent.get('ea'), argument_slot=slots[0], call_target=parent.get('target'))
            results.append(result)
        except (ValueError, KeyError, TypeError):
            continue
    return results


def compare_layout(boundary, candidate, managed):
    if boundary != 'exact':
        return 'boundary_blocked'
    if not managed:
        return 'unresolved_managed_address'
    if len(managed) != 1:
        return 'ambiguous_managed_address'
    keys = ('header', 'stride', 'field_offset', 'leaf_size')
    return 'layout_corroborated' if all(candidate.get(k) == managed[0].get(k) for k in keys) else 'layout_conflict'


def managed_candidates(candidate, facts):
    # Prefer a specific argument at the same direct-call instruction and target. This survives
    # ISIL expression inlining without equating unrelated expressions that happen to share an EA.
    if candidate.get('call_ea') is not None and candidate.get('call_target') is not None:
        return [p for f in facts if f.get('ea') == candidate['call_ea'] and f.get('call_target') == candidate['call_target']
                for p in f.get('managed_address_paths', []) if p.get('argument_slot') == candidate.get('argument_slot')]
    return [p for f in facts if candidate.get('ea') is not None and f.get('ea') == candidate['ea']
            for p in f.get('managed_address_paths', []) if p.get('argument_slot') is None]
