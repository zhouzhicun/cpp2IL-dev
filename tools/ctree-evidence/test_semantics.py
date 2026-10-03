import copy
import unittest
from semantics import array_field_addresses, compare_layout, managed_candidates


def tree():
    return [
        dict(id=1,parent=None,op='ref',ea=0x1018,x=2,text='&items[index].value'),
        dict(id=2,parent=1,op='memref',x=3,member_offset=8,size=8,type='int64_t'),
        dict(id=3,parent=2,op='memref',x=4,member_offset=0,size=24),
        dict(id=4,parent=3,op='idx',x=5,y=7,size=24),
        dict(id=5,parent=4,op='memptr',x=6,member_offset=32),
        dict(id=6,parent=5,op='var',local_id=3,text='items'),
        dict(id=7,parent=4,op='var',local_id=4,text='index')]


class SemanticTests(unittest.TestCase):
    def test_call_argument_identity_survives_inlining_but_not_target_or_slot_changes(self):
        candidate=dict(ea=0x1018,call_ea=0x1020,call_target=0x2000,argument_slot=1)
        path=dict(argument_slot=1,field_offset=8)
        facts=[dict(ea=0x1020,call_target=0x2000,managed_address_paths=[path])]
        self.assertEqual(managed_candidates(candidate,facts),[path])
        for changed in [dict(call_ea=0x1024),dict(call_target=0x2004),dict(argument_slot=0)]:
            self.assertEqual(managed_candidates(candidate|changed,facts),[])

    def test_extracts_structural_path_without_parsing_printed_names(self):
        nodes=tree()
        for n in nodes: n['text']='untrusted display'
        result=array_field_addresses(nodes)
        self.assertEqual(len(result),1)
        self.assertEqual((result[0]['header'],result[0]['stride'],result[0]['field_offset'],result[0]['leaf_size']),(32,24,8,8))
        self.assertEqual((result[0]['array_local'],result[0]['index_local']),(3,4))

    def test_reference_load_is_not_an_inline_field_path(self):
        nodes=tree(); nodes[1]['op']='memptr'
        self.assertEqual(array_field_addresses(nodes),[])

    def test_missing_duplicate_cyclic_and_reparented_nodes_are_rejected(self):
        for mode in ['missing','duplicate','cycle','parent','padding','cast']:
            with self.subTest(mode=mode):
                nodes=copy.deepcopy(tree())
                if mode=='missing': nodes.pop(2)
                if mode=='duplicate': nodes.append(dict(nodes[2]))
                if mode=='cycle': nodes[2]['x']=2
                if mode=='parent': nodes[2]['parent']=77
                if mode=='padding': nodes[1]['member_offset']=20
                if mode=='cast': nodes[2]['op']='cast'
                self.assertEqual(array_field_addresses(nodes),[])

    def test_layout_agreement_does_not_claim_index_or_whole_method_equivalence(self):
        candidate=array_field_addresses(tree())[0]
        managed=dict(header=32,stride=24,field_offset=8,leaf_size=8)
        self.assertEqual(compare_layout('exact',candidate,[managed]),'layout_corroborated')
        self.assertEqual(compare_layout('range_mismatch',candidate,[managed]),'boundary_blocked')
        self.assertEqual(compare_layout('exact',candidate,[]),'unresolved_managed_address')
        self.assertEqual(compare_layout('exact',candidate,[managed,managed]),'ambiguous_managed_address')
        self.assertEqual(compare_layout('exact',candidate,[managed|dict(stride=16)]),'layout_conflict')


if __name__=='__main__': unittest.main()
