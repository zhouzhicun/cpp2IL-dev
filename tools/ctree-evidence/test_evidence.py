import unittest
from evidence import boundary_status, compare_call, validate_manifests


class EvidenceTests(unittest.TestCase):
    def test_stale_or_incomplete_exports_are_rejected(self):
        probe = dict(status='complete', run_id='new', binary_sha256='abc', attempted_methods=2)
        ida = dict(status='complete', run_id='new', input_sha256='abc')
        validate_manifests(probe, ida, 2)
        for patch in [dict(status='running'), dict(run_id='old'), dict(input_sha256='different')]:
            with self.assertRaises(ValueError):
                validate_manifests(probe, ida | patch, 2)
        with self.assertRaises(ValueError):
            validate_manifests(probe, ida, 1)

    def test_exact_range_passes(self):
        self.assertEqual(boundary_status(100, 120, 100, [[100, 120]], [], True), 'exact')

    def test_tail_outside_expected_range_blocks_verdict(self):
        self.assertEqual(boundary_status(100, 120, 100, [[100, 120], [200, 208]], [], True), 'range_mismatch')

    def test_internal_hole_is_not_exact_coverage(self):
        self.assertEqual(boundary_status(100, 120, 100, [[100, 108], [112, 120]], [], True), 'range_mismatch')

    def test_different_entry_and_unmatched_bytes_block_verdict(self):
        self.assertEqual(boundary_status(100, 120, 96, [[96, 120]], [], True), 'entry_mismatch')
        self.assertEqual(boundary_status(100, 120, 100, [[100, 120]], [], False), 'byte_mismatch')

    def test_outbound_branch_needs_review(self):
        self.assertEqual(boundary_status(100, 120, 100, [[100, 120]], [140], True), 'external_branch')

    def test_call_target_corroboration_is_only_one_fact(self):
        self.assertEqual(compare_call('exact', 400, [400], [400]), 'target_corroborated')

    def test_disagreement_and_missing_proof_never_pass(self):
        self.assertEqual(compare_call('exact', 400, [500], [500]), 'target_difference_requires_review')
        self.assertEqual(compare_call('exact', 400, [], [400]), 'unproven')
        self.assertEqual(compare_call('range_mismatch', 400, [400], [400]), 'boundary_blocked')
        self.assertEqual(compare_call('exact', None, [400], [400]), 'unproven')


if __name__ == '__main__':
    unittest.main()
