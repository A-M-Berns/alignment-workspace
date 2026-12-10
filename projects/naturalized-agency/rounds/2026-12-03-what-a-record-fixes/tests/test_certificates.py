import unittest
from fractions import Fraction

from src import certificates as cf


class RandomSetForm(unittest.TestCase):
    def test_uniform_set_has_zero_slack_on_every_posit(self):
        n = 5
        u = cf.uniform(n)
        self.assertTrue(cf.is_valid(u, n))
        self.assertEqual(len(cf.tight_posits(u, n)), (1 << n) - 1)
        self.assertEqual(cf.empty_weight(u, n), 1)

    def test_validity_is_the_missing_probability_condition(self):
        n = 4
        cert = cf.scaled(cf.uniform(n), Fraction(2, 3))
        total = 1 << n
        for b in range(1, total):
            missing = 1 - sum(w for s, w in cert.items() if s & b) / total
            self.assertEqual(missing - Fraction(1, 1 << cf.size(b)), Fraction(cf.slack(cert, n, b), total))

    def test_too_heavy_a_certificate_is_rejected(self):
        n = 3
        self.assertFalse(cf.is_valid(cf.scaled(cf.uniform(n), Fraction(9, 8)), n))


class Composition(unittest.TestCase):
    def blocks(self):
        yield cf.uniform(2), 2, cf.scaled(cf.uniform(3), Fraction(1, 2)), 3
        yield cf.scaled(cf.uniform(2), Fraction(3, 4)), 2, cf.uniform(2), 2
        yield cf.pairs_and_transversals(4), 8, cf.uniform(2), 2
        yield {0b01: Fraction(1), 0b11: Fraction(1)}, 2, {0b110: Fraction(2), 0b001: Fraction(1)}, 3

    def test_union_of_valid_certificates_is_valid(self):
        for c1, n1, c2, n2 in self.blocks():
            self.assertTrue(cf.is_valid(c1, n1) and cf.is_valid(c2, n2))
            self.assertTrue(cf.is_valid(cf.union(c1, n1, c2, n2), n1 + n2))

    def test_a_posit_is_tight_exactly_when_each_part_is_tight_or_empty(self):
        for c1, n1, c2, n2 in self.blocks():
            t1 = cf.tight_posits(c1, n1) | {0}
            t2 = cf.tight_posits(c2, n2) | {0}
            u = cf.union(c1, n1, c2, n2)
            expected = {b1 | (b2 << n1) for b1 in t1 for b2 in t2} - {0}
            self.assertEqual(cf.tight_posits(u, n1 + n2), expected)

    def test_missing_probabilities_multiply(self):
        c1, n1, c2, n2 = next(self.blocks())
        u = cf.union(c1, n1, c2, n2)
        miss = lambda c, n, b: 1 - sum(w for s, w in c.items() if s & b) / Fraction(1 << n)
        for b in range(1, 1 << (n1 + n2)):
            b1, b2 = b & ((1 << n1) - 1), b >> n1
            self.assertEqual(miss(u, n1 + n2, b), miss(c1, n1, b1) * miss(c2, n2, b2))


class PairsAndTransversals(unittest.TestCase):
    def test_weights_agree_with_their_first_form(self):
        for K in range(2, 30):
            p, q = cf.pair_weights(K)
            self.assertEqual(p, Fraction(2 ** K * (2 ** (K - 2) - 1), K - 1))
            self.assertEqual(q, (3 * 4 ** (K - 1) - p) / (K * 2 ** (K - 1)))

    def test_valid_with_empty_weight_two_to_the_K(self):
        for K in (4, 5):
            cert = cf.pairs_and_transversals(K)
            self.assertTrue(cf.is_valid(cert, 2 * K))
            self.assertEqual(cf.empty_weight(cert, 2 * K), 1 << K)

    def test_tight_posits_are_the_pairs_and_the_full_transversals(self):
        for K in (4, 5):
            tight = cf.tight_posits(cf.pairs_and_transversals(K), 2 * K)
            types = {cf.posit_type(b, K) for b in tight}
            self.assertEqual(types, {(1, 0, K - 1), (0, K, 0)})
            self.assertEqual(len(tight), K + 2 ** K)

    def test_counting_formula_matches_enumeration(self):
        for K in (4, 5, 6):
            cert = cf.pairs_and_transversals(K)
            total = 4 ** K
            for b in range(1, 1 << (2 * K)):
                a, bb, c = cf.posit_type(b, K)
                missing = total - sum(w for s, w in cert.items() if s & b)
                self.assertEqual(missing, cf.missing_weight(K, a, bb, c))

    def test_formula_gives_validity_and_the_tight_types_up_to_sixty_contexts(self):
        for K in range(4, 61):
            for a in range(K + 1):
                for b in range(K - a + 1):
                    c = K - a - b
                    if a + b == 0:
                        continue
                    gap = cf.missing_weight(K, a, b, c) - cf.required_weight(a, b, c)
                    self.assertGreaterEqual(gap, 0)
                    self.assertEqual(gap == 0, (a, b, c) in {(1, 0, K - 1), (0, K, 0)})

    def test_single_observable_has_the_stated_positive_slack(self):
        for K in range(4, 40):
            M = 1 << K
            gap = cf.missing_weight(K, 0, 1, K - 1) - cf.required_weight(0, 1, K - 1)
            self.assertEqual(gap / Fraction(4 ** K), Fraction(M * (K - 4) + 4, 8 * K * M))

    def test_the_construction_fails_below_four_contexts(self):
        for K, inclusion in ((2, Fraction(9, 16)), (3, Fraction(25, 48))):
            cert = cf.pairs_and_transversals(K)
            self.assertFalse(cf.is_valid(cert, 2 * K))
            self.assertEqual(sum(w for s, w in cert.items() if s & 1) / Fraction(4 ** K), inclusion)

    def test_some_valid_certificate_exists_at_every_size(self):
        for K in (2, 3):
            self.assertTrue(cf.is_valid(cf.uniform(2 * K), 2 * K))
