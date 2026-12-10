import unittest
from fractions import Fraction

from src import agent as ag
from src import certificates as cf

K = 4
N = 3 * K
CERT = ag.certificate(K)
DESC = ag.description(K)


def rf_part_type(posit):
    """Type of the posit's (report, act) part, as in certificates.posit_type."""
    a = b = c = 0
    for k in range(K):
        r, f = bool(posit & ag.R(k)), bool(posit & ag.F(k))
        if r and f:
            a += 1
        elif r or f:
            b += 1
        else:
            c += 1
    return a, b, c


class Certificate(unittest.TestCase):
    def test_valid_on_every_posit(self):
        self.assertTrue(cf.is_valid(CERT, N))

    def test_tight_exactly_when_the_report_act_part_is_empty_a_pair_or_a_transversal(self):
        allowed = {(0, 0, K), (1, 0, K - 1), (0, K, 0)}
        for b in range(1, 1 << N):
            self.assertEqual(cf.slack(CERT, N, b) == 0, rf_part_type(b) in allowed)

    def test_support_sets_hold_only_world_facts_or_contain_a_report_act_pair(self):
        for s in CERT:
            self.assertTrue(ag.determines_setting(s, K) or not any(s & (ag.R(k) | ag.F(k)) for k in range(K)))


class Description(unittest.TestCase):
    def test_exact_on_every_support_set(self):
        for s in CERT:
            self.assertEqual(ag.coverage(DESC, s), ag.entropy(s, K))

    def test_its_posits_are_tight(self):
        for posit in DESC:
            self.assertEqual(cf.slack(CERT, N, posit), 0)

    def test_lower_bound_equals_its_cost(self):
        bound = ag.ZERO
        for s, w in CERT.items():
            bound = ag.add(bound, ag.times(w, ag.entropy(s, K)))
        total = ag.ZERO
        for posit, weight in DESC.items():
            total = ag.add(total, ag.times(cf.cost(posit, N), weight))
        self.assertEqual(bound, total)

    def test_coverage_is_entropy_given_setting_plus_setting_entropy_when_an_act_is_present(self):
        for s in range(1, 1 << N):
            expected = ag.entropy_given_setting(s, K)
            if ag.has_act(s, K):
                expected = ag.add(expected, ag.HG)
            self.assertEqual(ag.coverage(DESC, s), expected)


class EveryOptimum(unittest.TestCase):
    """The identities the proof of part (ii) reads off sets in the certificate's support."""

    def shared(self, s, t):
        return ag.add(ag.add(ag.entropy(s, K), ag.entropy(t, K)), ag.times(-1, ag.entropy(s | t, K)))

    def test_world_fact_shares_nothing_with_another_context(self):
        for k in range(K):
            for j in range(K):
                if j == k:
                    continue
                pair = ag.R(j) | ag.F(j)
                for s in (ag.E(k), pair, ag.E(k) | pair, ag.E(j), ag.E(k) | ag.E(j)):
                    self.assertIn(s, CERT)
                self.assertEqual(self.shared(ag.E(k), pair), ag.ZERO)
                self.assertEqual(self.shared(ag.E(k), ag.E(j)), ag.ZERO)

    def test_world_fact_shares_its_mutual_information_with_its_own_pair(self):
        mutual = ag.add(ag.add(ag.HE, ag.HR), ag.times(-1, ag.HER))
        for k in range(K):
            pair = ag.R(k) | ag.F(k)
            self.assertIn(ag.E(k) | pair, CERT)
            self.assertEqual(self.shared(ag.E(k), pair), mutual)

    def test_posits_with_a_single_report_or_act_have_slack(self):
        for k in range(K):
            for posit in (ag.R(k), ag.F(k), ag.E(k) | ag.R(k), ag.E(k) | ag.F(k)):
                self.assertGreater(cf.slack(CERT, N, posit), 0)

    def test_pair_and_transversal_weights_follow_from_exactness(self):
        # exactness on {R_k, F_k}: I + m_k + L = H(G) + H(R); on a pair plus a transversal of the
        # others: K I + sum m_j + L = H(G) + K H(R).  With m_k = H(R|E) and L = H(G) both hold,
        # and the K + 1 equations have that as their only solution.
        mutual = ag.add(ag.add(ag.HE, ag.HR), ag.times(-1, ag.HER))
        m = ag.add(ag.HER, ag.times(-1, ag.HE))
        self.assertEqual(ag.add(ag.add(mutual, m), ag.HG), ag.add(ag.HG, ag.HR))
        self.assertEqual(ag.add(ag.times(K, ag.add(mutual, m)), ag.HG), ag.add(ag.HG, ag.times(K, ag.HR)))
        # subtracting the second from the sum of the first K leaves (K - 1) L = (K - 1) H(G)
        self.assertNotEqual(K - 1, 0)


class StructuralFacts(unittest.TestCase):
    """Checked on exact joint laws with two contexts: a biased XOR agent and a three-symbol agent."""

    def laws(self):
        yield ag.joint_law(2, {0: Fraction(1, 5), 1: Fraction(4, 5)},
                           {(0, 0): Fraction(21, 40), (0, 1): Fraction(7, 40), (1, 0): Fraction(3, 40), (1, 1): Fraction(9, 40)})
        yield ag.joint_law(2, {0: Fraction(1, 2), 1: Fraction(1, 3), 2: Fraction(1, 6)},
                           {(0, 0): Fraction(1, 4), (0, 2): Fraction(1, 4), (1, 1): Fraction(3, 10), (1, 0): Fraction(1, 5)},
                           rule=lambda g, r: (g + 2 * r) % 3)

    def test_sets_without_an_act_are_independent_of_the_setting(self):
        for law in self.laws():
            for s in range(1, 1 << 6):
                if not ag.has_act(s, 2):
                    self.assertTrue(ag.independent_of_setting(law, s))

    def test_a_report_with_its_act_fixes_the_setting(self):
        for law in self.laws():
            for k in range(2):
                self.assertTrue(ag.fixes_setting(law, ag.R(k) | ag.F(k)))

    def test_an_act_alone_does_not_fix_the_setting(self):
        for law in self.laws():
            self.assertFalse(ag.fixes_setting(law, ag.F(0)))
            self.assertFalse(ag.independent_of_setting(law, ag.F(0)))
