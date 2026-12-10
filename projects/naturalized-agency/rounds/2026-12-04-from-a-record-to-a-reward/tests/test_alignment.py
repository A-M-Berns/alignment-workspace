import unittest
from fractions import Fraction

from src import alignment as al

SIZES = [(2, 2), (3, 2), (3, 4), (4, 3), (5, 2), (6, 3)]


class ExplicitPoint(unittest.TestCase):
    def test_kernel_is_strictly_positive_and_stochastic(self):
        for n, m in SIZES:
            for row in al.kernel_one(al.weights(n), m):
                self.assertEqual(len(row), m)
                for dist in row:
                    self.assertEqual(sum(dist), 1)
                    self.assertTrue(all(x > 0 for x in dist))

    def test_reduced_matrix_has_zero_row_sums_and_rank_n_minus_one(self):
        for n, m in SIZES:
            A = al.reduced_matrix(al.weights(n), m)
            self.assertTrue(all(sum(r) == 0 for r in A))
            self.assertEqual(al.rank(A), n - 1)

    def test_p_spans_the_left_null_space(self):
        for n, m in SIZES:
            p = al.weights(n)
            A = al.reduced_matrix(p, m)
            for j in range(n):
                self.assertEqual(sum(p[s] * A[s][j] for s in range(n)), 0)

    def test_reduced_matrix_is_eps_times_identity_minus_one_p(self):
        for n, m in SIZES:
            p, eps = al.weights(n), Fraction(1, 2 * n)
            A = al.reduced_matrix(p, m)
            for s in range(n):
                for j in range(n):
                    self.assertEqual(A[s][j], eps * ((1 if s == j else 0) - p[j]))


class WrongMatchings(unittest.TestCase):
    def test_p_dot_target_is_eps_times_mismatch(self):
        for n, m in SIZES:
            p, eps = al.weights(n), Fraction(1, 2 * n)
            v = [Fraction((3 * k * k + 1) % 7, 5) for k in range(n)]
            for rho in al.matchings(n):
                b = al.target(p, v, m, rho)
                self.assertEqual(sum(p[s] * b[s] for s in range(n)), eps * al.mismatch(p, v, rho))

    def test_with_v_equal_to_p_mismatch_is_minus_half_the_squared_displacement(self):
        for n in range(2, 7):
            p = al.weights(n)
            for rho in al.wrong_matchings(n):
                value = al.mismatch(p, p, rho)
                self.assertEqual(value, -sum((p[s] - p[rho[s]]) ** 2 for s in range(n)) / 2)
                self.assertLess(value, 0)

    def test_only_the_identity_is_consistent_when_v_is_p_with_distinct_entries(self):
        for n, m in SIZES[:5]:
            p = al.weights(n)
            self.assertEqual(al.consistent_matchings(p, p, m), [tuple(range(n))])


class Exceptions(unittest.TestCase):
    def test_uniform_p_makes_every_matching_consistent(self):
        n, m = 4, 3
        p = [Fraction(1, n)] * n
        v = [Fraction(k * k, 3) for k in range(n)]
        self.assertEqual(len(al.consistent_matchings(p, v, m)), 24)
        # the difference of d between the two actions is gamma_1 eps (v_s - p . v), not zero
        self.assertTrue(any(x != 0 for x in al.target(p, v, m, tuple(range(n)))))

    def test_two_tied_entries_make_exactly_their_transposition_consistent(self):
        p = [Fraction(1, 8), Fraction(1, 8), Fraction(2, 8), Fraction(4, 8)]
        self.assertEqual(al.consistent_matchings(p, p, 2), [(0, 1, 2, 3), (1, 0, 2, 3)])


class LookupTable(unittest.TestCase):
    def test_any_positive_stochastic_table_is_optimal_for_its_own_log(self):
        q = [[Fraction(1, 2), Fraction(1, 3), Fraction(1, 6)], [Fraction(1, 10), Fraction(7, 10), Fraction(1, 5)]]
        self.assertTrue(al.lookup_table_is_optimal_everywhere(q))

    def test_a_table_that_is_not_stochastic_is_rejected(self):
        self.assertFalse(al.lookup_table_is_optimal_everywhere([[Fraction(1, 2), Fraction(1, 3)]]))
