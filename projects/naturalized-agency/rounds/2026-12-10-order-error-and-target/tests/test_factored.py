import random
import unittest
from fractions import Fraction
from itertools import product

from src.factored import Factored, independent_given, join, refines, trivial
from src.shape import model, set_partitions

GENERIC = {3: [[Fraction(1, 2), Fraction(3, 10), Fraction(1, 5)],
               [Fraction(3, 5), Fraction(3, 10), Fraction(1, 10)],
               [Fraction(7, 10), Fraction(1, 5), Fraction(1, 10)]]}


def lemma_hypotheses(F, X, V, Y):
    pts = F.points
    return (F.orthogonal(X, V) and not trivial(pts, V) and not trivial(pts, X)
            and refines(pts, join(Y, V), X) and refines(pts, join(X, Y), V))


class PaperExample(unittest.TestCase):
    def test_two_independent_bits_are_before_their_sum(self):
        F = Factored([2, 2])
        X, V, Y = (lambda s: s[0]), (lambda s: s[1]), (lambda s: s[0] ^ s[1])
        self.assertTrue(F.orthogonal(X, V))
        self.assertTrue(F.strictly_before(X, Y))
        self.assertTrue(F.strictly_before(V, Y))
        self.assertFalse(F.before(Y, X))


class Histories(unittest.TestCase):
    def test_history_of_a_join_is_the_union(self):
        rng = random.Random(0)
        F = Factored([2, 3, 2])
        for _ in range(40):
            a = {s: rng.randrange(2) for s in F.points}
            b = {s: rng.randrange(3) for s in F.points}
            X, Y = a.__getitem__, b.__getitem__
            self.assertEqual(F.history(join(X, Y)), F.history(X) | F.history(Y))

    def test_a_coarser_partition_has_a_smaller_history(self):
        F, v = model(3)
        self.assertLessEqual(F.history(v["O"]), F.history(join(v["G"], v["N"])))


class OrthogonalityIsIndependence(unittest.TestCase):
    def test_on_the_named_variables_for_a_law_with_no_accidental_independence(self):
        F, v = model(3)
        P = F.probability(GENERIC[3])
        names = ["G", "W", "N", "R", "A", "O"]
        conditions = [("none", lambda s: 0)] + [(n, v[n]) for n in names] + [("R,G", join(v["R"], v["G"]))]
        checked = 0
        for x, y in product(names, names):
            if x >= y:
                continue
            for _, Z in conditions:
                self.assertEqual(F.orthogonal_given(v[x], v[y], Z), independent_given(P, v[x], v[y], Z), (x, y))
                checked += 1
        self.assertEqual(checked, 15 * 8)


class Lemma(unittest.TestCase):
    """If X and V are orthogonal and non-constant, X is a function of (Y, V) and V of (X, Y), then X and V are
    both strictly before Y."""

    def conclusion(self, F, X, V, Y):
        return F.strictly_before(X, Y) and F.strictly_before(V, Y)

    def test_exhaustively_on_two_small_factored_sets(self):
        for sizes in ([2, 2], [2, 3]):
            F = Factored(sizes)
            parts = []
            for blocks in set_partitions(F.points):
                label = {s: i for i, b in enumerate(blocks) for s in b}
                parts.append(label.__getitem__)
            hist = [F.history(X) for X in parts]
            held = 0
            for i, X in enumerate(parts):
                for j, V in enumerate(parts):
                    if not hist[i] or not hist[j] or hist[i] & hist[j]:
                        continue
                    for k, Y in enumerate(parts):
                        if refines(F.points, join(Y, V), X) and refines(F.points, join(X, Y), V):
                            held += 1
                            self.assertTrue(hist[i] < hist[k] and hist[j] < hist[k])
            self.assertGreater(held, 0)

    def test_on_random_instances_in_larger_factored_sets(self):
        rng = random.Random(1)
        held = 0
        for _ in range(60):
            F = Factored([rng.choice([2, 3]) for _ in range(4)])
            cut = rng.randrange(1, 4)
            fx = {t: rng.randrange(3) for t in product(*[range(n) for n in F.sizes[:cut]])}
            fv = {t: rng.randrange(3) for t in product(*[range(n) for n in F.sizes[cut:]])}
            X, V = (lambda s: fx[s[:cut]]), (lambda s: fv[s[cut:]])
            shift = [rng.sample(range(3), 3) for _ in range(3)]
            latin = rng.random() < 0.7
            Y = (lambda s: (X(s) + shift[0][V(s)]) % 3) if latin else (lambda s: shift[X(s)][V(s)] % 2)
            if lemma_hypotheses(F, X, V, Y):
                held += 1
                self.assertTrue(self.conclusion(F, X, V, Y))
        self.assertGreater(held, 15)
