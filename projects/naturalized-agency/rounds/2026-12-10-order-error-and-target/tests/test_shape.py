import random
import unittest
from fractions import Fraction as Fr

from src.factored import independent_given, join, refines, trivial
from src.shape import blocks_of, common_part, finest_independent, model, nias, table

M = 3
SETTING = [Fr(1, 2), Fr(3, 10), Fr(1, 5)]
WORLD = [Fr(2, 5), Fr(7, 20), Fr(1, 4)]
ERROR = [Fr(4, 5), Fr(3, 20), Fr(1, 20)]
UNIFORM = [Fr(1, 3)] * 3


def one_situation(world=WORLD, error=ERROR):
    F, v = model(M)
    return F, v, F.probability([SETTING, world, error])


class Order(unittest.TestCase):
    def test_histories(self):
        F, v, _ = one_situation()
        expected = {"G": {0}, "W": {1}, "N": {2}, "R": {1, 2}, "A": {0, 1, 2}, "O": {0, 2}}
        for name, h in expected.items():
            self.assertEqual(F.history(v[name]), frozenset(h), name)

    def test_world_before_reading_before_act_and_setting_before_act(self):
        F, v, _ = one_situation()
        self.assertTrue(F.strictly_before(v["W"], v["R"]))
        self.assertTrue(F.strictly_before(v["R"], v["A"]))
        self.assertTrue(F.strictly_before(v["G"], v["A"]))
        self.assertTrue(F.orthogonal(v["G"], v["W"]) and F.orthogonal(v["G"], v["R"]))

    def test_outcome_is_orthogonal_to_the_world_fact(self):
        F, v, P = one_situation()
        self.assertTrue(F.orthogonal(v["O"], v["W"]))
        self.assertTrue(independent_given(P, v["O"], v["W"]))

    def test_reading_screens_the_world_fact_from_the_act(self):
        F, v, P = one_situation()
        self.assertTrue(F.orthogonal_given(v["W"], v["A"], v["R"]))
        self.assertTrue(independent_given(P, v["W"], v["A"], v["R"]))
        self.assertFalse(independent_given(P, v["W"], v["A"], v["G"]))

    def test_the_lemma_applies_to_the_record(self):
        # hypotheses stated on the record: independence in P and functional dependence among the variables
        F, v, P = one_situation()
        pts = [s for s in F.points if P[s] > 0]
        for X, V, Y in (("W", "N", "R"), ("G", "R", "A")):
            self.assertTrue(independent_given(P, v[X], v[V]))
            self.assertFalse(trivial(pts, v[X]) or trivial(pts, v[V]))
            self.assertTrue(refines(pts, join(v[Y], v[V]), v[X]))
            self.assertTrue(refines(pts, join(v[X], v[Y]), v[V]))


class UniformWorldFact(unittest.TestCase):
    def hypotheses(self, P, v, X, V, Y, pts):
        return (independent_given(P, X, V) and refines(pts, join(Y, V), X) and refines(pts, join(X, Y), V))

    def test_the_lemma_would_apply_in_both_directions(self):
        # then no factored set reproduces every independence of the record, and no order follows
        F, v, P = one_situation(world=UNIFORM)
        pts = F.points
        self.assertTrue(self.hypotheses(P, v, v["W"], v["N"], v["R"], pts))
        self.assertTrue(self.hypotheses(P, v, v["R"], v["N"], v["W"], pts))

    def test_it_applies_in_one_direction_when_the_world_fact_is_not_uniform(self):
        F, v, P = one_situation()
        pts = F.points
        self.assertTrue(self.hypotheses(P, v, v["W"], v["N"], v["R"], pts))
        self.assertFalse(self.hypotheses(P, v, v["R"], v["N"], v["W"], pts))


class Setting(unittest.TestCase):
    def setUp(self):
        self.F, self.v = model(M, situations=2)
        self.P = self.F.probability([SETTING, WORLD, ERROR, WORLD, ERROR])

    def classes(self, observables):
        part = common_part(self.P, observables)
        return part, len(set(part.values()))

    def test_common_part_of_the_reading_act_pairs_is_the_setting(self):
        v = self.v
        part, count = self.classes([join(v["R1"], v["A1"]), join(v["R2"], v["A2"])])
        self.assertEqual(count, M)
        self.assertTrue(all((part[s] == part[t]) == (s[0] == t[0]) for s in part for t in part))

    def test_common_part_of_the_full_situations_is_the_setting(self):
        v = self.v
        _, count = self.classes([join(v["W1"], v["R1"], v["A1"]), join(v["W2"], v["R2"], v["A2"])])
        self.assertEqual(count, M)

    def test_world_act_pairs_have_no_common_part(self):
        v = self.v
        _, count = self.classes([join(v["W1"], v["A1"]), join(v["W2"], v["A2"])])
        self.assertEqual(count, 1)

    def test_an_act_with_noise_of_its_own_leaves_no_common_part(self):
        from src.factored import Factored
        F = Factored([M] * 7)  # G, then (W, N, act noise) for each of two situations
        P = F.probability([SETTING] + [WORLD, ERROR, ERROR] * 2)
        pair = lambda k: (lambda s: ((s[1 + 3 * k] + s[2 + 3 * k]) % M, (s[0] - s[1 + 3 * k] - s[2 + 3 * k] + s[3 + 3 * k]) % M))
        part = common_part(P, [pair(0), pair(1)])
        self.assertEqual(len(set(part.values())), 1)

    def test_with_one_situation_the_common_part_is_the_pair_itself(self):
        F, v = model(M)
        P = F.probability([SETTING, WORLD, ERROR])
        part = common_part(P, [join(v["R"], v["A"])])
        self.assertEqual(len(set(part.values())), M * M)

    def test_acts_alone_have_no_common_part(self):
        _, count = self.classes([self.v["A1"], self.v["A2"]])
        self.assertEqual(count, 1)


class Error(unittest.TestCase):
    def test_unique_from_world_fact_and_reading(self):
        F, v, P = one_situation()
        T = table(P, v["W"], v["R"])
        self.assertEqual(finest_independent(T), [blocks_of(T, lambda c: (c[1] - c[0]) % M)])

    def test_unique_from_world_fact_and_act_within_each_setting_and_the_same_variable(self):
        F, v, P = one_situation()
        for g in range(M):
            T = table(P, v["W"], v["A"], given=lambda s: s[0] == g)
            self.assertEqual(finest_independent(T), [blocks_of(T, lambda c: (g - c[0] - c[1]) % M)])

    def test_outcome_from_world_fact_and_act_alone(self):
        # across settings the finest such partition is the outcome W + A = G - N, not the error
        F, v, P = one_situation()
        T = table(P, v["W"], v["A"])
        self.assertEqual(finest_independent(T), [blocks_of(T, lambda c: (c[0] + c[1]) % M)])

    def test_outcome_not_unique_when_the_setting_is_uniform(self):
        F, v = model(M)
        P = F.probability([UNIFORM, WORLD, ERROR])
        T = table(P, v["W"], v["A"])
        found = finest_independent(T)
        self.assertGreater(len(found), 1)
        self.assertIn(blocks_of(T, lambda c: (c[0] + c[1]) % M), found)

    def test_reading_table_that_is_not_a_sum(self):
        rng = random.Random(4)
        perms = [rng.sample(range(M), M) for _ in range(M)]
        T = {(w, perms[w][n]): WORLD[w] * ERROR[n] for w in range(M) for n in range(M)}
        self.assertEqual(finest_independent(T), [blocks_of(T, lambda c: perms[c[0]].index(c[1]))])

    def test_two_errors_equally_likely(self):
        F, v, P = one_situation(error=[Fr(4, 5), Fr(1, 10), Fr(1, 10)])
        T = table(P, v["W"], v["R"])
        found = finest_independent(T)
        self.assertEqual(len(found), 4)
        self.assertIn(blocks_of(T, lambda c: (c[1] - c[0]) % M), found)

    def test_one_error_as_likely_as_the_other_two_together(self):
        F, v, P = one_situation(error=[Fr(1, 2), Fr(3, 10), Fr(1, 5)])
        T = table(P, v["W"], v["R"])
        found = finest_independent(T)
        self.assertGreater(len(found), 1)
        self.assertIn(blocks_of(T, lambda c: (c[1] - c[0]) % M), found)

    def test_no_errors(self):
        F, v, P = one_situation(error=[Fr(1), Fr(0), Fr(0)])
        self.assertEqual(finest_independent(table(P, v["W"], v["R"])), [])

    def test_accuracy_depending_on_the_world_fact(self):
        accuracy = [[Fr(9, 10), Fr(1, 20), Fr(1, 20)], [Fr(4, 5), Fr(3, 20), Fr(1, 20)], [Fr(7, 10), Fr(1, 5), Fr(1, 10)]]
        T = {(w, (w + n) % M): WORLD[w] * accuracy[w][n] for w in range(M) for n in range(M)}
        self.assertEqual(finest_independent(T), [])


class Target(unittest.TestCase):
    def passes(self, world, error, g, U):
        q = [[error[(g - w - a) % M] for a in range(M)] for w in range(M)]
        return nias(world, q, lambda w, a: (g - w - a) % M, U, range(M), range(M))

    def closed_form(self, world, error, c):
        pairs = [(world[w] * error[c], world[(w - d) % M] * error[(c + d) % M]) for w in range(M) for d in range(1, M)]
        return all(x >= y for x, y in pairs) and any(x > y for x, y in pairs)

    def test_only_the_no_error_class_passes_when_the_reading_outweighs_the_prior(self):
        for g in range(M):
            passing = [c for c in range(M) if self.passes(WORLD, ERROR, g, lambda n, c=c: int(n == c))]
            self.assertEqual(passing, [0])
            self.assertFalse(self.passes(WORLD, ERROR, g, lambda n: -int(n == 0)))

    def test_no_class_passes_when_the_prior_outweighs_the_reading(self):
        world, error = [Fr(7, 10), Fr(1, 5), Fr(1, 10)], [Fr(2, 5), Fr(7, 20), Fr(1, 4)]
        for g in range(M):
            self.assertEqual([c for c in range(M) if self.passes(world, error, g, lambda n, c=c: int(n == c))], [])

    def test_agrees_with_the_closed_form(self):
        rng = random.Random(7)

        def law():
            parts = [rng.randrange(1, 12) for _ in range(M)]
            return [Fr(p, sum(parts)) for p in parts]

        counts = {True: 0, False: 0}
        for _ in range(300):
            world, error, g = law(), law(), rng.randrange(M)
            passing = 0
            for c in range(M):
                expected = self.closed_form(world, error, c)
                self.assertEqual(self.passes(world, error, g, lambda n, c=c: int(n == c)), expected)
                counts[expected] += 1
                passing += expected
            if len(set(world)) > 1:
                self.assertLessEqual(passing, 1)
        self.assertGreater(min(counts.values()), 20)
