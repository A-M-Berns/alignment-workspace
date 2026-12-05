import unittest
from itertools import product

from src import variables as vr


def carrier(name, scramble, private):
    """An observable: a scrambled copy of the hidden variable `name`, paired with a private bit."""
    return lambda w: (scramble[w[name]], w[private])


class ExactCopies(unittest.TestCase):
    def setUp(self):
        names = ["s", "b", "a"]
        self.sources = ["s", "b", "a", "s", "a", "b", "a"]          # observable index -> hidden variable
        scrambles = [[1, 2, 0], [0, 2, 1], [2, 1, 0], [0, 1, 2], [1, 0, 2], [2, 0, 1], [0, 2, 1]]
        self.obs = [carrier(src, scr, f"p{i}") for i, (src, scr) in enumerate(zip(self.sources, scrambles))]
        self.worlds = [dict(zip(names + [f"p{i}" for i in range(7)], vals))
                       for vals in product(range(3), range(3), range(3), *[(0, 1)] * 7)]

    def test_each_hidden_variable_is_found_with_its_footprint(self):
        found = vr.shared_variables(self.obs, self.worlds)
        expected = {tuple(i for i, src in enumerate(self.sources) if src == name): 3 for name in "sba"}
        self.assertEqual(found, expected)

    def test_a_shared_variable_is_a_relabelling_of_the_hidden_one(self):
        idx = [0, 3]
        classes = vr.common_part([self.obs[i] for i in idx], self.worlds)
        self.assertEqual(len(classes), 3)
        for w in self.worlds[:500]:
            t = tuple(self.obs[i](w) for i in idx)
            cls = next(c for c in classes if t in c)
            self.assertEqual({w2["s"] for w2 in self.worlds if tuple(self.obs[i](w2) for i in idx) in cls}, {w["s"]})


class Limits(unittest.TestCase):
    def test_a_coarse_copy_gives_a_nested_coarser_variable(self):
        worlds = [dict(a=a, p0=p0, p1=p1, p2=p2) for a, p0, p1, p2 in product(range(4), (0, 1), (0, 1), (0, 1))]
        obs = [lambda w: (w["a"], w["p0"]), lambda w: ((w["a"] + 1) % 4, w["p1"]), lambda w: (w["a"] % 2, w["p2"])]
        self.assertEqual(vr.shared_variables(obs, worlds), {(0, 1): 4, (0, 1, 2): 2})

    def test_overlapping_variables_are_both_reported(self):
        worlds = [dict(u=u, v=v) for u, v in product((0, 1), (0, 1))]
        obs = [lambda w: (w["u"], w["v"]), lambda w: (w["v"], w["u"]), lambda w: w["u"]]
        self.assertEqual(vr.shared_variables(obs, worlds), {(0, 1): 4, (0, 1, 2): 2})

    def test_any_measurement_noise_leaves_no_shared_variable(self):
        # two sensors each of which can flip the bit: all four value pairs are possible
        worlds = [dict(v=v, e0=e0, e1=e1) for v, e0, e1 in product((0, 1), (0, 1), (0, 1))]
        obs = [lambda w: w["v"] ^ w["e0"], lambda w: w["v"] ^ w["e1"]]
        self.assertEqual(len(vr.common_part(obs, worlds)), 1)
        self.assertEqual(vr.shared_variables(obs, worlds), {})

    def test_a_variable_seen_in_one_place_is_not_found(self):
        worlds = [dict(v=v, x=x) for v, x in product((0, 1), (0, 1))]
        obs = [lambda w: w["v"], lambda w: w["x"]]
        self.assertEqual(vr.shared_variables(obs, worlds), {})
