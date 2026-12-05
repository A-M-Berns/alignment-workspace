import unittest
from fractions import Fraction as F
from itertools import product

from src import belief as bl


def channel(n, error):
    return [[(1 - error) if i == j else error / (n - 1) for j in range(n)] for i in range(n)]


POLICY = [[F(1, 2), F(1, 3), F(1, 6)], [F(1, 10), F(7, 10), F(1, 5)], [F(1, 4), F(1, 4), F(1, 2)]]
STATE = [F(1, 2), F(3, 10), F(1, 5)]


def agent(with_second_reading=True, reading_error=F(1, 10)):
    """State s; reading b (used by the policy); optionally a second reading z (not used)."""
    cb, cz = channel(3, reading_error), channel(3, F(3, 20))
    joint = {}
    for s, b, z, a in product(range(3), repeat=4):
        u = (b, z) if with_second_reading else (b,)
        p = STATE[s] * cb[s][b] * cz[s][z] * POLICY[b][a]
        joint[(s, u, a)] = joint.get((s, u, a), F(0)) + p
    return joint


class Proposition(unittest.TestCase):
    def test_reading_screens_state_from_act(self):
        joint = agent()
        self.assertTrue(bl.independent_given(joint, bl.S, bl.A, bl.state_reading(joint)))
        self.assertTrue(bl.independent_given(joint, bl.S, bl.A, bl.decision_state(joint)))

    def test_recovers_the_register_the_policy_uses(self):
        joint = agent()
        register = {u: u[0] for (_, u, _) in joint}
        self.assertTrue(bl.same_partition(bl.decision_state(joint), register))
        self.assertTrue(bl.same_partition(bl.state_reading(joint), register))

    def test_unchanged_by_a_recorded_variable_the_act_does_not_depend_on(self):
        with_z, without = agent(True), agent(False)
        reading = bl.state_reading(with_z)
        self.assertEqual(bl.number_of_values(reading), bl.number_of_values(bl.state_reading(without)))
        self.assertTrue(all(reading[(b, z)] == reading[(b, 0)] for b in range(3) for z in range(3)))

    def test_constant_exactly_when_the_decision_state_says_nothing_about_the_state(self):
        joint = {}
        for s, b, a in product(range(3), repeat=3):
            joint[(s, (b,), a)] = STATE[s] * F(1, 3) * POLICY[b][a]
        self.assertEqual(bl.number_of_values(bl.decision_state(joint)), 3)
        self.assertEqual(bl.number_of_values(bl.state_reading(joint)), 1)
        self.assertGreater(bl.number_of_values(bl.state_reading(agent())), 1)


class Limits(unittest.TestCase):
    def table(self, p_state, p_act):
        joint = {}
        for (x, n), s, a in product(product((0, 1), repeat=2), (0, 1), (0, 1)):
            ps = p_state[(x, n)] if s else 1 - p_state[(x, n)]
            pa = p_act[(x, n)] if a else 1 - p_act[(x, n)]
            joint[(s, (x, n), a)] = F(1, 4) * ps * pa
        return joint

    def test_the_two_orders_differ(self):
        joint = self.table({(0, 0): F(1, 5), (0, 1): F(1, 5), (1, 0): F(4, 5), (1, 1): F(4, 5)},
                           {(0, 0): F(1, 10), (0, 1): F(3, 10), (1, 0): F(3, 10), (1, 1): F(9, 10)})
        self.assertEqual(bl.number_of_values(bl.state_reading(joint)), 3)
        self.assertEqual(bl.number_of_values(bl.state_first(joint)), 2)

    def test_reading_can_drop_what_the_act_depends_on(self):
        joint = self.table({(0, 0): F(1, 5), (0, 1): F(1, 5), (1, 0): F(4, 5), (1, 1): F(4, 5)},
                           {(0, 0): F(1, 10), (0, 1): F(1, 5), (1, 0): F(3, 5), (1, 1): F(9, 10)})
        self.assertEqual(bl.number_of_values(bl.decision_state(joint)), 4)
        reading = bl.state_reading(joint)
        self.assertEqual(bl.number_of_values(reading), 2)
        self.assertFalse(bl.independent_given(joint, bl.A, lambda k: k[1], reading))

    def test_screening_fails_visibly_when_the_register_is_not_recorded(self):
        cb, readout = channel(3, F(1, 10)), channel(3, F(1, 5))
        joint = {}
        for s, b, r, a in product(range(3), repeat=4):
            key = (s, (r,), a)
            joint[key] = joint.get(key, F(0)) + STATE[s] * cb[s][b] * readout[b][r] * POLICY[b][a]
        self.assertFalse(bl.independent_given(joint, bl.S, bl.A, bl.decision_state(joint)))

    def test_depends_on_how_often_states_occur(self):
        # the most likely state given a reading is the common state for every reading
        rare = [F(98, 100), F(1, 100), F(1, 100)]
        cb = channel(3, F(1, 10))
        for b in range(3):
            self.assertEqual(max(range(3), key=lambda s: rare[s] * cb[s][b]), 0)
