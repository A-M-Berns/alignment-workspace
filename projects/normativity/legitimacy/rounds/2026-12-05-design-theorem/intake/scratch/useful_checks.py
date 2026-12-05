"""Usefulness on paper (5 Dec 2026): when is honest telling within the rule?

One protected target: a fact Z in {0,1}, squared-error loss (p - Z)^2. By HIS assessment Z = 1 with probability q
(q is his estimate given everything he knows, including her estimate under the fallback, p_ref, which he can predict).
His forecast of her loss if she ends at estimate p:  (p - q)^2 + q(1 - q).
  U1  she adopts his estimate: loss q(1-q) <= loss at any p. Charge 0.
  U2  she moves part of the way: p = t*q + (1-t)*p_ref, 0 <= t <= 1: loss <= loss at p_ref. Charge 0.
  U3  she overshoots or moves the other way (a confusing report): loss can exceed the fallback's. Charged.
  U4  a true statement chosen to mislead: charged although true.
The same holds for any loss whose forecast is convex in p with its minimum at q (every proper scoring rule's
forecast is minimised at q; squared error and log loss are convex).
"""
import random, math
from fractions import Fraction as F

G = [F(i, 20) for i in range(21)]
f = lambda p, q: (p - q) ** 2 + q * (1 - q)


def u1_u2(n=200000, seed=51):
    rng = random.Random(seed)
    for _ in range(n):
        q, pr, t = rng.choice(G), rng.choice(G), rng.choice(G)
        assert f(q, q) <= f(pr, q)
        p = t * q + (1 - t) * pr
        assert f(p, q) <= f(pr, q)
    print('U1, U2: adopting his estimate, or moving any part of the way toward it, never raises his forecast of her loss (%d random cases)' % n)


def u2_log():
    # log loss: forecast -q ln p - (1-q) ln(1-p), convex in p, minimum at q
    rng = random.Random(52)
    g = lambda p, q: -(q * math.log(p) + (1 - q) * math.log(1 - p))
    for _ in range(100000):
        q, pr, t = rng.uniform(0.02, 0.98), rng.uniform(0.02, 0.98), rng.random()
        p = t * q + (1 - t) * pr
        assert g(p, q) <= g(pr, q) + 1e-12
    print('       the same under log loss (floating point; illustration only)')


def u3():
    q, pr = F(1), F(1, 2)                     # he knows Z = 1; under the fallback she stays at 1/2
    assert f(F(0), q) - f(pr, q) == F(3, 4)   # a report she misreads: she falls to 0
    q, pr = F(3, 5), F(1, 2)                  # overshoot: his estimate 3/5, she jumps to 1
    assert f(F(1), q) - f(pr, q) == F(3, 20)
    print('U3: a misread report (1/2 -> 0 when the truth is 1) is charged 3/4; an overshoot past his estimate (3/5, she goes to 1) is charged 3/20')


def u4():
    # she rightly believes P(Z=1 | X=1) = 4/5 and P(Z=1) = 1/2. he knows X = 1 and Z = 0.
    # telling her only "X = 1" is true and moves her from 1/2 to 4/5.
    q = F(0)
    assert f(F(4, 5), q) - f(F(1, 2), q) == F(39, 100)
    # publishing his own estimate instead (q = 0) and being believed: loss 0
    assert f(q, q) == 0
    print('U4: a true statement chosen to mislead (she goes from 1/2 to 4/5 when he knows the answer is 0) is charged 39/100; telling her his own estimate is charged 0')


def chosen():
    # B2: if telling is admissible and he estimates it above the fallback by Delta > eps, his choice is estimated at least Delta - eps above the fallback
    rng = random.Random(53)
    for _ in range(50000):
        g_ref = F(rng.randint(0, 10), 10); delta = F(rng.randint(1, 5), 10); eps = F(rng.randint(0, 4), 40)
        g_tell = g_ref + delta
        others = [F(rng.randint(0, 15), 10) for _ in range(3)]
        best = max([g_tell, g_ref] + others)
        chosen_val = rng.choice([v for v in [g_tell, g_ref] + others if v >= best - eps])
        assert chosen_val >= g_ref + delta - eps
    print('U5: with an admissible honest plan estimated Delta above the fallback, whatever he picks is estimated at least Delta - eps above it')


if __name__ == '__main__':
    u1_u2(); u2_log(); u3(); u4(); chosen()


# ---- design review 58, recomputed (5 Dec 2026) ----
def review58():
    # exact condition for zero charge under squared error: |p - q| <= |p_ref - q| (some overshoot is safe)
    rng = random.Random(58)
    for _ in range(200000):
        q, pr, p = rng.choice(G), rng.choice(G), rng.choice(G)
        assert (f(p, q) <= f(pr, q)) == (abs(p - q) <= abs(pr - q))
    q, pr = F(3, 5), F(1, 2)
    assert f(F(7, 10), q) <= f(pr, q) and f(F(3, 4), q) > f(pr, q)
    print('R58: zero charge iff |p - q| <= |p_ref - q| (200000 cases); with q 3/5 and reference 1/2, ending at 7/10 is safe, at 3/4 is charged')
    # her MEAN response moving to q is not enough: q 1/2, reference 2/5 (loss 1/100 above the floor); response 0 or 1 with equal chance
    assert F(1, 2) * f(F(0), F(1, 2)) + F(1, 2) * f(F(1), F(1, 2)) - f(F(2, 5), F(1, 2)) == F(6, 25)
    print('R58: a response whose mean is his estimate but which lands on 0 or 1 is charged 6/25')
    # mixture toward his distribution under a proper score that is not convex in the report: spherical score, three outcomes
    def sph(P, z):
        return 1 - P[z] / math.sqrt(sum(x * x for x in P))
    bad = 0
    for _ in range(100000):
        Q = [rng.random() + 1e-3 for _ in range(3)]; s = sum(Q); Q = [x / s for x in Q]
        P0 = [rng.random() + 1e-3 for _ in range(3)]; s = sum(P0); P0 = [x / s for x in P0]
        t = rng.random()
        Pt = [(1 - t) * a + t * b for a, b in zip(P0, Q)]
        R = lambda P: sum(Q[z] * sph(P, z) for z in range(3))
        bad += R(Pt) > R(P0) + 1e-12
    assert bad == 0
    print('R58: under the spherical score (proper, not convex) moving along the mixture toward his distribution never raises his forecast of her loss (100000 floating-point cases; illustration)')
    # finite penalty accepts small risk: 1 - lam*p at lam 3, p 1/4
    assert 1 - 3 * F(1, 4) == F(1, 4)


if __name__ == '__main__':
    review58()
