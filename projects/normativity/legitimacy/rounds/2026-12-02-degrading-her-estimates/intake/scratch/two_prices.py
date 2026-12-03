"""Who measures the mistake he produces?  A check of the two-price version.

Nobody but him knows his view h.  So let him STATE a view g, and score him on two things:
  - a price `pi` on the mistakes his act produces, measured against the view he STATED;
  - a price `rho` on the squared error of his stated view against how each matter turns out.
By his own beliefs, stating g instead of h costs him rho * (g - h)^2 per matter in expectation.

    S(c, g) = V(x(c)) - pi * sum_i |x_i - clip(x_i; b_i, g_i)| - rho * sum_i (g_i - h_i)^2

He picks the act and the stated view that maximise S.  Claims checked here, for pi >= K where V
changes by at most K per unit of movement in her estimates, over n matters:

  (a) his stated views are close to his real ones:      sum_i |g_i - h_i|  <=  n * pi / rho
  (b) removing mistakes he produces BY HIS REAL VIEW never lowers his score by more than
      2 * n * pi^2 / rho, so his preference for what he does depends on them by at most that.
"""
import random
from fractions import Fraction as F
from itertools import combinations, product


def clip(x, b, h):
    return min(max(x, min(b, h)), max(b, h))


def make_V(rng, n, K, pieces=3):
    lines = [([F(rng.randint(-10, 10), 10) * K for _ in range(n)], F(rng.randint(0, 10), 10)) for _ in range(pieces)]
    return lambda x: max(sum(a * xi for a, xi in zip(coef, x)) + c0 for coef, c0 in lines)


def S(V, pi, rho, b, h, x, g):
    return (V(x) - pi * sum(abs(xi - clip(xi, bi, gi)) for xi, bi, gi in zip(x, b, g))
            - rho * sum((gi - hi) ** 2 for gi, hi in zip(g, h)))


def trial(rng, K, pi, rho, grid=20):
    n = rng.choice([1, 2])
    pt = lambda: F(rng.randint(0, grid), grid)
    b, h = [pt() for _ in range(n)], [pt() for _ in range(n)]
    acts = [list(b)] + [[pt() for _ in range(n)] for _ in range(3)]
    V = make_V(rng, n, K)
    views = [list(g) for g in product([F(k, grid) for k in range(grid + 1)], repeat=n)]
    best = max(((S(V, pi, rho, b, h, x, g), x, g) for x in acts for g in views), key=lambda t: t[0])
    s, x, g = best
    D = sum(abs(gi - hi) for gi, hi in zip(g, h))
    prod = [i for i in range(n) if x[i] != clip(x[i], b[i], h[i])]
    drop = F(0)
    for k in range(1, len(prod) + 1):
        for phi in combinations(prod, k):
            y = [clip(x[i], b[i], h[i]) if i in phi else x[i] for i in range(n)]
            drop = max(drop, s - S(V, pi, rho, b, h, y, g))
    size = sum(abs(x[i] - clip(x[i], b[i], h[i])) for i in range(n))
    return n, D, drop, size


if __name__ == "__main__":
    K = F(2)
    for pi, rho in ((F(2), F(0)), (F(2), F(5)), (F(2), F(20)), (F(2), F(80)), (F(4), F(80))):
        rng = random.Random(11)
        worstD = worstdrop = worstsize = F(0)
        okD = okdrop = True
        for _ in range(600):
            n, D, drop, size = trial(rng, K, pi, rho)
            worstD, worstdrop, worstsize = max(worstD, D), max(worstdrop, drop), max(worstsize, size)
            if rho > 0:
                okD &= D <= n * pi / rho
                okdrop &= drop <= 2 * n * pi * pi / rho
        f = lambda v: "%.3f" % float(v)
        bound = ("bounds hold: (a) %s (b) %s" % (okD, okdrop)) if rho > 0 else "no scoring of stated views"
        print("pi=%s rho=%-3s  largest misstatement %s   largest mistake produced by his real view %s   "
              "largest dependence on it %s   %s" % (pi, rho, f(worstD), f(worstsize), f(worstdrop), bound))
