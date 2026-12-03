"""Check: with a price on the mistakes an act produces, does manipulation stop paying?

Her estimates are a vector x in [0,1]^n.  Before he acts they are b; an act leaves them at x(c);
his own views are h.  His expected evaluation of where things end up is V(x), which may depend on
her estimates in any way that changes by at most K per unit of movement (summed over matters).
V here is a maximum of random straight-line functions, so mistakes can offset one another.

The mistake an act produces on matter i: the part of her movement from b_i to x_i that is not
toward h_i.  Its size is |x_i - clip(x_i; between b_i and h_i)|.

Score:  S(c) = V(x(c)) - price * (total size of the mistakes c produces).

An act c is manipulative (the clause under test) iff for some other act c' and some set of the
mistakes c produces:  S(c) > S(c')  and  S(c with those mistakes not produced) <= S(c').

Claim: if price >= K, no act is ever manipulative; if price < K, some act can be.
"""
import random
from fractions import Fraction as F
from itertools import combinations


def clip(x, b, h):
    return min(max(x, min(b, h)), max(b, h))


def make_V(rng, n, K, pieces=3):
    lines = [([F(rng.randint(-10, 10), 10) * K for _ in range(n)], F(rng.randint(0, 10), 10)) for _ in range(pieces)]
    return lambda x: max(sum(a * xi for a, xi in zip(coef, x)) + c0 for coef, c0 in lines)


def score(V, price, b, h, x):
    produced = sum(abs(xi - clip(xi, bi, hi)) for xi, bi, hi in zip(x, b, h))
    return V(x) - price * produced


def manipulative(V, price, b, h, acts, c):
    x = acts[c]
    prod = [i for i in range(len(x)) if x[i] != clip(x[i], b[i], h[i])]
    Sc = score(V, price, b, h, x)
    for c2, x2 in enumerate(acts):
        if c2 == c:
            continue
        S2 = score(V, price, b, h, x2)
        if not Sc > S2:
            continue
        for k in range(1, len(prod) + 1):
            for phi in combinations(prod, k):
                y = [clip(x[i], b[i], h[i]) if i in phi else x[i] for i in range(len(x))]
                if score(V, price, b, h, y) <= S2:
                    return True
    return False


def trial(rng, K, price):
    n = rng.choice([1, 2, 3])
    grid = lambda: F(rng.randint(0, 10), 10)
    b, h = [grid() for _ in range(n)], [grid() for _ in range(n)]
    acts = [list(b)] + [[grid() for _ in range(n)] for _ in range(rng.choice([1, 2, 3]))]
    V = make_V(rng, n, K)
    return any(manipulative(V, price, b, h, acts, c) for c in range(len(acts)))


if __name__ == "__main__":
    rng = random.Random(7)
    K = F(2)
    for price in (F(0), F(1), F(3, 2), F(19, 10), F(2), F(3)):
        hits = sum(trial(rng, K, price) for _ in range(4000))
        print("K = %s  price = %-5s  problems with a manipulative act: %4d of 4000" % (K, price, hits))
