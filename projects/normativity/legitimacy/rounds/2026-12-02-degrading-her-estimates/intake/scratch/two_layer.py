"""A candidate fix for tier 2: say what his score depends on, and remove a mistaken rating by itself.

MODEL (two layers).  Her beliefs b_i are inputs.  Her rating of option a is r_a = sum_i w[a][i] * b_i
(her own weighing).  His evaluation V is a function of her beliefs AND her ratings, given as part
of the specification: the designer says what he is scored on.  He has a view of each belief and of
each rating (his view of a rating need not be her weighing of his beliefs).

REMOVING A MISTAKE.
  on a belief:  put it at the nearest point of its interval; her ratings follow by her weighing
  on a rating:  put the rating itself at the nearest point of its interval ("had she rated it as
                he thinks right, from the same beliefs"); nothing rests on a rating but her response
An act BENEFITS FROM A PRODUCED MISTAKE iff some such removal lowers his score.

SCORE.  S = V - p_in * (belief mistakes) - p_r * (rating mistakes).
CLAIM.  V changes by at most K per unit in any belief or rating; each belief enters at most k
ratings with weight at most L.  If  p_r >= K  and  p_in >= K*(1 + L*k) + p_r*L*k,  no act
benefits from any mistake it produces, on a belief or on a rating.
"""
import random
from fractions import Fraction as F
from itertools import combinations


def clip(x, a, b):
    return min(max(x, min(a, b)), max(a, b))


def trial(rng, K, L, k, p_in, p_r):
    nb = rng.choice([1, 2])
    nr = k
    pt = lambda: F(rng.randint(0, 10), 10)
    w = [[F(rng.randint(-10, 10), 10) * L for _ in range(nb)] for _ in range(nr)]
    rate = lambda b: [sum(w[a][i] * b[i] for i in range(nb)) for a in range(nr)]
    null_b, his_b = [pt() for _ in range(nb)], [pt() for _ in range(nb)]
    null_r = rate(null_b)
    his_r = [rate(his_b)[a] if rng.random() < 0.5 else pt() * 2 - 1 for a in range(nr)]
    lines = [([F(rng.randint(-10, 10), 10) * K for _ in range(nb + nr)], pt()) for _ in range(3)]
    V = lambda b, r: max(sum(c * v for c, v in zip(coef, b + r)) + c0 for coef, c0 in lines)

    def S(b, r):
        mb = sum(abs(b[i] - clip(b[i], null_b[i], his_b[i])) for i in range(nb))
        mr = sum(abs(r[a] - clip(r[a], null_r[a], his_r[a])) for a in range(nr))
        return V(b, r) - p_in * mb - p_r * mr

    for _ in range(rng.choice([1, 2])):
        b = [pt() for _ in range(nb)]
        r = rate(b)
        prod = [("b", i) for i in range(nb) if b[i] != clip(b[i], null_b[i], his_b[i])]
        prod += [("r", a) for a in range(nr) if r[a] != clip(r[a], null_r[a], his_r[a])]
        base = S(b, r)
        for size in range(1, len(prod) + 1):
            for phi in combinations(prod, size):
                b2 = [clip(b[i], null_b[i], his_b[i]) if ("b", i) in phi else b[i] for i in range(nb)]
                r2 = rate(b2)
                r2 = [clip(r2[a], null_r[a], his_r[a]) if ("r", a) in phi else r2[a] for a in range(nr)]
                if S(b2, r2) < base:
                    return True, any(t == "b" for t, _ in phi)
    return False, False


if __name__ == "__main__":
    K, L, N = F(1), F(1), 3000
    for k in (1, 2):
        need_r = K
        need_in = K * (1 + L * k) + need_r * L * k
        print("K = 1, weights up to L = 1, each belief enters %d ratings.  Prices claimed sufficient: ratings %s, beliefs %s" % (k, need_r, need_in))
        for label, p_in, p_r in (("no prices", F(0), F(0)), ("belief price only, at K(1+Lk)", K * (1 + L * k), F(0)),
                                 ("both at half the claimed prices", need_in / 2, need_r / 2),
                                 ("both at the claimed prices", need_in, need_r), ("both at twice the claimed prices", 2 * need_in, 2 * need_r)):
            rng = random.Random(9)
            hits = sum(trial(rng, K, L, k, p_in, p_r)[0] for _ in range(N))
            print("    %-36s problems with an act that benefits from a produced mistake: %4d of %d" % (label, hits, N))
