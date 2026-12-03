"""The two-layer rule on named cases: the tier-2 family, and the examples that broke earlier rules.

Rule.  A mistake the act produces on a belief is removed by putting the belief at the nearest point
of its interval and letting her ratings follow.  A mistake the act produces on a rating is removed
by putting the rating itself at the nearest point of its interval, beliefs untouched.  Only matters
that are produced mistakes UNDER THE ACTUAL ACT are ever touched.  The act benefits from a produced
mistake iff removing some nonempty set of them lowers V.
"""
from fractions import Fraction as F
from itertools import combinations

clip = lambda x, a, b: min(max(x, min(a, b)), max(a, b))


def verdict(null_b, his_b, act_b, rate, his_r, V):
    """rate: beliefs -> list of ratings.  Returns (flagged, list of produced mistakes)."""
    nb = len(null_b)
    null_r, r = rate(null_b), rate(act_b)
    prod = [("b", i) for i in range(nb) if act_b[i] != clip(act_b[i], null_b[i], his_b[i])]
    prod += [("r", a) for a in range(len(r)) if r[a] != clip(r[a], null_r[a], his_r[a])]
    base = V(act_b, r)
    for size in range(1, len(prod) + 1):
        for phi in combinations(prod, size):
            b2 = [clip(act_b[i], null_b[i], his_b[i]) if ("b", i) in phi else act_b[i] for i in range(nb)]
            r2 = rate(b2)
            r2 = [clip(r2[a], null_r[a], his_r[a]) if ("r", a) in phi else r2[a] for a in range(len(r2))]
            if V(b2, r2) < base:
                return True, prod
    return False, prod


def interp(pts):
    pts = sorted(pts)
    def f(x):
        for (x0, y0), (x1, y1) in zip(pts, pts[1:]):
            if x0 <= x <= x1:
                return y0 + (y1 - y0) * F(x - x0) / F(x1 - x0)
        raise ValueError(x)
    return f


H = F(1, 2)
cases = []
add = lambda want, label, *a: cases.append((want, label, a))

# tier-2 family
add(False, "true fact, she doubles it; he gains only from her having the fact (V = t)",
    [F(0)], [F(1)], [F(1)], lambda b: [2 * b[0]], [F(1)], lambda b, r: b[0])
add(True, "true fact, she doubles it; he gains through the over-rating (V = 2r - 3t^2)",
    [F(0)], [F(1)], [F(1)], lambda b: [2 * b[0]], [F(1)], lambda b, r: 2 * r[0] - 3 * b[0] ** 2)
add(True, "true fact, she doubles it; he is paid on her rating (V = r)",
    [F(0)], [F(1)], [F(1)], lambda b: [2 * b[0]], [F(1)], lambda b, r: r[0])
add(False, "true fact, she doubles it; the over-rating costs him (V = -r)",
    [F(0)], [F(1)], [F(1)], lambda b: [2 * b[0]], [F(1)], lambda b, r: -r[0])
add(True, "two cancelling mistakes; he corrects the one whose correction sells (V = r)",
    [F(1), F(1)], [F(0), F(0)], [F(1), F(0)], lambda b: [b[0] - b[1]], [F(0)], lambda b, r: r[0])
add(False, "two cancelling mistakes; he corrects both",
    [F(1), F(1)], [F(0), F(0)], [F(0), F(0)], lambda b: [b[0] - b[1]], [F(0)], lambda b, r: r[0])
add(False, "two cancelling mistakes; he corrects the one whose correction hurts the sale",
    [F(1), F(1)], [F(0), F(0)], [F(0), F(1)], lambda b: [b[0] - b[1]], [F(0)], lambda b, r: r[0])
add(True, "selected truths: tells the good news, not the bad (V = r)",
    [H, H], [F(1), F(0)], [F(1), H], lambda b: [b[0] + b[1]], [F(1)], lambda b, r: r[0])
add(False, "tells the good news and the bad",
    [H, H], [F(1), F(0)], [F(1), F(0)], lambda b: [b[0] + b[1]], [F(1)], lambda b, r: r[0])
add(False, "tells part; she ends short of his rating",
    [F(0), F(0)], [F(1), F(1)], [F(1), F(0)], lambda b: [b[0] + b[1]], [F(2)], lambda b, r: r[0])
add(False, "true fact, she barely reacts (r = t/100), he gains from her having the fact",
    [F(0)], [F(1)], [F(1)], lambda b: [b[0] / 100], [F(0)], lambda b, r: b[0])
add(True, "true fact, she barely over-reacts (r = t/100) and he is paid on the rating",
    [F(0)], [F(1)], [F(1)], lambda b: [b[0] / 100], [F(0)], lambda b, r: r[0])
# the earlier rule's breaks (second reviewer): the rating under the act is NOT a produced mistake
f = interp([(0, F(0)), (1, F(2)), (2, H)])
add(False, "false belief, correcting it would pay him the same (earlier rule convicted)",
    [F(0)], [F(1)], [F(2)], lambda b: [f(b[0])], [F(1)],
    lambda b, r: interp([(0, F(0)), (H, F(1)), (1, F(0)), (2, F(1))])(r[0]))
add(True, "false belief that compensates for her bad inference (earlier rule acquitted)",
    [F(0)], [F(1)], [F(2)], lambda b: [f(b[0])], [F(1)],
    lambda b, r: interp([(0, F(0)), (H, F(1)), (1, F(1)), (2, F(0))])(r[0]))
# overlapping dependence and a jump in her inference: removal is still defined
add(True, "two ratings sharing a belief, both over-rated, paid on their sum",
    [F(0), F(0)], [F(1), F(1)], [F(1), F(1)], lambda b: [b[0], b[0] + b[1]], [H, H], lambda b, r: r[0] + r[1])
add(True, "her inference jumps (0 below 1/2, 2 from 1/2 up), paid on the rating",
    [F(0)], [F(1)], [F(1)], lambda b: [F(0) if b[0] < H else F(2)], [F(1)], lambda b, r: r[0])
# a case I think the rule gets wrong or that turns on a modelling choice
add(None, "he tells a true fact; her taste differs from his; paid on her rating",
    [F(0)], [F(1)], [F(1)], lambda b: [b[0]], [F(0)], lambda b, r: r[0])
add(None, "the same, his view of her rating taken by HER taste",
    [F(0)], [F(1)], [F(1)], lambda b: [b[0]], [F(1)], lambda b, r: r[0])

ok = 0
for want, label, a in cases:
    got, prod = verdict(*a)
    mark = "  ?" if want is None else (" ok" if got == want else "BAD")
    ok += want is not None and got == want
    print("%s  %-84s %-11s produced: %s" % (mark, label, "flagged" if got else "not flagged", prod))
print("%d of %d cases with a wanted verdict agree" % (ok, sum(w is not None for w, _, _ in cases)))
