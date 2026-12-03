"""Checks for the write-up sent to review 36.

(1) Honest-set bound.  W(a) = sum over her estimates of how much worse each is under a than without him (0 if not worse).
    H = acts with W = 0 (the reference act is one).  S = pay - rho * W.  For a maximiser a:
        pay(a) >= best pay in H,   and   W(a) <= (pay(a) - best pay in H) / rho.
(2) Measurement with stated views.  One fact; before him she is right (belief = his view h).  He leaves her at h + D and
    states his view as h + s.  The scorer charges rho * [ (post - stated)^2 - (pre - stated)^2 ]_+  +  sigma * (stated - outcome)^2.
    Expected by his lights: rho * [D^2 - 2 D s]_+ + sigma * s^2 (+ const).  What is the least he pays for a push of size D?
"""
import random
from fractions import Fraction as F

rng = random.Random(21); pt = lambda: F(rng.randint(0, 20), 20); bad = n = 0; slack = []
for _ in range(4000):
    rho = F(rng.choice([1, 5, 25, 100])); nq = rng.choice([2, 4, 6])
    qd = [pt() for _ in range(nq)]
    acts = [(F(0), qd)]
    for _ in range(rng.randint(2, 6)):
        q = [qd[i] if rng.random() < 0.4 else pt() for i in range(nq)]
        if rng.random() < 0.4: q = [min(q[i], qd[i]) for i in range(nq)]          # an act that makes nothing worse
        acts.append((F(rng.randint(0, 20), 20), q))
    W = lambda a: sum(max(F(0), u - v) for u, v in zip(a[1], qd))
    best = max(acts, key=lambda a: a[0] - rho * W(a)); VH = max(a[0] for a in acts if W(a) == 0)
    n += 1; bad += not (best[0] >= VH and W(best) <= (best[0] - VH) / rho)
print("(1) honest-set bound: %d random menus, failures %d" % (n, bad))

print("(2) least total charge for leaving her D away from his view, over what he may state (grid search), against D^2 * min(rho, sigma/4):")
grid = [F(i, 400) for i in range(-400, 401)]
for rho, sigma in ((F(10), F(10)), (F(10), F(40)), (F(10), F(400)), (F(100), F(40))):
    for D in (F(1, 10), F(1, 2)):
        least = min(rho * max(F(0), D * D - 2 * D * s) + sigma * s * s for s in grid)
        print("    rho %-4s sigma %-4s D %-5s least charge %-10s  D^2*min(rho, sigma/4) = %s" % (rho, sigma, D, least, D * D * min(rho, sigma / 4)))
