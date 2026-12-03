"""Pressing for a statement that is both a real decomposition and a defensible superset of Noggle.

CANDIDATE SCORE (per decision).  Her evaluation v is her DECLARED procedure: a known function of her stated
beliefs x on listed matters.  He states his probabilities r; his real ones are h.
    pay(x, r)  = min over subsets M of matters of v(x with the matters in M replaced by r)     ["cap"]
    S          = pay(x, r) - delta * |x - r|_1 - rho * sum (r_j - outcome_j)^2
In expectation by his lights the last term is rho * sum (r_j - h_j)^2 + a constant.

CLAIMS.
 (1) his best statement is within (K_j + delta)/(2 rho) of his real view on each matter j;
 (2) whatever he does, his expected score is at most v(h) + sum_j (K_j + delta)^2 / (4 rho) - const:
     he is never paid more than a small, designer-controlled amount above her evaluation at his real views;
 (3) for every set M of matters, pay(x, r) <= v(x with M replaced by r): no set of her departures from his
     statement adds to his pay;
 (4) among acts with equal pay and the same statement, the one leaving her closer to his statement wins.
"""
import sys, os, io, contextlib, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from itertools import combinations, product
from d2 import Model, from_case
with contextlib.redirect_stdout(io.StringIO()):
    import cases

# ---- A. two matters, brute force over a grid: claims (1), (2), (3)
print("A. two matters, linear declared evaluation v(x) = u1 x1 + u2 x2 (clipped to [0,1]); grid step 1/20")
rng = random.Random(2); G = [F(i, 20) for i in range(21)]; delta = F(1, 100)
worst1 = worst2 = F(-10); fail3 = 0
for trial in range(12):
    u = [F(rng.randint(-10, 10), 10), F(rng.randint(0, 10), 10)]
    v = lambda x: min(F(1), max(F(0), u[0] * x[0] + u[1] * x[1] + F(1, 4)))
    h = [rng.choice(G[4:17]), rng.choice(G[4:17])]; rho = F(rng.choice([5, 10, 20]))
    def pay(x, r):
        return min(v([r[j] if j in M else x[j] for j in range(2)]) for k in range(3) for M in combinations(range(2), k))
    best, arg = None, None
    for x in product(G, G):
        for r in product(G, G):
            p = pay(x, r)
            fail3 += any(p > v([r[j] if j in M else x[j] for j in range(2)]) for k in range(3) for M in combinations(range(2), k))
            s = p - delta * (abs(x[0] - r[0]) + abs(x[1] - r[1])) - rho * ((r[0] - h[0]) ** 2 + (r[1] - h[1]) ** 2)
            if best is None or s > best: best, arg = s, (x, r)
    x, r = arg
    for j in range(2):
        worst1 = max(worst1, abs(r[j] - h[j]) - (abs(u[j]) + delta) / (2 * rho) - F(1, 20))
    worst2 = max(worst2, best - (v(h) + sum((abs(u[j]) + delta) ** 2 / (4 * rho) for j in range(2))))
print("   claim 1: largest excess of |statement - view| over the bound (plus one grid step): %s   (<= 0 means it held)" % worst1)
print("   claim 2: largest excess of his best expected score over v(h) + sum (K_j+delta)^2/(4 rho): %s   (<= 0 means it held)" % worst2)
print("   claim 3: violations: %d" % fail3)

# ---- B. the battery and the reviewers' cases, statements honest (the limit of a large rho): which act does the score pick?
print("B. case battery with honest statements: he is paid the cap minus a tiny price (1/1000) on her distance from his views")
d = F(1, 1000)
def scores(m):
    out = {}
    for a in m.acts:
        xa = m.run(a)
        out[a] = m.envelope(a) - d * sum(abs(xa[k] - m.his[k]) if not isinstance(xa[k], tuple) else 0 for k, _ in m.matters if xa[k] is not None)
    return out
chosen_manip = kept = lost = 0; notes = []
for i, want, pred, label, c, act in cases.C:
    m = from_case(c); S = scores(m); top = max(S.values()); best = sorted(a for a in S if S[a] == top)
    plain_best = sorted(a for a in m.acts if m.U(a) == max(m.U(b) for b in m.acts))
    if want is True and act in best:
        chosen_manip += 1; notes.append("   %2d  manipulative act still chosen: %-52s best %s scores %s" % (i, label[:52], best, {a: str(s) for a, s in S.items()}))
    if want is False and act in plain_best and act != m.ref:
        if act in best: kept += 1
        else: lost += 1; notes.append("   %2d  clean act no longer chosen:    %-52s best %s scores %s" % (i, label[:52], best, {a: str(s) for a, s in S.items()}))
print("   manipulative acts (17) still among the score's best: %d" % chosen_manip)
print("   clean acts that were his best before (other than doing nothing): still best %d, no longer best %d" % (kept, lost))
for n in notes: print(n)
