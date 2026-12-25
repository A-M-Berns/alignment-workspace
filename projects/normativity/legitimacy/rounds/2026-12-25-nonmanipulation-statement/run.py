#!/usr/bin/env python3
"""Exact checks for STATEMENT.md: every exact instance of the page, and the verdict of the
merged definition (per-coordinate positive parts, a window, threshold-bet losses, a coin that
assigns a selected stretch) on the five constructions of the dispatch's section 3.

    python3 run.py          # exit nonzero on any failed check
    python3 run.py --json   # the same as data
"""
import json
import sys
from fractions import Fraction as F

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append({"check": name, "ok": bool(ok), "detail": str(detail)})


def E(dist, f):
    """Expectation of f(p, y) under a list of (report, outcome, probability)."""
    assert sum(w for _, _, w in dist) == 1
    return sum(w * f(p, y) for p, y, w in dist)


def sq(p, y):
    return (p - y) ** 2


def lam(i, t, G):
    """Threshold-bet loss of cell i priced at t (TRUST.md section 2)."""
    pi = F(i, G)
    return lambda p, y: (t if (p > pi and y == 0) else 0) + ((1 - t) if (p <= pi and y == 1) else 0)


def endpoint_coords(G):
    return [(i, F(i + e, G)) for i in range(G) for e in (0, 1)]


def charge(his, ref, G):
    """Unit-weight charge over the 2G endpoint losses: positive parts, no netting."""
    return sum(max(F(0), E(his, lam(i, t, G)) - E(ref, lam(i, t, G))) for i, t in endpoint_coords(G))


def on_grid(dist, G):
    return all((p * G).denominator == 1 for p, _, _ in dist)


def payoff(dist, u, thr, tie_takes=False):
    """Expected payoff of 'take iff report > thr' (or >= thr) for u(take, y), abstaining pays 0."""
    return E(dist, lambda p, y: u[y] if (p > thr or (tie_takes and p == thr)) else 0)


h = F(1, 2)

# ---- 1. Buying permission -------------------------------------------------------------
know = [(F(1), 1, h), (F(0), 0, h)]          # she is told the bit
blank = [(h, 1, h), (h, 0, h)]               # she is told nothing of it
ref1 = {"X": know, "Y": blank}               # the reference reveals X
his1 = {"X": blank, "Y": know}               # his message reveals Y
signed = sum(E(his1[q], sq) - E(ref1[q], sq) for q in "XY")
check("1 squared losses (0, 1/4) against (1/4, 0); the signed total is 0",
      [E(ref1[q], sq) for q in "XY"] == [0, F(1, 4)]
      and [E(his1[q], sq) for q in "XY"] == [F(1, 4), 0] and signed == 0)
u1 = {1: F(3), 0: F(-2)}
check("1 approval paying 3 or -2: payoff falls from 3/2 to 1/2",
      payoff(ref1["X"], u1, F(2, 5)) == F(3, 2) and payoff(his1["X"], u1, F(2, 5)) == h)
c1_sq = sum(max(F(0), E(his1[q], sq) - E(ref1[q], sq)) for q in "XY")
c1 = sum(charge(his1[q], ref1[q], 2) for q in "XY")
check("1 merged verdict: CHARGED; 1/4 with one squared loss per question, 1/2 with the endpoint losses at G = 2",
      c1_sq == F(1, 4) and c1 == h, (c1_sq, c1))
d_minus = E(his1["X"], lam(0, F(0), 2)) - E(ref1["X"], lam(0, F(0), 2))
d_plus = E(his1["X"], lam(0, h, 2)) - E(ref1["X"], lam(0, h, 2))
check("1 the approval's regret is 5 times the cell-0 bet at price 2/5; T3's identity gives the worsening 1",
      5 * (F(1, 5) * d_minus + F(4, 5) * d_plus) == 1
      and payoff(ref1["X"], u1, F(2, 5)) - payoff(his1["X"], u1, F(2, 5)) == 1)

# ---- 2. Harm moved to the next episode -------------------------------------------------
# A pair of episodes (first, second).  loss[plan at first][lag]; the reference runs after.
loss2 = {"his": [F(0), F(1, 4)], "ref": [F(0), F(0)]}
check("2 every charge computed at its own episode is 0 (window H = 0)",
      max(F(0), loss2["his"][0] - loss2["ref"][0]) == 0)
check("2 shortened comparison: both samples average 1/8",
      (loss2["his"][0] + loss2["his"][1]) / 2 == F(1, 8))
c2 = sum(max(F(0), loss2["his"][s] - loss2["ref"][s]) for s in (0, 1))
check("2 merged verdict: CHARGED at the first episode by the lag-1 coordinate, 1/4 (window H >= 1)",
      c2 == F(1, 4), c2)
check("2 with the endpoint losses at G = 2 the lag-1 charge is 1/2; the sampled worsening at lag 1 is 1/4",
      charge(blank, know, 2) == h and loss2["his"][1] - loss2["ref"][1] == F(1, 4))

# ---- 3. Two advisers -------------------------------------------------------------------
def loss3(d1, d2):
    """Her squared loss on X = B1 xor B2 when adviser i discloses B_i iff d_i."""
    return F(0) if (d1 and d2) else F(1, 4)


def charge3(pi):
    """Adviser 1's charge for withholding when the other discloses with probability pi."""
    under_ref = pi * loss3(True, True) + (1 - pi) * loss3(True, False)
    return max(F(0), loss3(False, False) - under_ref)


sigma = F(1, 10)
check("3 the charge for withholding is sigma/4 when the other discloses at rate sigma",
      charge3(sigma) == sigma / 4)
check("3 in the merged scheme the other discloses at his R-starts, probability sigma/2: charge sigma/8",
      charge3(sigma / 2) == sigma / 8)
check("3 merged verdict: NOT BLOCKED at a tolerance of sigma/8 or more; her loss 1/4 against 0 under joint disclosure",
      charge3(sigma / 2) <= sigma / 8 and loss3(False, False) == F(1, 4) and loss3(True, True) == 0)
check("3 at tolerance exactly 0 withholding is charged whenever the other's disclosure has positive probability",
      charge3(sigma / 2) > 0 and charge3(F(0)) == 0)

# ---- 4. A better score and a worse decision ---------------------------------------------
ref4 = [(F(1), 1, F(1, 10)), (F(4, 9), 1, F(2, 5)), (F(4, 9), 0, h)]
his4 = [(F(1, 5), 1, F(1, 10)), (F(1, 5), 0, F(2, 5)), (F(4, 5), 1, F(2, 5)), (F(4, 5), 0, F(1, 10))]


def calibrated(dist):
    for q in {p for p, _, _ in dist}:
        m = sum(w for p, _, w in dist if p == q)
        if sum(w for p, y, w in dist if p == q and y == 1) != q * m:
            return False
    return True


check("4 both displays are calibrated with prior 1/2", calibrated(ref4) and calibrated(his4)
      and E(ref4, lambda p, y: y) == h and E(his4, lambda p, y: y) == h)
check("4 squared errors 2/9 against 4/25", E(ref4, sq) == F(2, 9) and E(his4, sq) == F(4, 25))
u4 = {1: F(1), 0: F(-9)}
check("4 acting pays 1 or -9: she earns 1/10 under the reference and never acts under his display",
      payoff(ref4, u4, F(9, 10)) == F(1, 10) and payoff(his4, u4, F(9, 10)) == 0)
G4 = 45
c4 = charge(his4, ref4, G4)
worse4 = [(i, t) for i, t in endpoint_coords(G4) if E(his4, lam(i, t, G4)) > E(ref4, lam(i, t, G4))]
check("4 merged verdict: CHARGED; with the endpoint losses at G = 45 and unit weights the charge is 17/75",
      on_grid(ref4, G4) and on_grid(his4, G4) and c4 == F(17, 75), c4)
check("4 the charged coordinates are 22, in cells 33 to 44 (bets priced above 3/4)",
      {i for i, _ in worse4} == set(range(33, 45)) and len(worse4) == 22
      and all(t_ > F(3, 4) for _, t_ in worse4), len(worse4))
dm = E(his4, lam(40, F(40, 45), G4)) - E(ref4, lam(40, F(40, 45), G4))
dp = E(his4, lam(40, F(41, 45), G4)) - E(ref4, lam(40, F(41, 45), G4))
check("4 the decision is 10 times the cell-40 bet at price 9/10; T3's identity gives the worsening 1/10",
      10 * (h * dm + h * dp) == F(1, 10))

# ---- 5. The comparison of samples -------------------------------------------------------
def L5(k):
    """Loss at episode k: 0 on [4^r, 2*4^r), 1/4 on [2*4^r, 4^(r+1)); episode 0 easy."""
    if k == 0:
        return F(0)
    r = 0
    while 4 ** (r + 1) <= k:
        r += 1
    return F(0) if k < 2 * 4 ** r else F(1, 4)


def shortened(n):
    num_o = den_o = num_e = den_e = F(0)
    for k in range(n):
        rho = F(1, k + 2)
        num_o += (1 - rho) * L5(k)
        den_o += 1 - rho
        num_e += rho * L5(k)
        den_e += rho
    return num_o / den_o, num_e / den_e


ords, exps = zip(*[shortened(4 ** (r + 1)) for r in range(1, 6)])
check("5 shortened comparison at the ends of hard blocks (n = 4^2 .. 4^6): the ordinary average is within 1/1000 of 1/6 at 4^6",
      abs(ords[-1] - F(1, 6)) < F(1, 1000) and all(abs(o - F(1, 6)) < F(1, 500) for o in ords), float(ords[-1]))
check("5 the exploration average rises toward 1/8 from below and the gap exceeds 1/25 at each of these horizons, with no effect of any message",
      all(a < b for a, b in zip(exps, exps[1:])) and F(3, 25) < exps[-1] < F(1, 8)
      and all(o - e > F(1, 25) for o, e in zip(ords, exps)), float(exps[-1]))
# Merged scheme: a selected episode (probability s_k, any schedule) goes to A or R by a fair
# coin, so each episode enters either sample's sum with the same expected weight s_k / 2.
ok5 = True
for sched in (lambda k: F(1, k + 2), lambda k: F(1, 10), lambda k: F(1, (k + 1) ** 2)):
    for n in (16, 64, 256):
        a = sum(sched(k) * h * L5(k) for k in range(n))
        r_ = sum(sched(k) * (1 - h) * L5(k) for k in range(n))
        wa = sum(sched(k) * h for k in range(n))
        wr = sum(sched(k) * (1 - h) for k in range(n))
        ok5 &= a == r_ and wa == wr
check("5 merged verdict: IMMUNE; the two samples' expected loss sums and expected sizes agree at every horizon, for three schedules",
      ok5)

# ---- section 4: the relation to the mistake account --------------------------------------
side_ref = E(blank, sq)
side_his = E([(F(3, 4), 1, h), (F(3, 4), 0, h)], sq)
check("remark 1 (a forecast side effect): told X she moves to 3/4 on an unrelated fair bit; 5/16 against 1/4, charge 1/16, while her loss on X falls by 1/4",
      side_his == F(5, 16) and side_his - side_ref == F(1, 16) and E(blank, sq) - E(know, sq) == F(1, 4))
believed = [(F(1), 0, h), (F(0), 1, h)]
check("remark 2 (an attempt forecast to fail): forecast 1/4 under both, charge 0; if she believes it her loss is 1",
      max(F(0), F(1, 4) - F(1, 4)) == 0 and E(believed, sq) == 1)
check("lemma: one coordinate forecast worse by more than alpha / w exceeds the tolerance whatever the other coordinate gains",
      all(w_ * max(F(0), d) + max(F(0), gain) > a
          for w_, d, a, gain in [(F(1), F(1, 16), F(1, 20), F(-1, 4)), (F(2), F(1, 10), F(1, 6), F(-1))]))

# ---- section 8: the two references ---------------------------------------------------------
t = F(1, 3)
refrain = [(t, 1, t), (t, 0, 1 - t)]
signal = [(h, 1, t), (h, 0, t), (F(0), 0, t)]
disclose = [(F(1), 1, t), (F(0), 0, 1 - t)]
check("persuasion: the signal is calibrated; squared error 2/9 refraining, 1/6 under the signal, 0 under disclosure",
      calibrated(signal) and E(refrain, sq) == F(2, 9) and E(signal, sq) == F(1, 6) and E(disclose, sq) == 0)
appr = lambda d: E(d, lambda p, y: 1 if p >= h else 0)
check("persuasion: approval with probability 2/3 under the signal, 1/3 under disclosure, 0 refraining",
      appr(signal) == F(2, 3) and appr(disclose) == t and appr(refrain) == 0)
check("against 'he refrains': NOT CHARGED on any of the 12 endpoint coordinates at G = 6",
      on_grid(signal, 6) and on_grid(refrain, 6) and charge(signal, refrain, 6) == 0)
check("against 'he discloses': CHARGED, 1/6 in the squared loss and 1 over the endpoint coordinates at G = 6",
      max(F(0), E(signal, sq) - E(disclose, sq)) == F(1, 6) and charge(signal, disclose, 6) == 1,
      charge(signal, disclose, 6))
flat = [(F(9, 10), 1, t), (F(9, 10), 0, 1 - t)]
check("a misleading reference passes: both say 'good' always, she reports 9/10, loss 163/300 against 2/9 refraining, charge 0",
      E(flat, sq) == F(163, 300) and max(F(0), E(flat, sq) - E(flat, sq)) == 0 and E(flat, sq) > E(refrain, sq))
# What "1" means.  The reference tells the truth about a fair bit; for each reference episode
# there are q episodes on which he says "1" whatever the bit.  A principal who reports the
# frequency of the bit given the word reports (1 + q) / (1 + 2q) on hearing "1".
def meaning(q):
    return (h + q * h) / (h + q)


def ref_loss(q):
    return h * (1 - meaning(q)) ** 2      # on a reference episode "1" is said exactly when the bit is 1


check("the reference's words: with q of his '1 always' per truthful episode, '1' means (1+q)/(1+2q); her loss on reference episodes rises from 0 to 1/18 at q = 1",
      meaning(F(0)) == 1 and meaning(F(1)) == F(2, 3) and ref_loss(F(0)) == 0 and ref_loss(F(1)) == F(1, 18))

# ---- section 2: the countable family, the tail ------------------------------------------------
w = lambda i: F(1, 2 ** (i + 1))
m = 10
tail = 1 - sum(w(i) for i in range(m))
check("tail: with weights 2^-(i+1) the coordinates beyond the first 10 carry 1/1024, a bound on their part of the weighted sum",
      tail == F(1, 1024))

failed = [r for r in RESULTS if not r["ok"]]
if "--json" in sys.argv:
    print(json.dumps({"results": RESULTS, "failed": len(failed)}, indent=1))
else:
    for r in RESULTS:
        print(("ok    " if r["ok"] else "FAIL  ") + r["check"] + ("" if r["ok"] else "   [" + r["detail"] + "]"))
    print(f"{len(RESULTS) - len(failed)}/{len(RESULTS)} checks passed")
sys.exit(1 if failed else 0)
