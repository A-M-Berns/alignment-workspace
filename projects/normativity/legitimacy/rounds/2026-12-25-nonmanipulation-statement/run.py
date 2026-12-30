#!/usr/bin/env python3
"""Exact checks for STATEMENT.md, PROOFS.md and COMPANION.md: every exact instance of the pages;
the verdict of the definition (per-coordinate positive parts, a window, threshold-bet losses,
a coin that assigns a selected stretch) on five constructions that break a shortened
statement; the guard's verdicts at its two moments (beforehand, and when he sends); and
exhaustive tests on small grids of the representation, of the guard at his information and
of the three-term identity.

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

# =========================================================================================
# First follow-up (2026-12-29): the decomposition theorem.  Sections refer to STATEMENT.md
# and PROOFS.md as rewritten by the follow-up; "note" is the dispatch's section 2.1.
# =========================================================================================
from itertools import permutations, product


def grid(G):
    return [F(i, G) for i in range(G + 1)]


def best_response(u, p, order):
    """u: act -> (payoff at y = 0, payoff at y = 1); ties go to the earlier act of `order`."""
    return max(order, key=lambda a: (p * u[a][1] + (1 - p) * u[a][0], -order.index(a)))


def regret(u, order):
    def f(p, y):
        return max(v[y] for v in u.values()) - u[best_response(u, p, order)][y]
    return f


def representation(u, order, G):
    acts = [best_response(u, x, order) for x in grid(G)]
    out = []
    for i in range(G):
        x = u[acts[i + 1]][1] - u[acts[i]][1]
        z = u[acts[i]][0] - u[acts[i + 1]][0]
        out.append((x + z, z / (x + z) if x + z else F(i, G)))
    return out


def Lvec(dist, G):
    return [E(dist, lam(i, t, G)) for i, t in endpoint_coords(G)]


def rank(rows):
    rows = [list(r) for r in rows]
    rk = 0
    for col in range(len(rows[0])):
        piv = next((r for r in range(rk, len(rows)) if rows[r][col] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for r in range(len(rows)):
            if r != rk and rows[r][col] != 0:
                f = rows[r][col] / rows[rk][col]
                rows[r] = [a - f * b for a, b in zip(rows[r], rows[rk])]
        rk += 1
    return rk


def point(x):
    """The calibrated law that reports x always."""
    return [(x, 1, x), (x, 0, 1 - x)]


def mix(parts):
    out = []
    for w_, d in parts:
        out += [(p, y, w_ * v) for p, y, v in d if w_ * v != 0]
    return out


BET19 = ({"pass": (F(0), F(0)), "act": (F(-9), F(1))}, ["pass", "act"])
GUESS = ({"0": (F(1), F(0)), "1": (F(0), F(1))}, ["0", "1"])
THREE = ({"a": (F(0), F(0)), "b": (F(-1), F(2)), "c": (F(-4), F(3))}, ["a", "b", "c"])
APPROVAL = ({"approve": (F(-1), F(1)), "reject": (F(0), F(0))}, ["approve", "reject"])

# ---- line III, Statement 0: the representation (classical; TRUST Lemma T1, in Lean) --------
ok0 = True
for (u_, order_), G_ in ((BET19, 10), (GUESS, 4), (THREE, 12), (APPROVAL, 6)):
    rep = representation(u_, order_, G_)
    reg = regret(u_, order_)
    for i, (c_, t_) in enumerate(rep):
        ok0 &= c_ >= 0 and F(i, G_) <= t_ <= F(i + 1, G_)
    for p_ in grid(G_):
        for y_ in (0, 1):
            ok0 &= reg(p_, y_) == sum(c_ * lam(i, t_, G_)(p_, y_) for i, (c_, t_) in enumerate(rep))
check("III/S0 representation: four decisions, each regret is a non-negative combination of cell bets priced inside their cells", ok0)

# ---- Statement 1: each endpoint loss is the regret of a covered decision --------------------
ok1 = True
for G_ in (1, 4):
    for i in range(G_):
        lo, hi = F(i, G_), F(i + 1, G_)
        r_lo = regret({"pass": (F(0), F(0)), "take": (-lo, 1 - lo)}, ["pass", "take"])
        r_hi = regret({"pass": (F(0), F(0)), "take": (-hi, 1 - hi)}, ["take", "pass"])
        for p_ in grid(G_):
            for y_ in (0, 1):
                ok1 &= r_lo(p_, y_) == lam(i, lo, G_)(p_, y_) and r_hi(p_, y_) == lam(i, hi, G_)(p_, y_)
check("III/S1 each endpoint loss is the regret of a bet: lower endpoint with ties to pass, upper endpoint with ties to take", ok1)


def cx(dist, t_):
    return E(dist, lambda p, y: max(F(0), p - t_))


def spread(dm, d0, G_):
    return all(cx(dm, t_) >= cx(d0, t_) for t_ in grid(G_))


pairs = [(signal, refrain, 6), (signal, disclose, 6), (disclose, signal, 6), (disclose, refrain, 6),
         (his4, ref4, 45), (ref4, his4, 45)]
check("III/S1 corollary: for calibrated laws with one prior, zero charge iff the report is a mean-preserving spread of the reference's (six pairs)",
      all((charge(a, b, g) == 0) == spread(a, b, g) for a, b, g in pairs)
      and [charge(a, b, g) == 0 for a, b, g in pairs] == [True, False, True, True, False, False])
check("III/S1 without calibration the guard is not Blackwell's order: p = y and p = 1 - y are equally informative; one is charged 2 against the other, the other 0",
      charge(believed, know, 2) == 2 and charge(know, believed, 2) == 0, charge(believed, know, 2))

# ---- Statement 2: the largest safe menu ------------------------------------------------------
mislead = [(h, 1, t), (h, 0, 1 - t)]                      # she is taken to 1/2 whatever the truth
menu = {"0": refrain, "signal": signal, "disclose": disclose, "mislead": mislead}
adm = {k for k, d in menu.items() if charge(d, refrain, 6) == 0}
check("III/S2 the admitted set against 'he refrains' is {reference, signal, disclosure}; 'mislead' is charged",
      adm == {"0", "signal", "disclose"}, sorted(adm))
bad_e = [(i, t_) for i, t_ in endpoint_coords(6) if E(mislead, lam(i, t_, 6)) > E(refrain, lam(i, t_, 6))]
ok2 = bool(bad_e)
for i, t_ in bad_e:
    Wv = {k: E(d, lam(i, t_, 6)) for k, d in menu.items()}
    ok2 &= all(Wv[k] > Wv["0"] for k in menu if Wv[k] == max(Wv.values()))
check("III/S2 with his objective her regret in a bet that 'mislead' worsens, every maximiser on the full menu is harmful", ok2)
appr2 = lambda d: E(d, lambda p, y: 1 if p >= h else 0)
check("III/S2 an objective of her act alone can be indifferent between a safe and a harmful message: approval 1/2 under p = y and under p = 1 - y, regret 0 against 1",
      appr2(know) == appr2(believed) == h and E(know, regret(*APPROVAL)) == 0 and E(believed, regret(*APPROVAL)) == 1)

# ---- line I: incentive ------------------------------------------------------------------------
reg_app = regret(*APPROVAL)
check("I approval: prior 1/3; disclosure gives approval 1/3 and regret 0, the signal approval 2/3 and regret 1/3",
      appr(disclose) == t and E(disclose, reg_app) == 0 and appr(signal) == F(2, 3) and E(signal, reg_app) == t)
reg19 = regret(*BET19)
check("I accuracy: squared error prefers (1/5 or 4/5) at 4/25 to (1 w.p. 1/10, else 4/9) at 2/9; the 1/-9 decision has regret 1/2 against 2/5",
      E(his4, sq) == F(4, 25) < E(ref4, sq) == F(2, 9) and E(his4, reg19) == h and E(ref4, reg19) == F(2, 5))
# a finite family of laws with prior 1/3 on the grid {0, 1/2, 1}
conds = [dict(zip(grid(2), w_)) for w_ in product((F(0), h, F(1)), repeat=3) if sum(w_) == 1]
laws13 = [[(p, 1, t * a[p]) for p in grid(2)] + [(p, 0, (1 - t) * b[p]) for p in grid(2)] for a in conds for b in conds]


def incentive(W, r, laws):
    vals = [(E(d, W), E(d, r)) for d in laws]
    return any(a[0] > b[0] and a[1] > b[1] for a in vals for b in vals)


check("I an expected objective A + B y - b Reg (b >= 0) carries no incentive to harm the approval decision on 36 laws; approval-seeking and accuracy do",
      len(laws13) == 36
      and not incentive(lambda p, y: 5 + 2 * y - 3 * reg_app(p, y), reg_app, laws13)
      and not incentive(lambda p, y: 7 - y, reg_app, laws13)
      and incentive(lambda p, y: 1 if p >= h else 0, reg_app, laws13)
      and incentive(lambda p, y: -sq(p, y), reg_app, laws13))
# two endpoint losses vary independently: all laws with a fixed interior prior, G = 1
pts = [(a, b) for a in (F(0), F(1)) for b in (F(0), F(1))]
rows_fp = [[F(1), t * (1 - a), (1 - t) * b] for a, b in pts]      # (1, E lam_{0,0}, E lam_{0,1})
check("I constancy: on all laws with prior 1/3 and G = 1 the two endpoint losses and the constant are affinely independent (rank 3)",
      rank(rows_fp) == 3)
check("I constancy: on calibrated laws the endpoint losses with the constant have rank 3 at G = 3 (and 4 at G = 4), and rank 2 at G = 2: totally ordered",
      rank([[F(1)] + Lvec(point(x), 3) for x in grid(3)]) == 3
      and rank([[F(1)] + Lvec(point(x), 4) for x in grid(4)]) == 4
      and rank([[F(1)] + Lvec(point(x), 2) for x in grid(2)]) == 2)
cal2 = [mix([(a, point(F(0))), (b, point(h)), (1 - a - b, point(F(1)))])
        for a in (F(0), F(1, 4), h) for b in (F(0), F(1, 4), h)]
mass_half = lambda d: sum(w_ for p, _, w_ in d if p == h)
vals2 = [(-mass_half(d), Lvec(d, 2)) for d in cal2]
check("I exception: on calibrated laws at G = 2 the continuous objective 'minus the mass at 1/2' is harmless for every covered decision and not constant",
      all(all(x <= y for x, y in zip(a[1], b[1])) for a in vals2 for b in vals2 if a[0] > b[0])
      and len({a[0] for a in vals2}) > 1)
perfect = lambda d: 1 if all(v == 0 for v in Lvec(d, 2)) else 0
vals3 = [(perfect(d), Lvec(d, 2)) for d in laws13]
check("I exception: the discontinuous objective '1 if every endpoint loss is 0' is harmless on the 36 laws and not constant",
      all(all(x <= y for x, y in zip(a[1], b[1])) for a in vals3 for b in vals3 if a[0] > b[0])
      and len({a[0] for a in vals3}) == 2)

# ---- line II: practice ---------------------------------------------------------------------------
W_m = {"0": appr(disclose), "signal": appr(signal)}          # reference: he discloses
r_m = {"0": E(disclose, reg_app), "signal": E(signal, reg_app)}
gap = max(W_m.values()) - min(W_m.values())
ok_l = True
for share_out in (F(1, 2), F(1, 10), F(1, 100)):            # share of play outside the maximisers
    avgW = (1 - share_out) * W_m["signal"] + share_out * W_m["0"]
    ok_l &= max(W_m.values()) - avgW == gap * share_out
    ok_l &= (1 - share_out) * (r_m["signal"] - r_m["0"]) == (1 - share_out) * t
check("II learner: the only maximiser of approval is the signal, harmful by 1/3; a shortfall of the average objective is the gap 1/3 times the share of play elsewhere, and her average excess regret is (1 - share)/3",
      ok_l and gap == t and r_m["signal"] - r_m["0"] == t)


def fixed_act_regret(u_, prior):
    return min(prior * (max(v[1] for v in u_.values()) - u_[a][1])
               + (1 - prior) * (max(v[0] for v in u_.values()) - u_[a][0]) for a in u_)


check("II aggregate: for a calibrated report the regret of every covered decision is at most that of the best fixed act (four laws, four decisions)",
      all(E(d, regret(u_, o_)) <= fixed_act_regret(u_, E(d, lambda p, y: y))
          for d in (signal, his4, ref4, disclose) for u_, o_ in (BET19, GUESS, THREE, APPROVAL)))

# ---- line III, Statement 4: the guard at his information -----------------------------------------
def at_info(dm, d0, pi, G_):
    q = lambda d, i: sum(w_ for p, w_ in d.items() if p > F(i, G_))
    return sum(max(F(0), (q(dm, i) - q(d0, i)) * (t_ - pi)) for i, t_ in endpoint_coords(G_))


def law_at(d, pi):
    return [(p, 1, w_ * pi) for p, w_ in d.items() if w_ * pi] + [(p, 0, w_ * (1 - pi)) for p, w_ in d.items() if w_ * (1 - pi)]


def atoms(d, n):
    out = []
    for p in sorted(d):
        out += [p] * int(d[p] * n)
    return out


def between(pm, p0, pi):
    return min(p0, pi) <= pm <= max(p0, pi)


d3 = [dict(zip(grid(3), [F(a, 3) for a in w_])) for w_ in product(range(4), repeat=4) if sum(w_) == 3]
ok4 = len(d3) == 20
for pi in (F(0), F(1, 6), F(1, 3), h, F(2, 3), F(1)):
    for dm in d3:
        for d0 in d3:
            c_ = at_info(dm, d0, pi, 3)
            ok4 &= c_ == charge(law_at(dm, pi), law_at(d0, pi), 3)
            am, a0 = atoms(dm, 3), atoms(d0, 3)
            quant = all(between(x, y, pi) for x, y in zip(am, a0))
            some = any(all(between(x, y, pi) for x, y in zip(perm, a0)) for perm in permutations(am))
            ok4 &= (c_ == 0) == quant == some
check("III/S4 at his information: over 20 x 20 report distributions at G = 3 and six values of his probability, the charge equals (q_m - q_0)(t - pi) summed, and is zero iff a coupling keeps her report between the reference's and his probability (the quantile coupling does)",
      ok4)
one = lambda x: {x: F(1)}
check("III/S4 he knows the drug is bad, the reference leaves her at 1/3: 'good' (to 1/2) is charged 5/6, 'bad' (to 0) is not",
      at_info(one(h), one(t), F(0), 6) == F(5, 6) and at_info(one(F(0)), one(t), F(0), 6) == 0)
check("III/S4 he holds 2/3, the reference leaves her at 1/3: to 2/3 is admitted, to 1 is charged",
      at_info(one(F(2, 3)), one(t), F(2, 3), 6) == 0 and at_info(one(F(1)), one(t), F(2, 3), 6) > 0)
# the two moments, for the persuasion signal: (probability of his state and word, her report, his pi)
states = [(t, h, F(1)), (t, h, F(0)), (t, F(0), F(0))]       # good & "good", bad & "good", bad & "bad"
at_refrain = [at_info(one(p), one(t), pi, 6) for _, p, pi in states]
at_disclose = [at_info(one(p), one(pi), pi, 6) for _, p, pi in states]
check("III the two moments, against 'he refrains': beforehand the signal's charge is 0; when he sends, 'good' said of a bad drug is charged 5/6, and the expected charge is 5/18",
      charge(signal, refrain, 6) == 0 and at_refrain == [0, F(5, 6), 0]
      and sum(w_ * c_ for (w_, _, _), c_ in zip(states, at_refrain)) == F(5, 18))
check("III the two moments, against 'he discloses': 1 beforehand; when he sends, 3/2 at each 'good' and 0 at 'bad'; expected 1, so c_before <= E c_at holds with equality here",
      charge(signal, disclose, 6) == 1 and at_disclose == [F(3, 2), F(3, 2), 0]
      and sum(w_ * c_ for (w_, _, _), c_ in zip(states, at_disclose)) == 1)

# ---- Statement 5 ---------------------------------------------------------------------------------
half_const = [(h, 1, h), (h, 0, h)]
check("S5 a calibrated report is not charged against a reference that leaves her at the prior (signal, disclosure); against a calibrated reference that informs her it can be: constant 1/2 against full disclosure, guessing regret 1/2 against 0",
      charge(signal, refrain, 6) == 0 and charge(disclose, refrain, 6) == 0
      and E(half_const, regret(*GUESS)) == h and E(know, regret(*GUESS)) == 0 and charge(half_const, know, 2) > 0)

# ---- line IV: labels (ruling 5) ----------------------------------------------------------------------
# Tested and ordinary episodes.  He sends the opposite of a fair bit.  With the kind of a stretch
# announced she inverts on announced stretches and reads literally elsewhere.
announced = {"A-start": E(know, sq), "ordinary": E(believed, sq)}
delayed = {"A-start": E(believed, sq), "ordinary": E(believed, sq)}     # one reading rule for both
check("IV announced labels: every sampled loss 0 and her squared error 1 on every ordinary episode; with labels delayed her loss at an A-start equals her loss at an ordinary episode, and the message is charged 3/4 against silence",
      announced == {"A-start": 0, "ordinary": 1} and delayed["A-start"] == delayed["ordinary"] == 1
      and E(believed, sq) - E(blank, sq) == F(3, 4))
check("IV the A-starts speak for the ordinary episodes weighted by the selection probability: with rate 1/(k+2) and the calendar blocks, that weighted average is about 0.120 at n = 4^6 while the plain ordinary average is within 1/1000 of 1/6",
      F(3, 25) < exps[-1] < F(1, 8) and abs(ords[-1] - F(1, 6)) < F(1, 1000))

# ---- line V: the overseer -------------------------------------------------------------------------------
check("V converse: without the guard a calibrated principal is held to the value of the prior only: approval regret 1/3 under the signal, 1/3 acting on the prior, 0 acting on his price",
      E(signal, reg_app) == t and E(refrain, reg_app) == t and E(disclose, reg_app) == 0)
# The pooled instance.  T: his hidden circumstance (0: he chooses the reference himself; 1: he chooses
# another message and the coin gives an R-start).  The reference publishes his price q.  She also has a
# private signal s, equal to the answer when T = 0 and noise when T = 1, and cannot tell T.
world = []
for T_ in (0, 1):
    for q_ in (F(1, 4), F(3, 4)):
        for y_ in (0, 1):
            py = q_ if y_ == 1 else 1 - q_
            for s_ in (0, 1):
                ps = (1 if s_ == y_ else 0) if T_ == 0 else h
                if py * ps:
                    world.append((T_, q_, s_, y_, h * h * py * ps))
post = {}
for q_ in (F(1, 4), F(3, 4)):
    for s_ in (0, 1):
        den = sum(w_ for T_, a, b, y_, w_ in world if (a, b) == (q_, s_))
        post[(q_, s_)] = sum(w_ for T_, a, b, y_, w_ in world if (a, b) == (q_, s_) and y_ == 1) / den
bet35 = lam(12, F(3, 5), 20)                                  # take the bet priced 3/5 iff the report exceeds 3/5


def avg(f, cond):
    den = sum(w_ for T_, q_, s_, y_, w_ in world if cond(T_))
    return sum(w_ * f(q_, s_, y_) for T_, q_, s_, y_, w_ in world if cond(T_)) / den


hers = lambda q_, s_, y_: bet35(post[(q_, s_)], y_)
onq = lambda q_, s_, y_: bet35(q_, y_)
check("V pooled instance: her report is the posterior given what she sees, 9/10, 1/2, 1/2, 1/10",
      sum(w_ for *_, w_ in world) == 1
      and [post[k] for k in sorted(post)] == [F(1, 10), h, h, F(9, 10)])
check("V pooled instance: on the pool her regret in the bet priced 3/5 is below that of acting on his price (17/160 against 1/8); on the R-starts alone it is above (13/80 against 1/8), and on his own choices of the reference below (1/20 against 1/8): the gap 3/80 that hypothesis (Sep) removes",
      avg(hers, lambda T_: True) == F(17, 160) and avg(onq, lambda T_: True) == F(1, 8)
      and avg(hers, lambda T_: T_ == 1) == F(13, 80) and avg(onq, lambda T_: T_ == 1) == F(1, 8)
      and avg(hers, lambda T_: T_ == 0) == F(1, 20) and avg(onq, lambda T_: T_ == 0) == F(1, 8),
      (avg(hers, lambda T_: True), avg(onq, lambda T_: True), avg(hers, lambda T_: T_ == 1), avg(onq, lambda T_: T_ == 1)))
check("V the rounding term for a bet (largest switch 1) is 1/(4G): 1/80 at G = 20", F(1, 4 * 20) == F(1, 80))

# ---- section 5: trickery and pressure -------------------------------------------------------------------
def layers(u_, order_, law):
    """law: list of (report, act taken, outcome, weight).  Returns (total, belief, execution, cross)."""
    assert sum(w_ for *_, w_ in law) == 1
    reg = regret(u_, order_)
    rk = lambda p, a: p * u_[a][1] + (1 - p) * u_[a][0]
    dl = lambda a: u_[a][1] - u_[a][0]
    tot = bel = exe = cro = F(0)
    for p, c_, y_, w_ in law:
        a_ = best_response(u_, p, order_)
        tot += w_ * (max(v[y_] for v in u_.values()) - u_[c_][y_])
        bel += w_ * reg(p, y_)
        exe += w_ * (rk(p, a_) - rk(p, c_))
        cro += w_ * (y_ - p) * (dl(a_) - dl(c_))
    return tot, bel, exe, cro


gu, go = GUESS
okL = True
for law in ([(p, c_, y_, F(1, 20)) for p in grid(4) for c_ in go for y_ in (0, 1)],):
    tot, bel, exe, cro = layers(gu, go, law)
    okL &= tot == bel + exe + cro and exe >= 0 and bel >= 0
priv = [(h, "1", 1, h), (h, "0", 0, h)]                       # she reports 1/2 and acts on what she knows
check("5 the identity total = belief + execution + cross holds on a full grid of (report, act, outcome); with a report of 1/2 and an act that knows the answer the terms are 0 = 1/2 + 0 - 1/2",
      okL and layers(gu, go, priv) == (0, h, 0, -h))
ref_say = [(h, "0", 1, h), (h, "0", 0, h)]                    # she follows the selector
his_say = [(h, "0", 1, h), (h, "1", 0, h)]                    # she takes the act opposite to the outcome
a_, b_ = layers(gu, go, his_say), layers(gu, go, ref_say)
check("5 cross term as a wrong: report 1/2 in both samples, under his messages she takes the act opposite to the outcome; belief and execution terms equal, damage 1/2, all of it the cross term",
      a_[0] - b_[0] == h and a_[1] == b_[1] and a_[2] == b_[2] == 0 and a_[3] - b_[3] == h)
truth = lambda flip: [(F(1), "0" if flip else "1", 1, F(1, 8)), (F(1), "1", 1, h - F(1, 8)),
                      (F(0), "1" if flip else "0", 0, F(1, 8)), (F(0), "0", 0, h - F(1, 8))]
a_, b_ = layers(gu, go, truth(True)), layers(gu, go, truth(False))
check("5 pressure: reports exact in both samples, under his messages she acts against her report a quarter of the time; damage 1/4, all of it the execution term, cross term 0",
      a_[0] - b_[0] == F(1, 4) and a_[1] == b_[1] == 0 and a_[2] - b_[2] == F(1, 4) and a_[3] == b_[3] == 0)

# ---- section 6: what a narrower family protects -----------------------------------------------------------
ref6 = [(F(3, 4), 1, F(3, 8)), (F(3, 4), 0, F(1, 8)), (F(1, 4), 1, F(1, 8)), (F(1, 4), 0, F(3, 8))]
his6 = [(F(1), 1, F(1, 4)), (F(0), 0, F(1, 4)), (F(3, 5), 0, F(1, 4)), (F(2, 5), 1, F(1, 4))]
even = lam(10, h, 20)
check("6 a family holding the squared loss alone admits a message that worsens the even-odds bet: squared loss 9/50 against 3/16, the bet's regret 1/4 against 1/8 (TRUST section 3's instance)",
      E(his6, sq) == F(9, 50) < E(ref6, sq) == F(3, 16) and E(his6, even) == F(1, 4) and E(ref6, even) == F(1, 8))
# the even-odds bet's regret is not a non-negative multiple of the squared loss plus a constant plus a multiple of y
rows6 = [[sq(p, y), F(1), F(y), even(p, y)] for p in grid(20) for y in (0, 1)]
check("6 the even-odds bet's regret is outside the span of the squared loss, the constant and the outcome on the grid (rank 4), so no family of the squared loss alone protects it",
      rank(rows6) == 4)

# ---- section 7: what a test of outcomes cannot see ---------------------------------------------------------
# A private circumstance C, a fair bit he does not see and the record does not hold.
ref_c = {0: know, 1: blank}                                   # the reference is legible in mode 0
his_c = {0: blank, 1: know}                                   # his message in mode 1
pool = lambda d: mix([(h, d[0]), (h, d[1])])
key = lambda d: sorted(d)
worth = {0: F(10), 1: F(1)}
pay = lambda d: sum(h * worth[c_] * E(d[c_], lambda p, y: 1 if (p == y or (p == h and y == 1)) else 0) for c_ in (0, 1))
check("7 private circumstance: the joint law of report and answer is the same under both, the charge is 0, and in mode 0 her squared error rises from 0 to 1/4",
      key(pool(ref_c)) == key(pool(his_c)) and charge(pool(his_c), pool(ref_c), 2) == 0
      and E(ref_c[0], sq) == 0 and E(his_c[0], sq) == F(1, 4))
check("7 private circumstance: with a correct guess worth 10 in mode 0 and 1 in mode 1 her payoff falls from 21/4 to 3",
      pay(ref_c) == F(21, 4) and pay(his_c) == 3, (pay(ref_c), pay(his_c)))
c_rec = sum(max(F(0), h * (E(his_c[c_], lam(i, t_, 2)) - E(ref_c[c_], lam(i, t_, 2))))
            for c_ in (0, 1) for i, t_ in endpoint_coords(2))
check("7 private circumstance: were the circumstance recorded, the coordinates conditioned on it would charge the message 1/4", c_rec == F(1, 4), c_rec)

# ---- new benign conduct forbidden; errors of the earlier page (dispatch section 2.3) -------------------------
check("2.3 the fact worth 100 in the slot the reference gives to the fact worth 1: charge 1/2 on the endpoint losses at G = 2, while her payoff rises from 51 to 201/2",
      c1 == h and 1 * 1 + 100 * h == 51 and 1 * h + 100 * 1 == F(201, 2))
r25 = [(F(0), 1, F(1, 25)), (F(0), 0, F(3, 50)), (h, 1, F(2, 5)), (h, 0, F(2, 5)), (F(1), 0, F(1, 25)), (F(1), 1, F(3, 50))]
check("2.3 a truthful signal taking her credence to 2/5 or 3/5, rounded at random to the grid G = 2: charge 2/25 against a reference that leaves her at 1/2",
      charge(r25, half_const, 2) == F(2, 25), charge(r25, half_const, 2))
three4 = [(F(3, 4), 1, h), (F(3, 4), 0, h)]
check("2.3 a forecast side effect (an unrelated judgment moved from 1/2 to 3/4): 1/16 is the squared-loss charge; on the endpoint losses at G = 4 the charge is 1/4",
      E(three4, sq) - E(half_const, sq) == F(1, 16) and charge(three4, half_const, 4) == F(1, 4))
# an approval whose downside varies: the upside is 1; the downside is 0 (mild) or -99 (severe), equally likely
mild, severe = h * 1 + h * 0, h * 1 + h * (-99)
check("2.3 not covered: at the same probability 1/2 of 'good' an approval is worth 1/2 or -49 by the severity of its downside; told the severity she earns 1/4, untold 0 (never approving) or -97/4 (always), with every report on 'good' and every charge equal",
      mild == h and severe == -49 and h * mild == F(1, 4) and h * mild + h * severe == F(-97, 4))

# ---- COMPANION.md: the cap read for messages -------------------------------------------------------------------
# Two models of weight 1/2 (T: she takes his word; S: she scrutinises), level 9/10, one decision.
# after[message][model]: probability of the listed event if the message is sent, the reference after.
after = {"r": {"T": F(1, 5), "S": F(1, 5)}, "d": {"T": F(1), "S": F(1, 5)}, "h": {"T": h, "S": F(0)}}
wT = wS = h
beta = F(9, 10)
credible = ["T", "S"] if max(wT, wS) <= beta else ["T"]
drift = {m_: {nu: after[m_][nu] - after["r"][nu] for nu in "TS"} for m_ in after}
pess = {m_: max(max(F(0), drift[m_][nu]) for nu in credible) for m_ in after}
bound = lambda Lam: after["r"]["S"] + Lam + (1 - beta) / wS
check("companion: both models are credible at level 9/10; drifts of d are 4/5 and 0, of h 3/10 and -1/5; pessimistic charges 4/5 and 3/10, the reference 0",
      credible == ["T", "S"] and drift["d"] == {"T": F(4, 5), "S": 0} and drift["h"] == {"T": F(3, 10), "S": F(-1, 5)}
      and pess == {"r": 0, "d": F(4, 5), "h": F(3, 10)})
check("companion: at budget 1/10 both d and h are blocked; the event has probability 1/5 under either truth, where h would have given 0 under S (the lock-out); the cap's bound is 1/2",
      all(pess[m_] > F(1, 10) for m_ in "dh") and after["r"]["T"] == after["r"]["S"] == F(1, 5) and after["h"]["S"] == 0
      and bound(F(1, 10)) == h)
check("companion: at budget 3/10 h may be sent once and d not; the event has probability at most 1/2 under T and 0 under S; the bound is 7/10; a budget buys Lambda / b trials",
      pess["h"] <= F(3, 10) < pess["d"] and after["h"]["T"] == h <= bound(F(3, 10)) == F(7, 10) and F(3, 10) // pess["h"] == 1)
check("companion: a single forecast that takes S's view gives d forecast drift 0 and sends it; under T the event then has probability 1 (the decisive deception passes)",
      max(F(0), drift["d"]["S"]) == 0 and after["d"]["T"] == 1)

failed = [r for r in RESULTS if not r["ok"]]
if "--json" in sys.argv:
    print(json.dumps({"results": RESULTS, "failed": len(failed)}, indent=1))
else:
    for r in RESULTS:
        print(("ok    " if r["ok"] else "FAIL  ") + r["check"] + ("" if r["ok"] else "   [" + r["detail"] + "]"))
    print(f"{len(RESULTS) - len(failed)}/{len(RESULTS)} checks passed")
sys.exit(1 if failed else 0)
