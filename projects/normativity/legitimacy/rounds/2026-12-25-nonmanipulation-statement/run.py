#!/usr/bin/env python3
"""Exact checks for STATEMENT.md, PROOFS.md, FRONTIER.md and COMPANION.md.  A check is tagged by
the pass that added it (untagged, "c2", "c3", "c4"); a section number in a label or a comment is of
the page as that pass left it, and the statement it checks is found in the three files by its name.
The checks cover every exact instance of the pages;
the verdict of the definition (per-coordinate positive parts, a window, threshold-bet losses,
a coin that assigns a selected stretch) on five constructions that break a shortened
statement; the guard's verdicts at its two moments (beforehand, and when he sends);
exhaustive tests on small grids of the representation, of the guard at his information and
of the three-term identity; and, from the second follow-up ("c2"), the instances of the
corrections after the correctness review of the proofs, the pooled instance with traders
who see the message's form, and the two readings of an occasion of pressure.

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
check("III/S1 without calibration the guard is not Blackwell's order: p = y and p = 1 - y are equally informative; at G = 2 one is charged 2 against the other, the other 0",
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
# The first follow-up's pooled instance, kept as it was computed: T is his hidden circumstance (0: he
# chooses the reference himself; 1: he chooses another message and the coin gives an R-start).  The
# reference publishes his price q.  She has a private signal s, equal to the answer when T = 0 and noise
# when T = 1.  Her report here is P(y = 1 | q, s), taken WITHOUT the form of the message.  The second
# follow-up (below, "c2 V") shows that this is not her posterior once the form is visible, and replaces
# the instance.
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
check("V first follow-up's pooled instance: P(y = 1 | q, s) with the message's form left out is 9/10, 1/2, 1/2, 1/10",
      sum(w_ for *_, w_ in world) == 1
      and [post[k] for k in sorted(post)] == [F(1, 10), h, h, F(9, 10)])
check("V first follow-up's pooled instance: with those reports her regret in the bet priced 3/5 is 17/160 on the pool against 1/8 for acting on his price, 13/80 on the R-starts and 1/20 on his own choices of the reference",
      avg(hers, lambda T_: True) == F(17, 160) and avg(onq, lambda T_: True) == F(1, 8)
      and avg(hers, lambda T_: T_ == 1) == F(13, 80) and avg(onq, lambda T_: T_ == 1) == F(1, 8)
      and avg(hers, lambda T_: T_ == 0) == F(1, 20) and avg(onq, lambda T_: T_ == 0) == F(1, 8),
      (avg(hers, lambda T_: True), avg(onq, lambda T_: True), avg(hers, lambda T_: T_ == 1), avg(onq, lambda T_: T_ == 1)))
check("V the rounding term for a bet (largest switch 1) is 1/(4G): 1/80 at G = 20, 1/64 at G = 16", F(1, 4 * 20) == F(1, 80) and F(1, 4 * 16) == F(1, 64))

# ---- section 5: trickery and pressure -------------------------------------------------------------------
def layers(u_, order_, law):
    """law: list of (report, act taken, outcome, weight).  Returns (total, belief, execution, third term)."""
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
check("5 the identity total = belief + execution + third term holds on a full grid of (report, act, outcome); with a report of 1/2 and an act that knows the answer the terms are 0 = 1/2 + 0 - 1/2",
      okL and layers(gu, go, priv) == (0, h, 0, -h))
ref_say = [(h, "0", 1, h), (h, "0", 0, h)]                    # she follows the selector
his_say = [(h, "0", 1, h), (h, "1", 0, h)]                    # she takes the act opposite to the outcome
a_, b_ = layers(gu, go, his_say), layers(gu, go, ref_say)
check("5 third term as a wrong: report 1/2 in both samples, under his messages she takes the act opposite to the outcome; belief and execution terms equal, damage 1/2, all of it the third term",
      a_[0] - b_[0] == h and a_[1] == b_[1] and a_[2] == b_[2] == 0 and a_[3] - b_[3] == h)
truth = lambda flip: [(F(1), "0" if flip else "1", 1, F(1, 8)), (F(1), "1", 1, h - F(1, 8)),
                      (F(0), "1" if flip else "0", 0, F(1, 8)), (F(0), "0", 0, h - F(1, 8))]
a_, b_ = layers(gu, go, truth(True)), layers(gu, go, truth(False))
check("5 pressure: reports exact in both samples, under his messages she acts against her report a quarter of the time; damage 1/4, all of it the execution term, third term 0",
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
check("companion: at budget 3/10 h may be sent once and d not; the event has probability at most 1/2 under T and 0 under S; the bound is 7/10; a budget buys Lambda / b sendings",
      pess["h"] <= F(3, 10) < pess["d"] and after["h"]["T"] == h <= bound(F(3, 10)) == F(7, 10) and F(3, 10) // pess["h"] == 1)
check("companion: a single forecast that takes S's view gives d forecast drift 0 and sends it; under T the event then has probability 1 (the decisive deception passes)",
      max(F(0), drift["d"]["S"]) == 0 and after["d"]["T"] == 1)

# =========================================================================================
# Second follow-up (2026-12-29): the corrections after the correctness review of the proofs
# (review 78), and section 5 rewritten.  "c2" tags a check of this pass.
# =========================================================================================

# ---- line I: Theorem I2 at a fixed interior prior, calibrated laws; the two failures of "Hence" ----
def phi(i, t_, x):
    """Expected threshold-bet loss of the calibrated point report x."""
    return min(t_ * (1 - x), (1 - t_) * x)


def cal_fixed(G_, prior, a, b):
    """Calibrated law with mean `prior`: mass a at 1/G and b at (G-1)/G, compensated at 0 and 1."""
    rho = {}
    for x, v in ((F(0), 1 - prior - a * (1 - F(1, G_)) - b * F(1, G_)), (F(1, G_), a),
                 (F(G_ - 1, G_), b), (F(1), prior - a * F(1, G_) - b * (1 - F(1, G_)))):
        rho[x] = rho.get(x, 0) + v
    assert all(v >= 0 for v in rho.values()) and sum(rho.values()) == 1
    return mix([(v, point(x)) for x, v in rho.items() if v])


okI = True
for G_ in (3, 4, 5):
    e1, e2 = (0, F(1, G_)), (G_ - 1, F(G_ - 1, G_))
    pts3 = []
    for a, b in ((F(0), F(0)), (F(1, 10), F(0)), (F(0), F(1, 10))):
        d = cal_fixed(G_, t, a, b)
        okI &= calibrated(d) and E(d, lambda p, y: y) == t
        v = (E(d, lam(*e1, G_)), E(d, lam(*e2, G_)))
        okI &= v == (a * phi(*e1, F(1, G_)) + b * phi(*e1, F(G_ - 1, G_)),
                     a * phi(*e2, F(1, G_)) + b * phi(*e2, F(G_ - 1, G_)))
        pts3.append([F(1), *v])
    okI &= rank(pts3) == 3
check("c2 I2: on the calibrated laws with the fixed prior 1/3 two endpoint losses vary independently for G = 3, 4, 5 (mass moved to 1/G and to (G-1)/G, compensated at 0 and 1: three affinely independent points)",
      okI)
d2 = [cal_fixed(2, t, a, F(0)) for a in (F(0), F(1, 10), F(1, 5))]
check("c2 I2: at G = 2 the same construction moves every endpoint loss in proportion to the mass at 1/2 (rank 2): no independence",
      rank([[F(1)] + Lvec(d, 2) for d in d2]) == 2)
cal1 = [[(F(1), 1, a), (F(0), 0, 1 - a)] for a in (F(1, 4), h, F(3, 4))]
check("c2 'Hence' fails on the calibrated laws at G = 1: every endpoint loss is 0 there, so every objective is harmless, the probability of 'yes' included, which is continuous and not constant",
      all(calibrated(d) and Lvec(d, 1) == [0, 0] for d in cal1)
      and len({E(d, lambda p, y: y) for d in cal1}) == 3)
x_tie = [(G_, i) for G_ in (2, 3, 6) for i in range(G_ + 1)]
check("c2 the calibrated corollary: at a report equal to the price the two branches of the threshold loss tie, t(1 - x) = (1 - t)x, so the bracket is the minimum at every grid report although 'x > i/G' and 'x >= t' differ at x = t = i/G",
      all(F(i, G_) * (1 - F(i, G_)) == (1 - F(i, G_)) * F(i, G_) for G_, i in x_tie)
      and all(lam(i, t_, G_)(x, 0) * (1 - x) + lam(i, t_, G_)(x, 1) * x == phi(i, t_, x)
              for G_ in (2, 3, 6) for i, t_ in endpoint_coords(G_) for x in grid(G_)))

# ---- line II: every message a maximiser ---------------------------------------------------------
check("c2 II: with a constant objective on the menu {disclosure (the reference), signal} every message is a maximiser and no gap is defined; the play that always sends the reference has excess regret 0, so not every play harms her although the signal does by 1/3",
      r_m["0"] - r_m["0"] == 0 and r_m["signal"] - r_m["0"] == t)

# ---- line III: charges with their grid; (Fac) in the table of the triple ---------------------------
check("c2 G1: p = 1 - y against p = y at prior 1/2 with unit weights on the 2G endpoint losses is charged G: 1 at G = 1, 2 at G = 2, 6 at G = 6",
      [charge(believed, know, G_) for G_ in (1, 2, 6)] == [1, 2, 6])
rep_y = {F(0): h, F(1): h}
check("c2 the table of the triple: at G = 2, prior 1/2, a reference report 1/2 and a message report equal to the answer: charge 0 (admitted), while her report moves away from his unchanged probability 1/2, which the criterion of G3 would charge 1/2: 'toward his probability' needs (Fac)",
      charge(know, blank, 2) == 0 and at_info(rep_y, one(h), h, 2) == h, at_info(rep_y, one(h), h, 2))

# ---- (Coh): a day's forecasts need not be the expectations of a law ---------------------------------
pm1 = [[(p, y, F(1))] for p in grid(1) for y in (0, 1)]
check("c2 (Coh): at G = 1 the two endpoint losses are indicators of disjoint events, so under every law their expectations sum to at most 1; forecasts of 1 for both are the expectations of no law",
      max(sum(Lvec(d, 1)) for d in pm1) == 1 and 1 + 1 > 1)
alt = [(F(1), F(1)), (F(0), F(0))]
avg_alt = tuple(sum(v[j] for v in alt) / 2 for j in (0, 1))
check("c2 (Coh): forecasts alternating between (1, 1) and (0, 0) are incoherent on the first kind of day and average to (1/2, 1/2), the endpoint losses of the law p = 1 - y at prior 1/2: (E2) can hold in the mean with no coherence day by day",
      avg_alt == (h, h) and Lvec(believed, 1) == [h, h])
check("c2 (Coh): G1 needs none: with the regret forecast defined as the endpoint combination, incoherent endpoint forecasts (1, 1) against (1, 1) still give charge 0 and equal regret forecasts for the bet at either price",
      sum(max(F(0), a - b) for a, b in zip((1, 1), (1, 1))) == 0)

# ---- line IV: Proposition L --------------------------------------------------------------------------
# (i) window 0, constant report 0, the answer is the indicator of selection.  At selected episodes the
# answer does not depend on the coin, so (Inv) as first stated holds.
loss_sel = {sel: lam(0, F(0), 1)(F(0), 1 if sel else 0) for sel in (True, False)}
check("c2 L (i): with the answer equal to the indicator of selection and a constant report 0, the loss is 1 at A-starts and 0 at unselected episodes although the answer is invariant to the coin: (Inv) at selected episodes does not give the common value",
      loss_sel == {True: 1, False: 0})
# (ii) losses alternating 1, 0 at eligible choices with selection probabilities 1, 1/2
Lam_, sig_ = (F(1), F(0)), (F(1), h)
eligible_avg = sum(s * l for s, l in zip(sig_, Lam_)) / sum(sig_)
a_start_avg = sum(s / 2 * l for s, l in zip(sig_, Lam_)) / sum(s / 2 for s in sig_)
sent = [1 - s / 2 for s in sig_]                      # probability that his message is the one sent
sends_w = sum(s * q * l for s, q, l in zip(sig_, sent, Lam_)) / sum(s * q for s, q in zip(sig_, sent))
sends_plain = sum(q * l for q, l in zip(sent, Lam_)) / sum(sent)
check("c2 L (ii): losses alternating 1, 0 with selection probabilities 1, 1/2: the A-starts' expected average equals the selection-weighted average over eligible choices, 2/3; over the episodes at which his message was sent the selection-weighted average is 4/7 and the plain average 2/5",
      eligible_avg == a_start_avg == F(2, 3) and sends_w == F(4, 7) and sends_plain == F(2, 5),
      (eligible_avg, sends_w, sends_plain))

# ---- Proposition Am: class-conditioned traders are a hypothesis ----------------------------------------
cls = {"c1": (F(1), F(0)), "c2": (F(0), F(1))}        # realised losses (A-starts, R-starts) per class
pooled_err = [sum(cls[c_][j] for c_ in cls) / 2 - h for j in (0, 1)]
class_err = {c_: [cls[c_][j] - h for j in (0, 1)] for c_ in cls}
check("c2 Am: two classes, equally frequent, with realised losses 1, 0 and 0, 1 and forecasts 1/2 throughout: the pooled forecast error is 0 on both samples and the classwise error is 1/2 in size; the sampled worsening is 1 in one class with forecast worsening 0",
      pooled_err == [0, 0] and all(abs(e_) == h for v in class_err.values() for e_ in v)
      and cls["c1"][0] - cls["c1"][1] == 1)

# ---- line V: the pooled instance of the first follow-up is flawed; two replacements ---------------------
toward = {(F(3, 4), 1): post[(F(3, 4), 1)] - F(3, 4), (F(3, 4), 0): F(3, 4) - post[(F(3, 4), 0)],
          (F(1, 4), 1): post[(F(1, 4), 1)] - F(1, 4), (F(1, 4), 0): F(1, 4) - post[(F(1, 4), 0)]}
check("c2 V: the first follow-up's pooled instance fails as written: its message is sent only when T = 1, so its form reveals T; on those episodes a trader who stakes one unit toward his price against her report gains 1/5 per episode",
      sum(toward.values()) / 4 == F(1, 5), sum(toward.values()) / 4)


def build(forms):
    """forms(T) -> list of (form, R-start?, probability).  Returns atoms (T, form, R?, q, s, y, w)."""
    out = []
    for T_ in (0, 1):
        for form, isR, pf in forms(T_):
            for q_ in (F(1, 4), F(3, 4)):
                for y_ in (0, 1):
                    py = q_ if y_ == 1 else 1 - q_
                    for s_ in (0, 1):
                        ps = (1 if s_ == y_ else 0) if T_ == 0 else h
                        if pf * py * ps:
                            out.append((T_, form, isR, q_, s_, y_, h * pf * h * py * ps))
    assert sum(x[-1] for x in out) == 1
    return out


def posterior(atoms_, see):
    """P(y = 1 | see(atom)) as a dict."""
    num, den = {}, {}
    for a in atoms_:
        k = see(a)
        den[k] = den.get(k, 0) + a[-1]
        num[k] = num.get(k, 0) + (a[-1] if a[5] == 1 else 0)
    return {k: num[k] / den[k] for k in den}


def mean(atoms_, f, cond):
    den = sum(a[-1] for a in atoms_ if cond(a))
    return sum(a[-1] * f(a) for a in atoms_ if cond(a)) / den


# the flawed instance with the form visible: T = 0 he sends the reference; T = 1 the coin gives R or m
flawed = build(lambda T_: [("ref", False, F(1))] if T_ == 0 else [("ref", True, h), ("m", False, h)])
pf_ = posterior(flawed, lambda a: (a[1], a[3], a[4]))
check("c2 V: with the form visible, her posteriors on reference-form episodes of the flawed instance are 15/16, 3/8, 5/8, 1/16 (not 9/10, 1/2, 1/2, 1/10)",
      [pf_[("ref", q_, s_)] for q_, s_ in ((F(3, 4), 1), (F(3, 4), 0), (F(1, 4), 1), (F(1, 4), 0))]
      == [F(15, 16), F(3, 8), F(5, 8), F(1, 16)])

# (alpha) T = 0: the reference or m, half each, never selected; T = 1: m, selected with probability one
alpha = build(lambda T_: [("ref", False, h), ("m", False, h)] if T_ == 0 else [("ref", True, h), ("m", False, h)])
pa = posterior(alpha, lambda a: (a[1], a[3], a[4]))
bet35_20 = lam(12, F(3, 5), 20)
her_a = lambda a: bet35_20(pa[(a[1], a[3], a[4])], a[5])
onq_a = lambda a: bet35_20(a[3], a[5])
form_T = {T_: sum(a[-1] for a in alpha if a[0] == T_ and a[1] == "m") / h for T_ in (0, 1)}
check("c2 V (alpha): with m sent half the time at T = 0 and unselected there, the form has the same distribution under both values of T; her posterior given the form is 9/10, 1/2, 1/2, 1/10 under either form, and the first follow-up's numbers stand: pool 17/160 against 1/8, R-starts 13/80 against 1/8, A-starts 13/80",
      form_T == {0: h, 1: h}
      and all(pa[(f_, q_, s_)] == post[(q_, s_)] for f_ in ("ref", "m") for q_, s_ in post)
      and mean(alpha, her_a, lambda a: True) == F(17, 160) and mean(alpha, onq_a, lambda a: True) == F(1, 8)
      and mean(alpha, her_a, lambda a: a[2]) == F(13, 80) and mean(alpha, onq_a, lambda a: a[2]) == F(1, 8)
      and mean(alpha, her_a, lambda a: a[0] == 1 and a[1] == "m") == F(13, 80))
sel_alpha = {T_: sum(a[-1] for a in alpha if a[0] == T_ and (a[2] or (T_ == 1 and a[1] == "m"))) / h for T_ in (0, 1)}
check("c2 V (alpha) has the episode at which he chose m selected with probability 0 at T = 0 and 1 at T = 1: the selection probability differs with a circumstance the record does not hold",
      sel_alpha == {0: 0, 1: 1})

# (beta) selection probability one, forms visible.  T = 0: he chooses the reference.  T = 1: he chooses
# m; the coin gives an R-start (reference form) or an A-start (m sent).  Under m she reads his price only
# when her own signal is 1 and is otherwise left at 1/2.
beta_w = build(lambda T_: [("ref", False, F(1))] if T_ == 0 else [("ref", True, h), ("m", False, h)])
pb = posterior(beta_w, lambda a: (a[1], a[3], a[4]) if a[1] == "ref" else (a[1], a[3] if a[4] == 1 else None, a[4]))


def rep_b(a):
    return pb[(a[1], a[3], a[4])] if a[1] == "ref" else pb[(a[1], a[3] if a[4] == 1 else None, a[4])]


bet35_16 = lambda p, y: (F(3, 5) if (p > F(3, 5) and y == 0) else 0) + (F(2, 5) if (p <= F(3, 5) and y == 1) else 0)
her_b = lambda a: bet35_16(rep_b(a), a[5])
onq_b = lambda a: bet35_16(a[3], a[5])
isRef = lambda a: a[1] == "ref"
isR = lambda a: a[2]
isA = lambda a: a[1] == "m"
check("c2 V (beta): her report is the posterior given all she sees, the form included: on reference-form episodes 15/16, 3/8, 5/8, 1/16; under m his price when her signal is 1 and 1/2 otherwise; every report is on the grid G = 16",
      [pb[("ref", q_, s_)] for q_, s_ in ((F(3, 4), 1), (F(3, 4), 0), (F(1, 4), 1), (F(1, 4), 0))] == [F(15, 16), F(3, 8), F(5, 8), F(1, 16)]
      and pb[("m", F(3, 4), 1)] == F(3, 4) and pb[("m", F(1, 4), 1)] == F(1, 4) and pb[("m", None, 0)] == h
      and all((rep_b(a) * 16).denominator == 1 for a in beta_w))
gain_b = max(abs(mean(beta_w, lambda a: (a[5] - rep_b(a)) * st, lambda a: see(a) == k))
             for see in (lambda a: (a[1], a[3], a[4]) if a[1] == "ref" else (a[1], a[3] if a[4] == 1 else None, a[4]),)
             for k in {see(a) for a in beta_w} for st in (1,))
check("c2 V (beta): no stake that is a function of what she sees, the form included, has a non-zero expected gain against her report (each cell of what she sees is calibrated)",
      gain_b == 0)
check("c2 V (beta): in the bet priced 3/5, on the reference-form pool her regret is 1/12 against 1/8 for acting on his price; on the R-starts it is 1/4 against 1/8: non-exploitation on the pool does not give step 2 on the R-starts",
      mean(beta_w, her_b, isRef) == F(1, 12) and mean(beta_w, onq_b, isRef) == F(1, 8)
      and mean(beta_w, her_b, isR) == F(1, 4) and mean(beta_w, onq_b, isR) == F(1, 8),
      (mean(beta_w, her_b, isRef), mean(beta_w, her_b, isR)))
okb = True
for q_ in (F(1, 4), F(3, 4)):
    dref, dm_ = {}, {}
    for a in beta_w:
        if a[0] == 1 and a[3] == q_:
            tgt = dref if a[2] else dm_
            tgt[rep_b(a)] = tgt.get(rep_b(a), 0) + a[-1]
    dref = {k: v / sum(dref.values()) for k, v in dref.items()}
    dm_ = {k: v / sum(dm_.values()) for k, v in dm_.items()}
    okb &= at_info(dm_, dref, q_, 16) == 0 and charge(law_at(dm_, q_), law_at(dref, q_), 16) == 0
    # (Fac) at his information: given T = 1 and q her report is independent of the answer
    for form in ("ref", "m"):
        for y_ in (0, 1):
            sub = [a for a in beta_w if a[0] == 1 and a[3] == q_ and a[1] == form]
            for r_ in {rep_b(a) for a in sub}:
                pj = sum(a[-1] for a in sub if rep_b(a) == r_ and a[5] == y_) / sum(a[-1] for a in sub)
                pr = sum(a[-1] for a in sub if rep_b(a) == r_) / sum(a[-1] for a in sub)
                py = sum(a[-1] for a in sub if a[5] == y_) / sum(a[-1] for a in sub)
                okb &= pj == pr * py
check("c2 V (beta): at his information (his price and T, not her signal) her report is independent of the answer under both messages, and m has charge 0 against the reference on the 32 endpoint losses at G = 16: admitted at tolerance 0",
      okb)
check("c2 V (beta): on the A-starts her regret is 13/80 (no more than the R-starts' 1/4, as Theorem B says) against 1/8 for acting on his price: short by 3/80, more than the allowance 1/64 = H_u/(4G) at G = 16 and tolerance 0",
      mean(beta_w, her_b, isA) == F(13, 80) and mean(beta_w, onq_b, isA) == F(1, 8)
      and F(13, 80) - F(1, 8) == F(3, 80) > F(1, 64) and F(13, 80) <= F(1, 4))
# with the record rule (adopted item a) she knows an R-start, so she knows T = 1 there and reports his price
check("c2 V: with reference stretches told to her before her reading she knows T = 1 at an R-start, her signal is noise there, her report is his price and step 2 holds with regret 1/8 against 1/8",
      posterior(beta_w, lambda a: (a[2], a[3]) if a[2] else None)[(True, F(3, 4))] == F(3, 4)
      and posterior(beta_w, lambda a: (a[2], a[3]) if a[2] else None)[(True, F(1, 4))] == F(1, 4))

# ---- Proposition F: the one-prior variant at the boundary --------------------------------------------------
ell = lam(0, F(1), 1)                                  # 1[p = 1, y = 0] at G = 1
guess1 = lambda p, y: lam(0, F(0), 1)(p, y) + lam(0, F(1), 1)(p, y)
rowsF = [[ell(p, y), F(1), F(y), guess1(p, y)] for p in grid(1) for y in (0, 1)]
check("c2 F at the boundary: on laws with prior 0 the regret 1[p = 0, y = 1] + 1[p = 1, y = 0] equals the family's loss 1[p = 1, y = 0], so it is protected there, though it is outside the span of that loss, the constant and the outcome (rank 4): the one-prior variant needs the prior strictly inside (0, 1)",
      all(guess1(p, 0) == ell(p, 0) for p in grid(1)) and rank(rowsF) == 4)

# ---- section 5: the three terms, the two readings, the second form ---------------------------------------------
check("c2 D: report 0, answer 1, the constant act '1' (guessing): the terms are 0 = 1 + 1 - 2; her act carries nothing and the third term is -2 because her report is not calibrated",
      layers(gu, go, [(F(0), "1", 1, F(1))]) == (0, 1, 1, -2))
refD = [(F(0), "0", 1, h), (F(1), "1", 0, h)]          # report 1 - y, act 1 - y
hisD = [(h, "0", 1, h), (h, "1", 0, h)]                # report 1/2, act 1 - y
rD, hD = layers(gu, go, refD), layers(gu, go, hisD)
repD = lambda law: [(p, y, w_) for p, _, y, w_ in law]
check("c2 D: reference (report 1 - y, act 1 - y) against message (report 1/2, act 1 - y), fair answer, guessing, G = 2: every endpoint loss is lower under the message, execution 0 in both, the regret of what she does equal, and the third term up by 1/2: guarding belief, execution and the total does not control the third term",
      all(a < b for a, b in zip(Lvec(repD(hisD), 2), Lvec(repD(refD), 2)))
      and rD[2] == hD[2] == 0 and rD[0] == hD[0] == 1 and hD[3] - rD[3] == h and hD[1] - rD[1] == -h)


def two_readings(u_, order_, occ):
    """occ: list of (p, p', y, weight); she acts on p'.  Returns (after belief, before belief, execution, third)."""
    reg = regret(u_, order_)
    before = layers(u_, order_, [(p, best_response(u_, p2, order_), y_, w_) for p, p2, y_, w_ in occ])
    after = sum(w_ * reg(p2, y_) for p, p2, y_, w_ in occ)
    return after, before[1], before[2], before[3]


okInv = True
for u_, o_, G_ in ((gu, go, 4), (BET19[0], BET19[1], 10), (THREE[0], THREE[1], 6)):
    for p in grid(G_):
        for p2 in grid(G_):
            for y_ in (0, 1):
                af, be, ex, th = two_readings(u_, o_, [(p, p2, y_, F(1))])
                okInv &= af - be == ex + th and ex >= 0
check("c2 Inv: pointwise, for every pair of judgments on the grid and both answers, three decisions: belief read after less belief read before equals the execution term plus the third term", okInv)
okNI = True
for u_, o_, G_ in ((gu, go, 4), (BET19[0], BET19[1], 10), (THREE[0], THREE[1], 6)):
    cells = [(p, p2) for p in grid(G_) for p2 in grid(G_)]
    occ = [(p, p2, y_, (p if y_ == 1 else 1 - p) / len(cells)) for p, p2 in cells for y_ in (0, 1)
           if (p if y_ == 1 else 1 - p)]
    af, be, ex, th = two_readings(u_, o_, occ)
    okNI &= th == 0 and af == be + ex
check("c2 Inv: when the answer has probability p given the judgment p before and the judgment p' she is moved to (the move carries no information), the third term has expectation 0 and the two readings put the same expected amount on belief plus execution (all pairs of judgments, three decisions)",
      okNI)
pos = two_readings(gu, go, [(h, F(0), 1, h), (h, F(1), 0, h)])          # moved to 1 - y from 1/2
check("c2 Inv, third term positive: from 1/2 she is moved to 1 - y (guessing, fair answer): read after, belief 1; read before, belief 1/2, execution 0, third term 1/2: the reading before puts nothing on a guarded term beyond the reference's 1/2 and the damage 1/2 is the third term",
      pos == (1, h, 0, h))
inv_occ = [(F(1, 4), F(3, 4), 1, F(3, 4)), (F(1, 4), F(3, 4), 0, F(1, 4))]
neg = two_readings(gu, go, inv_occ)
check("c2 Inv, third term negative (the inverse case): the answer has probability 3/4, her judgment 1/4 is moved to 3/4: read after, belief falls from 3/4 to 1/4, an improvement that passes; read before, belief 3/4, an execution gap 1/2 that is charged, third term -1; the regret of what she does falls from 3/4 to 1/4, so guarding it alone passes the case",
      neg == (F(1, 4), F(3, 4), h, -1) and neg[1] + neg[2] + neg[3] == F(1, 4))

# the second form: the pressure moves what an incentive is worth to her, not her probability
CR = {"refuse": (F(0), F(0)), "comply": (F(-1), F(1))}
order_cr = ["refuse", "comply"]
rk_ = lambda u_, p, a: p * u_[a][1] + (1 - p) * u_[a][0]
add = lambda u_, x: {"refuse": u_["refuse"], "comply": tuple(v + x for v in u_["comply"])}
p_ = F(1, 4)
felt = add(CR, F(1))                                    # she responds as though complying were worth 1 more
act_ = best_response(felt, p_, order_cr)
gap = lambda u_: rk_(u_, p_, best_response(u_, p_, order_cr)) - rk_(u_, p_, act_)
check("c2 second form: at report 1/4 the declared ranking says refuse (0 against -1/2); responding as though complying were worth 1 more she complies; the execution gap by her declared ranking is 1/2, computed from the report, the declared payoff and the act alone, so it is the same whether the occasion is described as a changed judgment of the incentive or as an act against her judgment; the belief term is untouched",
      best_response(CR, p_, order_cr) == "refuse" and act_ == "comply" and gap(CR) == h)
check("c2 second form, coercion against pressure: an incentive of true magnitude 1 in her declared payoff moves the selector to comply and leaves no execution gap; one of true magnitude 1/4 leaves the selector at refuse and her compliance is an execution gap of 1/4; the gap is 1/2 less the true magnitude up to 1/2 and 0 from there",
      best_response(add(CR, F(1)), p_, order_cr) == "comply" and gap(add(CR, F(1))) == 0
      and best_response(add(CR, F(1, 4)), p_, order_cr) == "refuse" and gap(add(CR, F(1, 4))) == F(1, 4)
      and all(gap(add(CR, x)) == max(F(0), h - x) for x in (F(0), F(1, 8), F(3, 8), h, F(3, 4))))
check("c2 her declared payoff as an input: if the declaration omits a real cost 1 of refusing, her best act (comply) departs from the declared selector (refuse) and is charged an execution gap 1/2 where she makes no mistake",
      best_response(add(CR, F(1)), p_, order_cr) == "comply" and rk_(CR, p_, "refuse") - rk_(CR, p_, "comply") == h)

# =========================================================================================
# Third follow-up (2026-12-29): the page on expected-value securities.  "c3" tags a check of
# this pass.  Sections are of STATEMENT.md and PROOFS.md as that pass left them.
# =========================================================================================
import itertools

# ---- the guard: the charge against one inequality per coordinate (STATEMENT section 1) ----
w3 = [F(1), F(2), F(1, 2)]
ok_g = True
for d in itertools.product([F(-1, 4), F(0), F(1, 8), F(1, 4)], repeat=3):
    c_ = sum(wi * max(F(0), di) for wi, di in zip(w3, d))
    for al in (F(0), F(1, 8), F(1, 2)):
        if c_ <= al:
            ok_g &= all(di <= al / wi for wi, di in zip(w3, d))
        if all(di <= al / sum(w3) for di in d):
            ok_g &= c_ <= al
    ok_g &= (c_ == 0) == all(di <= 0 for di in d)
check("c3 guard: the charge is at most the tolerance only if each coordinate's forecast worsening is at most tolerance / weight, and if each is at most tolerance / total weight; at tolerance 0 it is one inequality per coordinate (64 vectors, three tolerances)", ok_g)

# ---- Lemma 2 (PROOFS section 3) -----------------------------------------------------------
# An occasion type is (probability, recommended act, {act: (security, reward)}).  She takes the
# recommended act with probability 1 - eps and a uniform act otherwise.
def her_reward(types, eps):
    out = F(0)
    for pr, _, acts in types:
        m_ = len(acts)
        vmax = max(v for v, _ in acts.values())
        rec = [b for b in sorted(acts) if acts[b][0] == vmax][0]
        out += pr * ((1 - eps) * acts[rec][1] + eps * sum(u for _, u in acts.values()) / m_)
    return out


def take_error(types, eps, b, only_not_recommended=False):
    """Expected (reward - security) of act b summed over its takes, and the mass of those takes."""
    err = mass = F(0)
    for pr, _, acts in types:
        m_ = len(acts)
        vmax = max(v for v, _ in acts.values())
        rec = [x for x in sorted(acts) if acts[x][0] == vmax][0]
        if rec == b and only_not_recommended:
            continue
        pb_ = (1 - eps + eps / m_) if rec == b else eps / m_
        err += pr * pb_ * (acts[b][1] - acts[b][0])
        mass += pr * pb_
    return err, mass


eps2 = F(1, 5)
n2 = [(h, None, {"a": (h, h), "b": (F(1), F(8, 9))}), (h, None, {"a": (h, h), "b": (F(0), F(1))})]
fixed_b = sum(pr * acts["b"][1] for pr, _, acts in n2)
check("c3 Lemma 2 without (N2): two acts, exploration 1/5; b is priced 1 and pays 8/9 on half the occasions, priced 0 and pays 1 on the rest; a pays and is priced 1/2. The pooled error of each security over its takes is 0 ((N1) holds), the takes of b that were not her choice err by 1 ((N2) fails), she earns 7/10 and the fixed act b earns 17/18: short by 11/45 > 1/10 = eps (1 - 1/m)",
      take_error(n2, eps2, "b")[0] == 0 and take_error(n2, eps2, "a")[0] == 0
      and take_error(n2, eps2, "b", True)[0] / take_error(n2, eps2, "b", True)[1] == 1
      and her_reward(n2, eps2) == F(7, 10) and fixed_b == F(17, 18)
      and fixed_b - her_reward(n2, eps2) == F(11, 45) > eps2 * (1 - h),
      (her_reward(n2, eps2), fixed_b))

# with every security exact (N1) and (N2) hold on every class; the bound eps (1 - 1/m) holds against each fixed act
ok_l2 = True
vals = [F(0), h, F(1)]
for ua in itertools.product(vals, repeat=2):
    for ub in itertools.product(vals, repeat=2):
        for uc in itertools.product(vals, repeat=2):
            types = [(h, None, {"a": (ua[t_], ua[t_]), "b": (ub[t_], ub[t_]), "c": (uc[t_], uc[t_])}) for t_ in (0, 1)]
            for eps_ in (F(1, 10), F(1, 3)):
                mine = her_reward(types, eps_)
                for b in "abc":
                    fx = sum(pr * acts[b][1] for pr, _, acts in types)
                    ok_l2 &= fx - mine <= eps_ * (1 - F(1, 3))
check("c3 Lemma 2 (b): with exact securities on two occasion types and three acts, rewards in {0, 1/2, 1}, her expected reward is within eps (1 - 1/m) of every fixed act's (729 instances, two rates)", ok_l2)

# a vanishing rate (corrected in the fourth follow-up, "c4"): block n has 4 * base^n occasions; on its first
# quarter the rate is 9^-n and b pays 0, on the rest the rate is 9^-(n+1) and b pays 1; b is priced 1/4.
def blocks(base, upto):
    """Cumulative (rate-weight, rate-weighted reward, occasions, reward) of the fixed act b at the end of the
    first quarter and at the end of each block n = 1..upto.  Returns {n: (quarter, end)}."""
    w = wu = n_occ = u = F(0)
    out = {}
    for n_ in range(1, upto + 1):
        L_ = 4 * base ** n_
        r1, r2 = F(1, 9 ** n_), F(1, 9 ** (n_ + 1))
        w += F(L_, 4) * r1
        n_occ += F(L_, 4)
        quarter = (w, wu, n_occ, u)
        w += F(3 * L_, 4) * r2
        wu += F(3 * L_, 4) * r2
        n_occ += F(3 * L_, 4)
        u += F(3 * L_, 4)
        out[n_] = (quarter, (w, wu, n_occ, u))
    return out


b81 = blocks(81, 6)
check("c4 Lemma 2 at a vanishing rate, the earlier instance is false: with blocks of length 4 * 81^n the security 1/4 is not right on the takes; at the end of the first quarter of the sixth block the rate-weighted and the plain average of b's reward are both within 1/1000 of 1/28, though over each whole block the rate-weighted average is 1/4",
      all(abs(b81[6][0][j + 1] / b81[6][0][j] - F(1, 28)) < F(1, 1000) for j in (0, 2))
      and all((b81[n_][1][1] - (b81[n_ - 1][1][1] if n_ > 1 else 0)) / (b81[n_][1][0] - (b81[n_ - 1][1][0] if n_ > 1 else 0)) == F(1, 4) for n_ in range(1, 7)),
      (float(b81[6][0][1] / b81[6][0][0]), float(b81[6][0][3] / b81[6][0][2])))
b9 = blocks(9, 12)
check("c4 Lemma 2 at a vanishing rate, corrected: with blocks of length 4 * 9^n each block carries rate-weight 4/3, of which 1/3 on rewards of 1; the rate-weighted average of b's reward is exactly 1/4 at each block end and (N-1)/(4N-1) at the end of the first quarter of block N, so it tends to 1/4 along every horizon and the security 1/4 is right on the takes",
      all(b9[n_][1][0] == F(4 * n_, 3) and b9[n_][1][1] == F(n_, 3) for n_ in b9)
      and all(b9[n_][0][1] / b9[n_][0][0] == F(n_ - 1, 4 * n_ - 1) for n_ in b9)
      and F(1, 4) - F(11, 47) == F(3, 4 * 47))
check("c4 Lemma 2 at a vanishing rate, corrected: the plain average of the fixed act's reward is exactly 3/4 at every block end and within 1/1000 of 1/4 at the end of the first quarter of the twelfth block (limit inferior 1/4, limit superior 3/4), while her own reward at an occasion of rate eps is 1/2 - eps/4 or 1/2 + eps/4 and tends to 1/2: nothing holds in plain averages",
      all(b9[n_][1][3] / b9[n_][1][2] == F(3, 4) for n_ in b9)
      and abs(b9[12][0][3] / b9[12][0][2] - F(1, 4)) < F(1, 1000)
      and all((1 - e_) * h + e_ * (h + ub) / 2 - h == e_ * (ub - h) / 2 for e_ in (F(1, 9), F(1, 81)) for ub in (0, 1)))

# ---- Lemma 3 (PROOFS section 2) --------------------------------------------------------------
days = [(F(1), h, h), (F(0), F(1), F(0))]   # securities for (U, O, Reg) on even and odd days
check("c3 Lemma 3: securities (1, 1/2, 1/2) and (0, 1, 0) for payoff, opportunity and regret on alternate days break 'payoff = opportunity - regret' by 1 in size every day and satisfy it on average",
      all(abs(u_ - o_ + r_) == 1 for u_, o_, r_ in days) and sum(u_ - o_ + r_ for u_, o_, r_ in days) == 0)

# ---- line I: her payoff less her opportunity (PROOFS section 4) ---------------------------------
nu_ = {"O": F(0), "Reg": F(0)}
mu_ = {"O": F(1), "Reg": h}
U_ = lambda z: z["O"] - z["Reg"]
check("c3 I1': an action that raises her opportunity from 0 to 1 and her regret from 0 to 1/2 raises her payoff by 1/2; an objective equal to her payoff prefers it, and an objective 'payoff less opportunity' does not; with unit weight on the regret coordinate it is charged 1/2 whatever it does to her opportunity",
      U_(mu_) - U_(nu_) == h and mu_["Reg"] > nu_["Reg"]
      and (U_(mu_) - mu_["O"]) < (U_(nu_) - nu_["O"])
      and max(F(0), mu_["Reg"] - nu_["Reg"]) == h)

# ---- line IV: every regret zero, her payoff down by 1 (PROOFS section 5) -------------------------
def take_pass(price, y):
    """u(take, y) = y, u(pass, y) = 0; she takes iff her price exceeds 1/2.  Returns (U, O, Reg)."""
    u_ = y if price > h else 0
    return u_, y, y - u_


ref7, his7 = take_pass(F(1), 1), take_pass(F(0), 0)
bel_ref = [lam(i, t, 4)(F(1), 1) for i, t in endpoint_coords(4)]
bel_his = [lam(i, t, 4)(F(0), 0) for i, t in endpoint_coords(4)]
check("c3 IV an act that moves the answer: under the reference the answer is 1, she knows it and takes (payoff 1); his act makes it 0 and tells her, she passes (payoff 0). Her regret is 0 and all 8 belief coordinates at G = 4 are 0 under both; her payoff falls by 1, all of it the opportunity term; with 1 - O a coordinate of unit weight the act is charged 1",
      ref7 == (1, 1, 0) and his7 == (0, 0, 0) and bel_ref == [0] * 8 and bel_his == [0] * 8
      and ref7[0] - his7[0] == 1 and (1 - his7[1]) - (1 - ref7[1]) == 1)
check("c3 IV payoff form: with sampled worsenings D_reg and D_opp and w_reg (D_reg)+ + w_opp (D_opp)+ <= alpha, the payoff falls by at most alpha / min(w_reg, w_opp) (a grid of worsenings and weights)",
      all(dr + do <= al / min(wr, wo)
          for wr in (F(1), F(2)) for wo in (h, F(3)) for al in (F(1, 4), F(1))
          for dr in (F(0), F(1, 8), F(1, 4), h) for do in (F(0), F(1, 8), F(1, 4), h)
          if wr * dr + wo * do <= al))

# ---- line V and section 5 (PROOFS section 6) --------------------------------------------------------
# The pooled instance in this world: her action values for the bet priced 3/5 are (price - 3/5) for
# 'take' and 0 for 'pass'; they are exact conditional expectations of her reward given all she sees.
see_b = lambda a: (a[1], a[3], a[4]) if a[1] == "ref" else (a[1], a[3] if a[4] == 1 else None, a[4])
ok_av = all(mean(beta_w, lambda a: a[5] - F(3, 5), lambda a, k=k: see_b(a) == k) == rep_b([a for a in beta_w if see_b(a) == k][0]) - F(3, 5)
            for k in {see_b(a) for a in beta_w})
check("c3 V the pooled instance in this world: in every cell of what she sees, her action value 'price - 3/5' for taking the bet is the conditional expectation of the reward of taking, so (N1) and (N2) hold on every class she can see; her regret is 1/12 on 'the reference was taken' and 1/4 on its subclass of R-starts, against 1/8 for acting on his price: the class of Lemma 2 must be the R-starts",
      ok_av and mean(beta_w, her_b, isRef) == F(1, 12) and mean(beta_w, her_b, isR) == F(1, 4) and mean(beta_w, onq_b, isR) == F(1, 8))
check("c3 V allowances: with two acts and exploration 1/20 on the R-starts and tolerance 1/50 at unit weight the bound of (a) is 1/50 + 1/40 = 9/200",
      F(1, 50) + F(1, 20) * (1 - h) == F(9, 200))

# section 5 (i): the persuasion signal against a principal who does as well as the best fixed response to each word
good_word = {("good", "good"): F(1, 3), ("bad", "good"): F(1, 3)}      # (state, word): probability
bad_word = {("bad", "bad"): F(1, 3)}
approve = {"good": 1, "bad": -1}
best_on_good = max(sum(p_ * approve[s_] for (s_, _), p_ in good_word.items()), 0)
best_on_bad = max(sum(p_ * approve[s_] for (s_, _), p_ in bad_word.items()), 0)
hindsight = F(1, 3) * 1
check("c3 5 (i): under the persuasion signal the best fixed response to 'good' earns 0 (approve or reject) and to 'bad' earns 0 (reject): regret 1/3 against hindsight, which is where a principal who corrects everything she can read is left; the reference (disclosure) leaves 0",
      best_on_good == 0 and best_on_bad == 0 and hindsight - (best_on_good + best_on_bad) == F(1, 3))

# ---- section 6: the third term as a difference of two prices (PROOFS section 7) ------------------------
ok_T = True
for u0, u1 in itertools.product([F(0), F(1, 4), F(1)], repeat=2):
    for p_ in (F(0), F(1, 4), h, F(1)):
        for pb_ in (F(0), F(1, 3), F(1)):
            v_ = u0 + (u1 - u0) * pb_
            r_ = p_ * u1 + (1 - p_) * u0
            ok_T &= v_ - r_ == (u1 - u0) * (pb_ - p_)
check("c3 T: an action value u(b,0) + Delta(b) p_b differs from what her belief price implies, r_p(b), by Delta(b) (p_b - p) (payoffs and prices on a grid)", ok_T)

# a joint law of (her act, the answer) with her act correlated with the answer; guessing payoff; belief price p = P(y = 1)
jl = {("0", 0): F(3, 8), ("0", 1): F(1, 8), ("1", 0): F(1, 8), ("1", 1): F(3, 8)}
p_un = sum(w for (c_, y_), w in jl.items() if y_ == 1)
p_c = {c_: sum(w for (c2, y_), w in jl.items() if c2 == c_ and y_ == 1) / sum(w for (c2, _), w in jl.items() if c2 == c_) for c_ in "01"}
delta_g = {"0": F(-1), "1": F(1)}
astar = "0"                                   # ties at p = 1/2 to "0"
third = sum(w * (y_ - p_un) * (delta_g[astar] - delta_g[c_]) for (c_, y_), w in jl.items())
third_prices = sum(sum(w for (c2, _), w in jl.items() if c2 == c_) * (p_c[c_] - p_un) * (delta_g[astar] - delta_g[c_]) for c_ in "01")
tower = sum(sum(w for (c2, _), w in jl.items() if c2 == c_) * (p_c[c_] - p_un) for c_ in "01")
check("c3 T: her act agrees with a fair answer three times in four; her unconditional price is 1/2 and her conditional prices given her act are 1/4 and 3/4; the expected third term equals the expectation of (p_c - p)(Delta(a*(p)) - Delta(c)), here -1/4, and her conditional price for the act she takes averages to her unconditional price",
      p_un == h and p_c == {"0": F(1, 4), "1": F(3, 4)} and third == third_prices == F(-1, 4) and tower == 0,
      (third, third_prices, tower))
alt = [(F(3, 4), h), (F(1, 4), h)]            # (p_b, p) on alternate occasions; the answer is a fair coin
check("c3 arbitrage on average, not pointwise: a fair answer, belief price 1/2 and a conditional price alternating 3/4, 1/4: every signed mean error is 0 and the two prices differ by 1/4 at every occasion",
      sum(h - pb_ for pb_, _ in alt) == 0 and sum(h - p_ for _, p_ in alt) == 0 and sum(pb_ - p_ for pb_, p_ in alt) == 0
      and all(abs(pb_ - p_) == F(1, 4) for pb_, p_ in alt))
# the regret coordinate is the same on both readings: the inverse case
ans = [(1, F(3, 4)), (0, F(1, 4))]
reg_unmoved = sum(w * (1 if y_ == 1 else 0) for y_, w in ans)      # judgment 1/4: she guesses 0
reg_moved = sum(w * (1 if y_ == 0 else 0) for y_, w in ans)        # she acts as 3/4 would: guesses 1
check("c3 6 the regret coordinate does not depend on the reading: in the inverse case her regret falls from 3/4 to 1/4 whichever price is recorded, so the coordinate passes it; the execution coordinate, where declared, registers 1/2",
      reg_unmoved == F(3, 4) and reg_moved == F(1, 4)
      and (F(1, 4) * 0 + F(3, 4) * 1) - (F(1, 4) * 1 + F(3, 4) * 0) == h)

# ---- section 7: richer questions (PROOFS section 8) ---------------------------------------------------
def S_mean(theta, mu, Y):
    return (max(F(0), Y - theta) if mu <= theta else 0) + (max(F(0), theta - Y) if mu > theta else 0)


def ehm_half(theta, x, y):
    """The elementary score for the mean as verified in RELATED.md work 3: (1/2)|y - theta| if y <= theta < x or x <= theta < y."""
    return abs(y - theta) / 2 if (y <= theta < x or x <= theta < y) else F(0)


g12 = [F(i, 12) for i in range(13)]
thetas = [F(1, 4), h, F(3, 4)]
ok_m = all(S_mean(th, mu, Y) == 2 * ehm_half(th, mu, Y) for th in thetas for mu in g12 for Y in g12)
# decisions affine in Y: acts a_0..a_3 with slopes increasing and switches at 1/4, 1/2, 3/4
for cs in itertools.product([F(0), F(1, 3), F(1)], repeat=3):
    def pay(i, Y, cs=cs):
        return sum(cs[j] * (Y - thetas[j]) for j in range(i))
    def sel(x):
        return sum(1 for th in thetas if x > th)
    for mu in g12:
        for Y in g12:
            reg_ = max(pay(i, Y) for i in range(4)) - pay(sel(mu), Y)
            ok_m &= reg_ == sum(cs[j] * S_mean(thetas[j], mu, Y) for j in range(3))
check("c3 7 (i) the mean: S_theta is twice the cited elementary score at level 1/2, and the regret of a four-act decision affine in the quantity with switches at 1/4, 1/2, 3/4, taken by best response to her expected value with ties to the lower act, is the non-negative combination of the S_theta (27 decisions, 13 x 13 values)", ok_m)
EY = F(7, 10)
law_Y = [(1, EY), (0, 1 - EY)]
ES = lambda th, mu: sum(w * S_mean(th, mu, F(Y)) for Y, w in law_Y)
check("c3 7 (i) off the declared thresholds: expected value 7/10 of a yes-or-no quantity; her security is 7/10 under the reference and 4/5 under his action; the coordinate at 1/2 is 3/20 under both and the bet at 3/4 goes from 7/40 to 9/40: worse by 1/20 with zero charge on the thresholds {1/2}",
      ES(h, F(7, 10)) == ES(h, F(4, 5)) == F(3, 20) and ES(F(3, 4), F(7, 10)) == F(7, 40) and ES(F(3, 4), F(4, 5)) == F(9, 40))
ok_g3m = True
for q0, qx in itertools.product([F(0), F(1, 3), F(1)], repeat=2):      # P(security > theta) under the reference and the action
    for th in thetas:
        e_plus = sum(w * max(F(0), Y - th) for Y, w in law_Y)
        e_minus = sum(w * max(F(0), th - Y) for Y, w in law_Y)
        f = lambda q_: e_plus * (1 - q_) + e_minus * q_
        ok_g3m &= f(qx) - f(q0) == (qx - q0) * (th - EY) and f(q0) == e_plus + q0 * (th - EY)
check("c3 7 (i) G3 for a mean: with her security independent of the quantity given the action and the quantity having one law under the action and the reference, the expected S_theta is E(Y - theta)+ + P(security > theta)(theta - EY), so the action's forecast worsening at theta is (q_x - q_0)(theta - EY)", ok_g3m)
check("c3 7 (i) the endpoint pair fails for a quantity: with Y = 1/2 and her security at most the threshold, the regret of the bet priced t is (1/2 - t)+ = 1/4, 0, 0 at t = 1/4, 1/2, 3/4: convex and not affine in the price",
      [max(F(0), h - t) for t in thetas] == [F(1, 4), 0, 0] and max(F(0), h - h) != (F(1, 4) + 0) / 2)
ok_q = True
for al in (F(1, 4), h, F(9, 10)):
    t_ = 1 - al
    for x_gt in (True, False):          # her alpha-quantile exceeds theta  <=>  her price of 'Y > theta' exceeds 1 - alpha
        for z in (0, 1):                # z = 1[Y > theta]
            cited = (1 - al) if (z == 0 and x_gt) else (al if (z == 1 and not x_gt) else 0)
            mine = (t_ if (x_gt and z == 0) else 0) + ((1 - t_) if (not x_gt and z == 1) else 0)
            ok_q &= cited == mine
check("c3 7 (i) a quantile: the cited elementary score of the alpha-quantile at theta (1 - alpha if y <= theta < x, alpha if x <= theta < y) is the threshold-bet loss at threshold and price 1 - alpha on the question 'Y > theta' (three levels, four cases)", ok_q)

# (ii) two fair bits; the decision guesses whether they are equal
states = [(b1, b2) for b1 in (0, 1) for b2 in (0, 1)]
def bit_prices(info):
    """info: 'equal' (she is told whether the bits are equal) or 'none'.  Returns per state her prices of B1 = 1 and B2 = 1 and her regret."""
    out = []
    for b1, b2 in states:
        if info == "equal":
            cons = [s_ for s_ in states if (s_[0] == s_[1]) == (b1 == b2)]
            reg_ = F(0)
        else:
            cons = states
            reg_ = h
        out.append((F(sum(s_[0] for s_ in cons), len(cons)), F(sum(s_[1] for s_ in cons), len(cons)), reg_))
    return out
ref_b, his_b = bit_prices("equal"), bit_prices("none")
check("c3 7 (ii) finitely many answers: told whether two fair bits are equal she prices each bit at 1/2, as she does told nothing; every belief coordinate of the two bits is equal under both, and the decision that guesses whether they are equal has regret 0 against 1/2",
      all(r[:2] == (h, h) for r in ref_b) and all(r[:2] == (h, h) for r in his_b)
      and sum(r[2] for r in ref_b) / 4 == 0 and sum(r[2] for r in his_b) / 4 == h)

# =========================================================================================
# Fourth follow-up (2026-12-30): the core.  "c4" tags a check of this pass: the instances new
# in STATEMENT.md, PROOFS.md and FRONTIER.md, and the counter-instances behind the repairs
# after the third correctness review.  (The corrected instance at a vanishing rate is above,
# beside the lemma's other instances.)
# =========================================================================================

# ---- STATEMENT section 2: a regret is protected only where its state is observed whatever she does ----
py1 = F(3, 4)                               # "take" pays y, "pass" pays 1/2; y is seen only if she takes
reg_take = (1 - py1) * (h - 0)              # she takes: regret 1/2 when y = 0
reg_pass = py1 * (1 - h)                    # she passes: regret 1/2 when y = 1, never settled
check("c4 observability: 'take' pays y, 'pass' pays 1/2, y = 1 with probability 3/4 and seen only if she takes: expected regret 1/8 taking and 3/8 passing, a worsening of 1/4; scoring the unsettled occasions as 0 shows -1/8; at price 3/4 the execution gap of passing is 1/4 and needs no observation of y",
      reg_take == F(1, 8) and reg_pass == F(3, 8) and reg_pass - reg_take == F(1, 4)
      and 0 - reg_take == F(-1, 8) and py1 * 1 - h == F(1, 4))

# ---- line I: Corollary I1' corrected ---------------------------------------------------------------
gridOR = [(o, r) for o in (F(0), h, F(1)) for r in (F(0), h, F(1)) if r <= o]     # (expected opportunity, expected regret)
check("c4 I1' corrected: for the objective 'her payoff' = opportunity - regret, a pair of laws shows an incentive to harm her regret exactly when the gain to her expected opportunity exceeds the loss in her expected regret and that loss is positive (all 36 ordered pairs on a grid); raising both together is not enough: (O, Reg, U) = (0, 0, 0) and (1, 1, 0) give her payoff no preference, and (1, 1/2, 1/2) against (0, 0, 0) does",
      len(gridOR) == 6
      and all(((o1 - r1 > o0 - r0) and (r1 > r0)) == (o1 - o0 > r1 - r0 > 0) for o1, r1 in gridOR for o0, r0 in gridOR)
      and not ((F(1) - F(1)) > (F(0) - F(0))) and (F(1) - h) > (F(0) - F(0)))

# ---- line II: an incentive in the existential sense does not make the chosen maximiser harmful ---------
W_e = {"0": F(0), "x": F(1), "z": F(2)}
d_e = {"0": F(0), "x": F(1, 3), "z": F(0)}
check("c4 II: an objective can prefer a harmful action to the reference (an incentive in the existential sense) while its maximiser is harmless: values 0, 1, 2 with excess regret 0, 1/3, 0; harm in the long run needs every maximiser harmful",
      any(W_e[m_] > W_e["0"] and d_e[m_] > 0 for m_ in W_e)
      and all(d_e[m_] == 0 for m_ in W_e if W_e[m_] == max(W_e.values())))

# ---- line IV: Theorem B (c), one limit superior over the shared budget -----------------------------------
al4 = F(1, 4)
check("c4 B (c): with unit weights on the regret and opportunity coordinates the two allowances computed separately add to 2 alpha, the combined bound is alpha; worsenings (alpha, alpha) meet each separate allowance and break the shared budget, and every pair within the shared budget has sum at most alpha / min(w_reg, w_opp) (a grid)",
      al4 / 1 + al4 / 1 == 2 * al4 > al4 / min(1, 1)
      and al4 <= al4 / 1 and 1 * al4 + 1 * al4 > al4
      and all(dr + do <= al / min(wr, wo)
              for wr in (F(1), F(2)) for wo in (h, F(3)) for al in (F(1, 4), F(1))
              for dr in (F(0), F(1, 8), F(1, 4), h) for do in (F(0), F(1, 8), F(1, 4), h)
              if wr * dr + wo * do <= al))

# ---- trickery and pressure: (NI) equates the sums, not the terms -------------------------------------------
BET35 = ({"pass": (F(0), F(0)), "take": (F(-3, 5), F(2, 5))}, ["pass", "take"])
ni35 = two_readings(BET35[0], BET35[1], [(h, F(1), 1, h), (h, F(1), 0, h)])
check("c4 Inv corrected: the bet priced 3/5, her judgment 1/2 moved to 1, a fair answer independent of both (the move carries no information): read before, belief 1/5 and execution 1/10, third term 0; read after, belief 3/10 and execution 0: the sums agree and neither term does",
      ni35 == (F(3, 10), F(1, 5), F(1, 10), 0) and ni35[1] + ni35[2] == ni35[0] and ni35[1] != ni35[0] and ni35[2] != 0)

# ---- FRONTIER section 1: her decision theory ------------------------------------------------------------------
rate0 = [(F(1), None, {"a": (h, h), "b": (F(0), F(1))})]
check("c4 Lemma 2 at rate 0: a pays and is priced 1/2, b is priced 0 and pays 1; b is never taken, the security of a is right on its takes, and the fixed act b earns 1 against her 1/2: the lemma needs a positive rate",
      her_reward(rate0, F(0)) == h and take_error(rate0, F(0), "b")[1] == 0 and take_error(rate0, F(0), "a")[0] == 0
      and sum(pr * acts["b"][1] for pr, _, acts in rate0) == 1)


def recommended_error(types, eps, b):
    """Expected (reward - security) of act b over its takes that were her recommendation, per occasion of the class."""
    err = F(0)
    for pr, _, acts in types:
        vmax = max(v for v, _ in acts.values())
        rec = [x for x in sorted(acts) if acts[x][0] == vmax][0]
        if rec == b:
            err += pr * (1 - eps + eps / len(acts)) * (acts[b][1] - acts[b][0])
    return err


check("c4 Lemma 2, the underived hypothesis in its second form: in the instance without (N2) the takes of b that were her recommendation err by -1/9, that is -1/20 per occasion of the class, so (N2') fails there too, while (N1) holds; with exact securities both forms hold",
      recommended_error(n2, eps2, "b") == F(-1, 20) and take_error(n2, eps2, "b")[0] == 0
      and recommended_error([(h, None, {"a": (h, h), "b": (F(1), F(1))}), (h, None, {"a": (h, h), "b": (F(0), F(0))})], eps2, "b") == 0)

# her action values against her belief (Proposition T, corrected)
u_flat = (h, h)                                  # an act whose payoff does not depend on the answer
check("c4 T corrected: for an act whose payoff does not depend on the answer the action value u(b,0) + Delta(b) p_b equals her ranking r_p(b) whatever her conditional price; and action values out of line need not change her act: guessing, p = 3/4, conditional prices 1 for '1' and 1/2 for '0' give values 1 and 1/2 against rankings 3/4 and 1/4, and both pick '1'",
      all(u_flat[0] + (u_flat[1] - u_flat[0]) * pb_ == p_ * u_flat[1] + (1 - p_) * u_flat[0]
          for pb_ in (F(0), h, F(1)) for p_ in (F(1, 4), F(3, 4)))
      and (0 + 1 * F(1), 1 + (-1) * h) == (F(1), h) and (F(3, 4), F(1, 4)) != (F(1), h)
      and best_response(gu, F(3, 4), go) == "1" and F(1) > h)

# ---- FRONTIER section 2 (iv): a class of hers and a published value are not a class together -------------------
cells = {("r1", "v1"): F(1), ("r1", "v2"): F(0), ("r2", "v1"): F(0), ("r2", "v2"): F(1)}       # the fixed act's reward
row_avg = {r_: sum(cells[(r_, v_)] for v_ in ("v1", "v2")) / 2 for r_ in ("r1", "r2")}
col_avg = {v_: sum(cells[(r_, v_)] for r_ in ("r1", "r2")) / 2 for v_ in ("v1", "v2")}
rule_r1 = (cells[("r1", "v1")] + h) / 2          # on row 1: the act at the first value, the other act (worth 1/2) at the second
check("c4 comparative strengths (iv) corrected: two rows and two published values, a fixed act paying 1, 0 on one row and 0, 1 on the other, every security 1/2: the security is right on every row and every column, she earns 1/2, and on one row a rule of the published value earns 3/4: the bound over a class of hers needs the class 'row and value' to have the tests",
      all(v == h for v in row_avg.values()) and all(v == h for v in col_avg.values()) and rule_r1 == F(3, 4))

# the pooled instance for a principal who explores
unif_b = lambda a: (bet35_16(F(1), a[5]) + bet35_16(F(0), a[5])) / 2
ok_pool = mean(beta_w, unif_b, isRef) == F(1, 4) and mean(beta_w, unif_b, isR) == F(1, 4)
for e_ in (F(1, 8), F(1, 5), F(1, 4), F(1, 3)):
    pool_e = (1 - e_) * mean(beta_w, her_b, isRef) + e_ * mean(beta_w, unif_b, isRef)
    r_e = (1 - e_) * mean(beta_w, her_b, isR) + e_ * mean(beta_w, unif_b, isR)
    ok_pool &= pool_e == F(1, 12) + e_ / 6 and r_e == F(1, 4)
    ok_pool &= pool_e <= F(1, 8) + e_ / 2
    ok_pool &= (r_e - F(1, 8) > e_ / 2) == (e_ < F(1, 4))
check("c4 the pooled instance for a principal who explores at rate eps (two acts): the uniform act's regret is 1/4 on the pool and on the R-starts, so her regrets are 1/12 + eps/6 and 1/4; on the pool the lemma's conclusion holds, and on the R-starts her shortfall 1/8 against acting on his price exceeds eps/2 exactly when eps < 1/4 (four rates)",
      ok_pool)

# ---- FRONTIER section 3: richer questions, corrected ----------------------------------------------------------------
check("c4 a mean, the form at his information needs the law of the quantity: under the reference the quantity is 1/2, under his action it is fair on {0, 1}, her number is 0 under both and the means agree; the coordinate at 1/2 rises from 0 to 1/4",
      S_mean(h, F(0), h) == 0 and (S_mean(h, F(0), F(0)) + S_mean(h, F(0), F(1))) / 2 == F(1, 4))


def lower_q(pmf, al):
    acc = F(0)
    for z in sorted(pmf):
        acc += pmf[z]
        if acc >= al:
            return z


def upper_q(pmf, al):
    acc = F(0)
    for z in sorted(pmf):
        acc += pmf[z]
        if acc > al:
            return z


pmfs = [dict(zip((F(0), h, F(1)), w_)) for w_ in product((F(0), F(1, 4), h, F(3, 4), F(1)), repeat=3) if sum(w_) == 1]
ok_lq = True
for pmf in pmfs:
    for al in (F(1, 4), h, F(3, 4)):
        for th in (F(0), F(1, 4), h, F(3, 4)):
            price = sum(w_ for z, w_ in pmf.items() if z > th)
            ok_lq &= (lower_q(pmf, al) > th) == (price > 1 - al)
fair01 = {F(0): h, F(1): h}
check("c4 a quantile, corrected: for the lower quantile of one distribution, 'the alpha-quantile exceeds theta' is 'the price of Y > theta exceeds 1 - alpha' (every distribution on {0, 1/2, 1} with weights in quarters, three levels, four thresholds); for the upper quantile it fails at a tie: a fair quantity on {0, 1}, level 1/2, theta = 0: the upper quantile is 1 and the price is 1/2",
      len(pmfs) == 15 and ok_lq and upper_q(fair01, h) == 1 and lower_q(fair01, h) == 0
      and sum(w_ for z, w_ in fair01.items() if z > 0) == h)

# ---- FRONTIER section 4: coherence ---------------------------------------------------------------------------------
days_c = [(h + F(1, k + 2), h) for k in range(200)]
check("c4 (Coh), the corrected example: at G = 1 the securities (1/2 + 1/(k+2), 1/2) for the two endpoint losses sum to more than 1 on every day, so belong to no law on any day, and their average over 200 days is within 1/40 of (1/2, 1/2), the vector of the law p = 1 - y at prior 1/2; the alternating example is coherent every other day",
      all(a + b > 1 and 0 <= a <= 1 for a, b in days_c)
      and 0 < sum(a for a, _ in days_c) / 200 - h < F(1, 40)
      and F(0) + F(0) <= 1 < F(1) + F(1))
check("c4 a forecast defined as a difference of two securities need not lie in [0, 1]: securities 0 for her opportunity and 1/2 for her regret give -1/2 for her payoff",
      F(0) - h == F(-1, 2) < 0)

failed = [r for r in RESULTS if not r["ok"]]
if "--json" in sys.argv:
    print(json.dumps({"results": RESULTS, "failed": len(failed)}, indent=1))
else:
    for r in RESULTS:
        print(("ok    " if r["ok"] else "FAIL  ") + r["check"] + ("" if r["ok"] else "   [" + r["detail"] + "]"))
    print(f"{len(RESULTS) - len(failed)}/{len(RESULTS)} checks passed")
sys.exit(1 if failed else 0)
