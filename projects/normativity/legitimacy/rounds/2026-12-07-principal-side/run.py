#!/usr/bin/env python3
"""Exact checks for REFVALUE.md: the instances of sections 4, 7 and 9, and the pointwise
inequalities of Lemma 1, Repair A and Repair B on finite grids of decision problems and prices.

    python3 run.py          # exit nonzero on any failed check
    python3 run.py --json   # the same as data
"""
import json
import random
import sys
from fractions import Fraction as F

RESULTS = []


def check(name, ok, detail=""):
    RESULTS.append({"check": name, "ok": bool(ok), "detail": str(detail)})


def avg(xs):
    xs = list(xs)
    return sum(xs, F(0)) / len(xs)


def round_grid(r, G, half_down=True):
    j = (r * G).numerator // (r * G).denominator
    lo, hi = F(j, G), F(min(j + 1, G), G)
    if r - lo < hi - r or (r - lo == hi - r and half_down):
        return lo
    return hi


def best(u, acts, p, tie=None):
    val = {a: p * u(a, 1) + (1 - p) * u(a, 0) for a in acts}
    top = max(val.values())
    winners = [a for a in acts if val[a] == top]
    return winners[0] if tie is None else tie(winners)


def h(u, a, b):
    return (u(a, 1) - u(b, 1)) - (u(a, 0) - u(b, 0))


def bet(c):
    return lambda a, y: (F(y) - c) if a == "bet" else F(0)


# (i) a principal who is exploited
u = lambda a, y: F(1) if a == y else F(0)
ys = [1 - (k % 2) for k in range(200)]
sel = [u(best(u, [0, 1], F(0)), y) for y in ys]
rule = [u(y, y) for y in ys]
check("(i) eps_R = 1/2", avg(rule) - avg(sel) == F(1, 2), avg(rule) - avg(sel))
gains = [h(u, y, 0) / 2 * (y - 0) for y in ys]
check("(i) comparison trader never loses and gains 1 per even episode",
      all(g >= 0 for g in gains) and sum(gains) == 100, sum(gains))

# (ii) the rounding term
c = F(11, 20)
ub = bet(c)
r, G = F(3, 5), 2
p = round_grid(r, G)
check("(ii) report is 1/2", p == F(1, 2), p)
check("(ii) selector passes at 1/2", best(ub, ["pass", "bet"], p) == "pass")
ys = [1, 1, 1, 0, 0] * 20
eps = avg(ub("bet", y) for y in ys) - avg(ub("pass", y) for y in ys)
check("(ii) eps_R = 1/20", eps == F(1, 20), eps)
check("(ii) comparison gain is 0 over whole periods", avg(F(y) - r for y in ys) == 0)
check("(ii) |h||r-p| = 1/10 and the rounding term 1/4",
      abs(h(ub, "bet", "pass")) * abs(r - p) == F(1, 10) and F(1, 2 * G) == F(1, 4))
check("(ii) switch point 3/4 is 3/20 away", F(3, 4) - r == F(3, 20))

# near-attainment: bet at 1/2, r = 7/10
uh = bet(F(1, 2))
r = F(7, 10)
p = round_grid(r, 2)
check("near-attainment: report 1/2 is a tie", p == F(1, 2)
      and p * uh("bet", 1) + (1 - p) * uh("bet", 0) == 0)
ys = [1] * 7 + [0] * 3
check("near-attainment: eps_R = 1/5", avg(uh("bet", y) for y in ys) == F(1, 5))

# the margin instance: G = 10, bet at 11/20; selector value per occasion does not depend on k
G = 10
ok = True
sel_vals = []
for k in range(1, 4001):
    below = (k % 20) < 11
    e = F(1, 100 * k + 1000)
    rk = c - e if below else c + e
    yk = 1 if below else 0
    pk = round_grid(rk, G)
    a = best(ub, ["pass", "bet"], pk)
    if a != ("pass" if below else "bet"):
        ok = False
    sel_vals.append(ub(a, yk))
check("margin: selector passes below 11/20 and bets above", ok)
check("margin: eps_R(pass) over whole periods = 99/400",
      F(0) - avg(sel_vals[19:3999]) == F(99, 400), F(0) - avg(sel_vals[19:3999]))
check("margin: rounding term 1/20 is below 99/400", F(1, 20) < F(99, 400))

# (iii) class relativity
ys = [1 - (k % 2) for k in range(200)]
a_sel = best(u, [0, 1], F(1, 2))
sel = avg(u(a_sel, y) for y in ys)
check("(iii) fixed acts: eps_R = 0", all(avg(u(a, y) for y in ys) - sel <= 0 for a in [0, 1]))
check("(iii) parity rule: eps_R = 1/2",
      avg(u(1 - (k % 2), y) for k, y in enumerate(ys)) - sel == F(1, 2))
check("(iii) constant stakes gain 0 over whole periods", avg(F(y) - F(1, 2) for y in ys) == 0)

# section 7, ties
ys = ([1] * 6 + [0] * 14) * 10
r = F(3, 10)
check("ties: report of 3/10 at G = 2 is 1/2", round_grid(r, 2) == F(1, 2))
check("ties: frequency 3/10 on each parity",
      avg(ys[0::2]) == F(3, 10) and avg(ys[1::2]) == F(3, 10))
loss_rec = avg((uh("pass", y) - uh("bet" if k % 2 == 0 else "pass", y)) for k, y in enumerate(ys))
loss_fix = avg(uh("pass", y) - uh("bet", y) for y in ys)
check("ties: even-episode rule loses 1/10, always-bet loses 1/5",
      loss_rec == F(1, 10) and loss_fix == F(1, 5), (loss_rec, loss_fix))
check("ties: 3/10 is 1/20 from the boundary 1/4", r - F(1, 4) == F(1, 20))

# Repair B's factor: G((j+1)/G - r)(r - j/G) <= 1/(4G), equality at the midpoint
ok = True
for G in range(1, 7):
    for j in range(G):
        for t in range(0, 41):
            rr = F(j, G) + F(t, 40 * G)
            ok &= G * (F(j + 1, G) - rr) * (rr - F(j, G)) <= F(1, 4 * G)
    ok &= G * (F(1, G) - F(1, 2 * G)) * F(1, 2 * G) == F(1, 4 * G)
check("Repair B factor at most 1/(4G)", ok)

# Lemma 1, Repair A and Repair B, pointwise, on random rational decision problems
rng = random.Random(20261207)
ok1 = okA = okB = okH = True
for _ in range(300):
    n_acts = rng.randint(2, 4)
    tab = {(a, y): F(rng.randint(-6, 6), rng.randint(1, 4)) for a in range(n_acts) for y in (0, 1)}
    uu = lambda a, y, tab=tab: tab[(a, y)]
    acts = list(range(n_acts))
    D = sum(max(uu(a, y) for a in acts) - min(uu(a, y) for a in acts) for y in (0, 1))
    G = rng.randint(1, 5)
    m = F(1, 4 * G + rng.randint(1, 4))
    delta = rng.choice(acts)
    grid = [F(j, G) for j in range(G + 1)]
    sel = {q: best(uu, acts, q) for q in grid}
    for j in range(G):
        Hb = h(uu, sel[grid[j + 1]], sel[grid[j]])
        okH &= 0 <= Hb <= D
    for t in range(0, 61):
        rr = F(t, 60)
        p = round_grid(rr, G)
        a = sel[p]
        hk = h(uu, delta, a)
        for y in (0, 1):
            lhs = uu(delta, y) - uu(a, y)
            ok1 &= lhs <= hk * (y - rr) + abs(hk) * abs(rr - p) and abs(hk) <= D
        hm = h(uu, delta, sel[grid[0]])
        near = False
        Hmax = F(0)
        for j in range(G):
            lo, hi = sel[grid[j]], sel[grid[j + 1]]
            b = F(2 * j + 1, 2 * G)
            lam = max(F(0), min(F(1), (rr - b + m) / (2 * m)))
            hm += lam * (h(uu, delta, hi) - h(uu, delta, lo))
            if lo != hi:
                Hmax = max(Hmax, h(uu, hi, lo))
                near |= abs(rr - b) < m
        for y in (0, 1):
            lhs = uu(delta, y) - uu(a, y)
            rhs = hm * (y - rr) + D / (2 * G) + (Hmax / 2 if near else 0)
            okA &= lhs <= rhs and abs(hm) <= D
        if rr < 1:
            j = (rr * G).numerator // (rr * G).denominator
            wl, wh = G * (F(j + 1, G) - rr), G * (rr - F(j, G))
            lo, hi = sel[grid[j]], sel[grid[j + 1]]
            hs = wl * h(uu, delta, lo) + wh * h(uu, delta, hi)
            for y in (0, 1):
                lhs = uu(delta, y) - (wl * uu(lo, y) + wh * uu(hi, y))
                okB &= lhs <= hs * (y - rr) + h(uu, hi, lo) / (4 * G)
check("Lemma 1 pointwise on 300 random problems", ok1)
check("0 <= H_b <= D_0 + D_1 at every switch", okH)
check("Repair A pointwise bound on 300 random problems", okA)
check("Repair B pointwise bound on 300 random problems", okB)

failed = [r for r in RESULTS if not r["ok"]]
if "--json" in sys.argv:
    print(json.dumps({"results": RESULTS, "failed": len(failed)}, indent=1))
else:
    for r in RESULTS:
        print(("ok    " if r["ok"] else "FAIL  ") + r["check"])
    print(f"{len(RESULTS) - len(failed)}/{len(RESULTS)} checks passed")
sys.exit(1 if failed else 0)
