#!/usr/bin/env python3
"""Exact checks for REFVALUE.md and FIT.md: every exact number of both, and the pointwise
bounds (Lemmas 1 and 2, Repair A, Proposition C, Proposition 8) on finite grids of decision problems.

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
check("Proposition N, a sequence with r -> b and <y> -> 11/20: selector passes below b, bets above", ok)
check("Proposition N, that sequence: eps_R(pass) over whole periods = 99/400",
      F(0) - avg(sel_vals[19:3999]) == F(99, 400), F(0) - avg(sel_vals[19:3999]))
check("Proposition N: rounding term 1/20 is below 99/400", F(1, 20) < F(99, 400))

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

# ---- first follow-up: section 3, (RC) is needed
u01 = lambda a, y: F(1) if a == y else F(0)
# G = 1, r = 1/2: report 0 or 1 with probability 1/2, answer the opposite of the drawn act
w = {0: F(1, 2), 1: F(1, 2)}
mix = sum(w[a] * u01(a, 1 - a) for a in (0, 1))  # mixture's utility at the realised answer
check("(RC) G=1: realised utility 0", all(u01(a, 1 - a) == 0 for a in (0, 1)))
check("(RC) G=1: mixture utility 1/2 at each realised answer",
      all(w[0] * u01(0, 1 - d) + w[1] * u01(1, 1 - d) == F(1, 2) for d in (0, 1)))
# G = 2, r = 1/3: cell [0, 1/2], a*(0) = 0, a*(1/2) = 1 (tie broken to 1)
G, r = 2, F(1, 3)
wl, wh = G * (F(1, 2) - r), G * (r - 0)
check("(RC) G=2: weights 1/3, 2/3 and calibrated", (wl, wh) == (F(1, 3), F(2, 3)) and wl == r)
real_fixed0 = wh  # act 0 earns when y = 0, i.e. when the draw gives 1/2 (act 1)
mix_avg = wl * wh + wh * wl  # y=1 w.p. wl, mixture puts wh on act 1; y=0 w.p. wh, wl on act 0
H_rc = h(u01, 1, 0)
check("(RC) G=2: fixed act 0 earns 2/3 against realised 0, above H/(4G) = 1/4",
      real_fixed0 == F(2, 3) and H_rc / (4 * G) == F(1, 4) and real_fixed0 > F(1, 4))
check("(RC) G=2: mixture 4/9, gain 2/9 <= 1/4",
      mix_avg == F(4, 9) and real_fixed0 - mix_avg == F(2, 9) and F(2, 9) <= F(1, 4))

# ---- section 4, quadratic regularisation
from itertools import combinations


def proj(x):
    K = len(x)
    tau = max((sum((x[a] for a in S), F(0)) - 1) / len(S)
              for n in range(1, K + 1) for S in combinations(range(K), n))
    return [max(F(0), xi - tau) for xi in x]


def proj_sort(x):
    s = sorted(x, reverse=True)
    acc, tau = F(0), None
    for i, si in enumerate(s):
        acc += si
        t = (acc - 1) / (i + 1)
        if si - t > 0:
            tau = t
    return [max(F(0), xi - tau) for xi in x]


rng = random.Random(7)
okP = okKKT = okTheta = okC = okLip = True
for _ in range(200):
    n_acts = rng.randint(2, 5)
    tab = {(a, y): F(rng.randint(-6, 6), rng.randint(1, 4)) for a in range(n_acts) for y in (0, 1)}
    theta = F(1, rng.randint(1, 8))
    delta = rng.randrange(n_acts)
    slope2 = sum((tab[(a, 1)] - tab[(a, 0)]) ** 2 for a in range(n_acts))
    prev = None
    for t in range(0, 21):
        rr = F(t, 20)
        v = [(1 - rr) * tab[(a, 0)] + rr * tab[(a, 1)] for a in range(n_acts)]
        s = proj([vi / theta for vi in v])
        okP &= s == proj_sort([vi / theta for vi in v]) and sum(s) == 1 and min(s) >= 0
        lam = [v[a] - theta * s[a] for a in range(n_acts) if s[a] > 0]
        okKKT &= len(set(lam)) == 1 and all(v[a] <= lam[0] for a in range(n_acts) if s[a] == 0)
        val = sum(si * vi for si, vi in zip(s, v))
        okTheta &= val >= max(v) - theta / 2
        hs = (tab[(delta, 1)] - sum(s[a] * tab[(a, 1)] for a in range(n_acts))) - \
             (tab[(delta, 0)] - sum(s[a] * tab[(a, 0)] for a in range(n_acts)))
        eta = max(v) - val
        for y in (0, 1):
            lhs = tab[(delta, y)] - sum(s[a] * tab[(a, y)] for a in range(n_acts))
            okC &= lhs <= eta + hs * (y - rr)
        if prev is not None:
            d2 = sum((a - b) ** 2 for a, b in zip(s, prev))
            okLip &= d2 * theta ** 2 <= F(1, 400) * slope2
        prev = s
check("quadratic response: subset formula equals sorting projection, on the simplex", okP)
check("quadratic response: optimality conditions hold exactly", okKKT)
check("quadratic response: within theta/2 of best", okTheta)
check("Proposition C pointwise bound with eta the shortfall", okC)
check("quadratic response: Lipschitz bound |r - r'| |u(.,1) - u(.,0)| / theta", okLip)

# ---- section 5, tapered stake instance
xs = [F(j, 10) for j in range(11)]
uq = lambda j, y: 2 * xs[j] * y - xs[j] ** 2
p5 = round_grid(F(19, 20), 10, half_down=False)
sel5 = best(uq, range(11), p5)
D5 = sum(max(uq(j, y) for j in range(11)) - min(uq(j, y) for j in range(11)) for y in (0, 1))
gap5 = uq(0, 0) - uq(sel5, 0)
H5 = h(uq, 10, 9)
check("tapered: 19/20 reported 1, selector a_10, gap 1",
      p5 == 1 and sel5 == 10 and gap5 == 1, (p5, sel5, gap5))
check("tapered: D_0 + D_1 = 2, rounding 1/10, H_j = 1/5, so 1/10 + 1/5 < 1 <= 1/10 + 2",
      D5 == 2 and D5 / 20 == F(1, 10) and H5 == F(1, 5)
      and D5 / 20 + H5 < gap5 <= D5 / 20 + D5)

# ---- Proposition N
b = F(11, 20)
okN1 = okN3 = True
for t in range(0, 401):
    rr = F(t, 400)
    y = 1 if rr < b else 0
    okN1 &= (b - rr) * (y - rr) >= min(b, 1 - b) * abs(rr - b)
    a = best(ub, ["pass", "bet"], round_grid(rr, 10, half_down=False))
    okN3 &= (a == "bet") == (y == 0)
check("N.1: (b - r)(y - r) >= min(b, 1 - b)|r - b| on a grid of prices", okN1)
check("N.3: with midpoints up the selector bets exactly when y = 0", okN3)
check("N.3: passing beats the selector by b(1 - b) = 99/400 against 1/20",
      b * (1 - b) == F(99, 400) and F(0) - (-(F(11, 20)) * (1 - b)) == F(99, 400)
      and F(1, 20) < F(99, 400))
check("section 6: the rule 'bet iff r < b' earns 99/400 and beats the selector by 99/200",
      (1 - c) * b == F(99, 400) and (1 - c) * b + F(99, 400) == F(99, 200))
whalf = 10 * (b - F(1, 2))
check("N: randomised report at r = b has w_hi = 1/2, mixture average w_hi(b - 11/20) = 0",
      whalf == F(1, 2) and whalf * (b - F(11, 20)) == 0)

# ---- section 10, several answers
from math import comb


def freud(pi, G):
    K = len(pi)
    cum = [sum(pi[:j + 1], F(0)) * G for j in range(K - 1)]
    fl = [q.numerator // q.denominator for q in cum]
    ph = [q - f for q, f in zip(cum, fl)]
    order = sorted(range(K - 1), key=lambda j: (-ph[j], -j))
    phs = [ph[j] for j in order] + [F(0)]
    vs, ws, v = [list(fl)], [1 - phs[0] if K > 1 else F(1)], list(fl)
    for s_, j in enumerate(order):
        v[j] += 1
        vs.append(list(v))
        ws.append(phs[s_] - phs[s_ + 1])
    pts = [tuple(F(([0] + vc + [G])[i + 1] - ([0] + vc + [G])[i], G) for i in range(K)) for vc in vs]
    return [(p, w_) for p, w_ in zip(pts, ws) if w_ > 0], cum


def hat(z):
    return max(F(0), 1 - max([F(0)] + z) + min([F(0)] + z))


rng = random.Random(11)
okL1 = okFw = okHat = okM = True
for _ in range(300):
    K = rng.randint(2, 4)
    G = rng.randint(1, 5)
    raw = [F(rng.randint(0, 20), 20) for _ in range(K)]
    pi = proj(raw)
    okL1 &= sum(abs(a - b_) for a, b_ in zip(raw, pi)) == abs(sum(raw) - 1)
    pw, cum = freud(pi, G)
    okFw &= sum(w_ for _, w_ in pw) == 1 and all(min(p) >= 0 and sum(p) == 1 for p, _ in pw)
    okFw &= [sum(w_ * p[i] for p, w_ in pw) for i in range(K)] == pi
    okFw &= all(abs(p[i] - pi[i]) < F(2, G) for p, _ in pw for i in range(K))
    for p, w_ in pw:
        vc = [sum(p[:j + 1], F(0)) * G for j in range(K - 1)]
        okHat &= hat([a - b_ for a, b_ in zip(cum, vc)]) == w_
    n_acts = rng.randint(2, 4)
    tab = {(a, y): F(rng.randint(-6, 6), rng.randint(1, 4)) for a in range(n_acts) for y in range(K)}
    Dy = [max(tab[(a, y)] for a in range(n_acts)) - min(tab[(a, y)] for a in range(n_acts))
          for y in range(K)]
    delta = rng.randrange(n_acts)
    selK = {}
    for p, _ in pw:
        vals = [sum(p[y] * tab[(a, y)] for y in range(K)) for a in range(n_acts)]
        selK[p] = vals.index(max(vals))
    g = [sum(w_ * (tab[(delta, y)] - tab[(selK[p], y)]) for p, w_ in pw) for y in range(K)]
    for yk in range(K):
        rhs = sum(g[y] * ((1 if y == yk else 0) - raw[y]) for y in range(K)) \
            + max(Dy) * abs(sum(raw) - 1) + 2 * sum(Dy) / G
        okM &= g[yk] <= rhs
check("projection: |r - pi|_1 = |sum r - 1| for prices in [0, 1]", okL1)
check("Kuhn weights: non-negative, sum 1, mean pi, vertices on the simplex grid within 2/G", okFw)
check("Kuhn weights equal the hat function max(0, 1 - max(0, z) + min(0, z))", okHat)
check("randomised several-answer bound with incoherence and 2 sum D_y / G", okM)
check("r = (1, 1): projection (1/2, 1/2), incoherence 1",
      proj([F(1), F(1)]) == [F(1, 2), F(1, 2)] and abs(F(2) - 1) == 1)
check("simplex grid for K = 4, G = 10 has 286 points; 2^d joint atoms",
      comb(10 + 4 - 1, 3) == 286 and 2 ** 2 == 4)

# ---- section 11, instance (ii) randomised and instance (iii) accounts
r, G = F(3, 5), 2
wh = G * (r - F(1, 2))
eps_mix = (1 - wh) * (r - c)
check("(ii) and FIT.md §1, randomised: w_hi = 1/5, eps_R = 1/25 within 2/25 and 1/8",
      wh == F(1, 5) and eps_mix == F(1, 25) and G * (1 - r) * (r - F(1, 2)) * 1 == F(2, 25)
      and eps_mix <= F(2, 25) <= F(1, 8))
ys = [1 - (k % 2) for k in range(200)]
part, okb = F(0), True
for y in ys:
    part += F(y) - F(1, 2)
    okb &= part in (F(1, 2), F(0))
even_acct = sum(F(y) - F(1, 2) for y in ys[0::2])
check("(iii) one account: partial sums alternate 1/2, 0; two accounts: the even one gains 1/2 each time",
      okb and even_acct == 50)

# ---- section 13, no expected net update is not enough
check("own lights: expected later price 1/2; acting on it earns 0, a fixed act 1/2, expected gain 3/4",
      F(1, 2) * F(1, 4) + F(1, 2) * F(3, 4) == F(1, 2)
      and u01(0, 1) == 0 and u01(1, 0) == 0
      and F(1, 2) * u01(1, 1) + F(1, 2) * u01(1, 0) == F(1, 2)
      and F(1, 2) * h(u01, 1, 0) * (1 - F(1, 4)) + F(1, 2) * h(u01, 1, 1) * (0 - F(3, 4)) == F(3, 4))

failed = [r for r in RESULTS if not r["ok"]]
if "--json" in sys.argv:
    print(json.dumps({"results": RESULTS, "failed": len(failed)}, indent=1))
else:
    for r in RESULTS:
        print(("ok    " if r["ok"] else "FAIL  ") + r["check"])
    print(f"{len(RESULTS) - len(failed)}/{len(RESULTS)} checks passed")
sys.exit(1 if failed else 0)
