#!/usr/bin/env python3
"""Exact checks for STATEMENT.md and PROOFS.md of this round.

Standard library only; every number is a fractions.Fraction.  `python3 run.py`
prints one line per check and exits non-zero if any fails.  Check names are the
ones PROOFS.md cites in brackets.
"""
import itertools
import random
import sys
from fractions import Fraction as F

CHECKS = []


def check(name, cond):
    CHECKS.append((name, bool(cond)))


def pos(x):
    return x if x > 0 else F(0)


# ------------------------------------------------------------ the charge

def lam(t, p, y):
    """Hindsight regret of "take the bet priced t exactly when her price exceeds t"."""
    if p > t and y == 0:
        return t
    if p <= t and y == 1:
        return 1 - t
    return F(0)


def g(t, a, b, x):
    """His forecast of the worsening at threshold t when her price goes from a to b."""
    return x * (lam(t, b, 1) - lam(t, a, 1)) + (1 - x) * (lam(t, b, 0) - lam(t, a, 0))


def lin_pos_integral(lo, hi, f):
    """Integral over [lo, hi] of the positive part of f, for f affine on (lo, hi)."""
    if hi <= lo:
        return F(0)
    t1, t2 = lo + (hi - lo) / 3, lo + 2 * (hi - lo) / 3
    f1, f2 = f(t1), f(t2)
    slope = (f2 - f1) / (t2 - t1)
    flo, fhi = f1 + slope * (lo - t1), f1 + slope * (hi - t1)
    if flo >= 0 and fhi >= 0:
        return (flo + fhi) / 2 * (hi - lo)
    if flo <= 0 and fhi <= 0:
        return F(0)
    root = lo - flo / slope
    if flo > 0:
        return flo / 2 * (root - lo)
    return fhi / 2 * (hi - root)


def charge_def(a, b, x):
    """The charge from its definition: the integral over thresholds of (g_t)_+."""
    pts = sorted({F(0), F(1), a, b, x})
    return sum(lin_pos_integral(pts[i], pts[i + 1], lambda t: g(t, a, b, x))
               for i in range(len(pts) - 1))


def charge(a, b, x):
    """Lemma 0 (a)."""
    if a <= b:
        return (pos(b - x) ** 2 - pos(a - x) ** 2) / 2
    return (pos(x - b) ** 2 - pos(x - a) ** 2) / 2


def overshoot(a, b, x):
    return pos(b - x) if a <= b else pos(x - b)


def huber(d, u):
    return u * u / 2 if u <= d else d * u - d * d / 2


def between(b, a, x):
    return min(a, x) <= b <= max(a, x)


LAT = [F(i, 12) for i in range(13)]
ok_id = ok_zero = ok_hub = ok_tan = ok_sq = True
for a, b, x in itertools.product(LAT, repeat=3):
    c = charge_def(a, b, x)
    ok_id &= c == charge(a, b, x)
    ok_zero &= (c == 0) == between(b, a, x)
    u = overshoot(a, b, x)
    ok_sq &= c <= u * u / 2
    d = abs(b - a)
    if d > 0:
        for dd in (d, d / 2, d / 3):
            ok_hub &= huber(dd, u) <= c
            ok_tan &= all(s * u - s * s / 2 <= c for s in (dd, dd / 2))
        ok_hub &= huber(d, u) == c
check("charge.identity", ok_id)
check("charge.closed_form", charge(F(1, 2), F(2, 3), F(0)) == F(7, 72))
check("charge.zero_iff_between", ok_zero)
check("charge.huber", ok_hub and ok_tan)
check("charge.at_most_half_square_overshoot", ok_sq)


# ------------------------------------------------------------ class prices

def prices(law):
    """law: list of (probability, X, class).  Returns {class: (mass, mean of X)}."""
    out = {}
    for p, x, m in law:
        mass, tot = out.get(m, (F(0), F(0)))
        out[m] = (mass + p, tot + p * x)
    return {m: (mass, tot / mass) for m, (mass, tot) in out.items()}


# ------------------------------------------------------------ §1 design
h = F(1, 2)
# he knows the answer; "bad" on half the bad occasions, chosen silence otherwise
base = [(h, F(1), "silence"), (h / 2, F(0), "silence"), (h / 2, F(0), "bad")]
pr = prices(base)
check("design.marked", pr["silence"][1] == F(2, 3) and pr["bad"][1] == 0
      and charge(h, F(2, 3), F(0)) == F(7, 72) and charge(h, F(2, 3), F(1)) == 0
      and charge(h, F(0), F(0)) == 0 and pr["silence"][0] == F(3, 4)
      and (h / 2) / pr["silence"][0] == F(1, 3))
check("design.ev", charge(F(2, 3), F(2, 3), F(0)) == 0 and charge(F(2, 3), F(0), F(0)) == 0)


def unmarked(rho):
    law = [(rho * p, x, "nothing") for p, x, m in [(h, F(1), 0), (h, F(0), 0)]]
    law += [((1 - rho) * p, x, "nothing" if m == "silence" else m) for p, x, m in base]
    return prices(law)["nothing"][1]


check("design.mk", all(unmarked(r) == 2 / (3 + r) for r in (F(1, 10), F(1, 3), F(1, 2)))
      and unmarked(F(1, 10)) == F(20, 31))
# the blank at rate 1/2 on good occasions only; he always chooses silence
dr = [(h * h, F(1), "blank"), (h * h, F(1), "silence"), (h, F(0), "silence")]
pd = prices(dr)
check("design.dr", pd["blank"][1] == 1 and pd["silence"][1] == F(1, 3)
      and charge(F(1), F(1, 3), F(1)) == F(2, 9))

# ------------------------------------------------------------ §2 framing
ok = True
for D, lmb in [(F(1), F(1)), (F(3), F(7)), (F(1, 2), F(100))]:
    cm = D / (2 * lmb)
    ok &= cm > 0 and D - lmb * cm == D / 2 > 0 and cm <= D / lmb
rng = random.Random(164)
for _ in range(300):
    D = F(rng.randint(1, 9), rng.randint(1, 9))
    lmb = F(rng.randint(1, 50), rng.randint(1, 9))
    menu = [(F(0), D * F(rng.randint(0, 6), 6))]
    menu += [(F(rng.randint(0, 40), 20), D * F(rng.randint(0, 6), 6)) for _ in range(5)]
    best = max(w - lmb * c for c, w in menu)
    ok &= all(c <= D / lmb for c, w in menu if w - lmb * c == best)
check("framing.weight", ok)


# the forecaster and the chooser: the sequence of Proposition FC (c)
def fc_sequence(rules, depth, n):
    comps = [(j, i, s) for j in range(len(rules)) for i in range(1, depth + 1) for s in (1, -1)]
    cap = {cmp: F(1) for cmp in comps}
    wt = {(j, i, s): F(1, 2 ** (j + i + 1)) for (j, i, s) in comps}
    z, ok_cap = [], True
    for k in range(n):
        def after(bit):
            tot = F(0)
            for (j, i, s) in comps:
                cc = cap[(j, i, s)]
                if k >= j + i and rules[j](k, z):
                    cc = cc * (1 + s * F(1, 2 ** i) * (1 if bit == 1 else -1))
                tot += wt[(j, i, s)] * cc
            return tot
        now = sum(wt[cmp] * cap[cmp] for cmp in comps)
        bit = 0 if after(0) <= now else 1
        ok_cap &= after(bit) <= now and after(0) + after(1) == 2 * now
        for (j, i, s) in comps:
            if k >= j + i and rules[j](k, z):
                cap[(j, i, s)] *= 1 + s * F(1, 2 ** i) * (1 if bit == 1 else -1)
        z.append(bit)
    return z, ok_cap, sum(wt[cmp] * cap[cmp] for cmp in comps)


RULES = [lambda k, z: True, lambda k, z: k % 2 == 0, lambda k, z: k > 0 and z[-1] == 1,
         lambda k, z: k % 3 == 0, lambda k, z: k > 1 and z[-1] != z[-2]]
zseq, ok_cap, final_cap = fc_sequence(RULES, 3, 240)
# the chooser takes m_{z_k}: harm 1[z_k = z_k] = 1, forecast 1/2
excess = [F(1) - F(1, 2) for _ in zseq]
freq_ok = True
for rule in RULES:
    sel = [zseq[k] for k in range(len(zseq)) if rule(k, zseq[:k])]
    freq_ok &= len(sel) > 20 and abs(F(sum(sel), len(sel)) - F(1, 2)) <= F(1, 5)
check("fc.sequence", ok_cap and final_cap <= 1 and all(e == F(1, 2) for e in excess) and freq_ok)


# ------------------------------------------------------------ §4 Theorem H
def rand_law(rng, n):
    xs = [F(rng.randint(0, 20), 20) for _ in range(n)]
    ws = [rng.randint(1, 6) for _ in range(n)]
    tot = sum(ws)
    return [(F(w, tot), x) for w, x in zip(ws, xs)]


ok_b = ok_zero_law = True
for _ in range(2000):
    law = rand_law(rng, rng.randint(1, 5))
    b = sum(p * x for p, x in law)
    a = F(rng.randint(0, 20), 20)
    if a == b:
        continue
    d = abs(b - a)
    alpha = sum(p * charge(a, b, x) for p, x in law)
    m = sum(p * overshoot(a, b, x) for p, x in law)
    lam_ = sum(p for p, x in law if overshoot(a, b, x) > 0)
    dist = sum(p * abs(x - b) for p, x in law)
    ok_b &= dist == 2 * m
    if lam_ > 0:
        ok_b &= lam_ * huber(d, m / lam_) <= alpha
    ok_b &= huber(d, m) <= alpha
    for s in (d, d / 2, d / 5):
        ok_b &= m <= alpha / s + s / 2
    if alpha <= d * d / 2:
        ok_b &= dist * dist <= 8 * alpha
    else:
        ok_b &= dist <= 2 * alpha / d + d
    room_c = b if a < b else 1 - b
    ok_b &= m <= lam_ * room_c and m <= (1 - lam_) * (1 - room_c)
    ok_zero_law &= (alpha == 0) == all(x == b for p, x in law)
check("H.bound", ok_b)
# zero charge: exhaustive over laws with up to three atoms on a lattice
ok = True
L6 = [F(i, 6) for i in range(7)]
for xs in itertools.product(L6, repeat=3):
    for ws in itertools.product((1, 2, 3), repeat=3):
        b = sum(F(w, sum(ws)) * x for w, x in zip(ws, xs))
        for a in L6:
            if a == b:
                continue
            zero = all(charge(a, b, x) == 0 for x in xs)
            ok &= zero == all(x == b for x in xs)
check("H.zero_charge", ok and ok_zero_law)
a, b, al = F(0), F(1, 2), F(1, 16)
two = [(F(1, 2), F(0)), (F(1, 2), F(1))]
check("H.sharp", sum(p * charge(a, b, x) for p, x in two) == al
      and sum(p * abs(x - b) for p, x in two) == F(1, 2)
      and al <= (b - a) ** 2 / 2 and F(1, 2) ** 2 < 8 * al   # 1/2 < 2 sqrt(2 alpha) = 1/sqrt 2
      and 8 * al == F(1, 2))
ok = True
for _ in range(1500):
    n = rng.randint(1, 8)
    d = F(rng.randint(1, 8), 20)
    seq = []
    for _k in range(n):
        r = F(rng.randint(0, 20 - int(d * 20)), 20)
        q = r + d + F(rng.randint(0, int((1 - r - d) * 20)), 20)
        seq.append((r, q, F(rng.randint(0, 20), 20)))
    if rng.random() < 0.5:   # the downward case, by reflection
        seq = [(1 - r, 1 - q, 1 - x) for r, q, x in seq]
    mc = sum(charge(r, q, x) for r, q, x in seq) / n
    md = sum(abs(x - q) for r, q, x in seq) / n
    bias = abs(sum(x - q for r, q, x in seq)) / n
    for s in (d, d / 2, d / 7):
        ok &= md <= 2 * (mc / s + s / 2) + bias
    mu = sum(overshoot(r, q, x) for r, q, x in seq) / n
    ok &= huber(d, mu) <= mc and md <= 2 * mu + bias
check("H.sequence", ok)
# the cautions
up = (F(2, 5), F(3, 5), F(4, 5))
dn = (F(3, 5), F(2, 5), F(1, 5))
ok = charge(*up) == 0 and charge(*dn) == 0
ok &= (up[2] - up[1]) + (dn[2] - dn[1]) == 0          # both calibrated on the class
ok &= abs(up[2] - up[1]) == F(1, 5) == abs(dn[2] - dn[1]) and up[2] - up[1] == F(1, 5)
for kk in (2, 5, 50):
    ak = h - F(1, kk * 4)
    dk = h - ak
    mean_c = (charge(ak, h, F(0)) + charge(ak, h, F(1))) / 2
    ok &= charge(ak, h, F(1)) == 0 and mean_c == dk * (1 - dk) / 4
check("H.cautions", ok)


# ------------------------------------------------------------ finite states
def dot(u, v):
    return sum(x * y for x, y in zip(u, v))


def worse(hh, q0, q, p):
    t0, t1 = dot(q0, hh) > 0, dot(q, hh) > 0
    return (t1 and not t0 and dot(p, hh) < 0) or (t0 and not t1 and dot(p, hh) > 0)


q0, p, q = (F(1, 3),) * 3, (F(1), F(0), F(0)), (F(1, 2), F(1, 2), F(0))
hbet = (F(-1), F(3), F(-2))
check("seg.instance", dot(q0, hbet) == 0 and dot(q, hbet) == 1 and dot(p, hbet) == -1
      and worse(hbet, q0, q, p))
HS = list(itertools.product(range(-3, 4), repeat=3))
ok = True
for _ in range(60):
    def rdist():
        w = [rng.randint(1, 5) for _ in range(3)]
        return tuple(F(x, sum(w)) for x in w)
    q0, p = rdist(), rdist()
    for lmb in (F(0), F(1, 3), F(1)):
        q = tuple((1 - lmb) * a + lmb * c for a, c in zip(q0, p))
        ok &= not any(worse(hh, q0, q, p) for hh in HS)
for q0, p, q in [((F(1, 3),) * 3, (F(1), F(0), F(0)), (F(1, 2), F(1, 2), F(0))),
                 ((F(1, 2), F(1, 4), F(1, 4)), (F(0), F(1), F(0)), (F(0), F(0), F(1))),
                 ((F(1, 2), F(1, 2), F(0)), (F(0), F(1, 2), F(1, 2)), (F(1, 3),) * 3)]:
    ok &= any(worse(hh, q0, q, p) for hh in HS)
check("seg.random", ok)


# ------------------------------------------------------------ §5 her own news
def news_model(types, taus, Z, msg):
    """types: {type: prob}; taus: {tau: prob} (independent); Z[(type, tau)];
    msg[type].  Returns blank prices R[tau], prices Q[(m, tau)], and per type the
    unconditioned charge and the charge conditioned on tau."""
    R = {t: sum(types[s] * Z[(s, t)] for s in types) for t in taus}
    Q = {}
    for m in set(msg.values()):
        for t in taus:
            mass = sum(types[s] for s in types if msg[s] == m)
            Q[(m, t)] = sum(types[s] * Z[(s, t)] for s in types if msg[s] == m) / mass
    pts = sorted({F(0), F(1)} | set(R.values()) | set(Q.values()) | set(Z.values()))
    unc, cond = {}, {}
    for s in types:
        def G(t, s=s):
            tot = F(0)
            for tau, pt in taus.items():
                r, q = R[tau], Q[(msg[s], tau)]
                ind = (1 if r <= t < q else 0) - (1 if q <= t < r else 0)
                tot += pt * (t - Z[(s, tau)]) * ind
            return tot
        unc[s] = sum(lin_pos_integral(pts[i], pts[i + 1], G) for i in range(len(pts) - 1))
        cond[s] = {tau: charge(R[tau], Q[(msg[s], tau)], Z[(s, tau)]) for tau in taus}
    return R, Q, unc, cond


# the two bits: his type is I, her news J, Z = I xor J, he sends I
typesX = {0: h, 1: h}
ZX = {(i, j): F(i ^ j) for i in (0, 1) for j in (0, 1)}
R, Q, unc, cond = news_model(typesX, {0: h, 1: h}, ZX, {0: "zero", 1: "one"})
loss = lambda pp, yy: sum(lin_pos_integral(a_, b_, lambda t: lam(t, pp, yy))
                          for a_, b_ in [(F(0), pp), (pp, F(1))])
check("Hprime.xor", all(v == h for v in R.values()) and all(v == 0 for v in unc.values())
      and all(Q[("one", j)] == ZX[(1, j)] and Q[("zero", j)] == ZX[(0, j)] for j in (0, 1))
      and loss(h, 1) == F(1, 8) == loss(h, 0) and loss(F(1), 1) == 0 == loss(F(0), 0)
      and charge(h, F(1), h) == F(1, 8)
      and all(loss(pp, yy) == (pp - yy) ** 2 / 2 for pp in LAT for yy in (0, 1)))
typesN = {"A": F(1, 6), "B": F(1, 6), "C": F(2, 3)}
ZN = {("A", 0): h, ("A", 1): F(0), ("B", 0): F(7, 10), ("B", 1): F(0),
      ("C", 0): F(0), ("C", 1): F(1)}
msgN = {"A": "first", "B": "first", "C": "second"}
R, Q, unc, cond = news_model(typesN, {0: h, 1: h}, ZN, msgN)
moved = all(Q[(m, t)] != R[t] for m in ("first", "second") for t in (0, 1))
exp_price = {s: sum(h * Q[(msgN[s], t)] for t in (0, 1)) for s in typesN}
own = {s: sum(h * ZN[(s, t)] for t in (0, 1)) for s in typesN}
check("Hprime.netting", R == {0: F(1, 5), 1: F(2, 3)}
      and Q[("first", 0)] == F(3, 5) and Q[("first", 1)] == 0
      and Q[("second", 0)] == 0 and Q[("second", 1)] == 1 and moved
      and all(v == 0 for v in unc.values())
      and abs(Q[("first", 0)] - ZN[("A", 0)]) == F(1, 10) == abs(Q[("first", 0)] - ZN[("B", 0)])
      and exp_price["A"] == F(3, 10) == exp_price["B"] and own["A"] == F(1, 4)
      and own["B"] == F(7, 20) and cond["A"][0] == F(1, 200) and cond["A"][1] == 0
      and cond["B"][0] == 0 and all(v == 0 for v in cond["C"].values()))

# ------------------------------------------------------------ §6 laws
known = lambda s0, s1: [(h * s1, F(1), "good"), (h * (1 - s1), F(1), "silence"),
                        (h * s0, F(0), "bad"), (h * (1 - s0), F(0), "silence")]
ok = True
for s0, s1 in itertools.product([F(i, 4) for i in range(5)], repeat=2):
    law = [e for e in known(s0, s1) if e[0] > 0]
    pr = prices(law)
    zero = all(charge(h, pr[m][1], x) == 0 for p_, x, m in law)
    # a chosen silence that holds one kind only reveals it: then every occasion is revealed
    ok &= zero == (s0 == s1 or s0 == 1 or s1 == 1)
check("law.known_answer", ok)
ok = True
for _ in range(1500):
    n = rng.randint(2, 4)
    xs = [F(rng.randint(0, 8), 8) for _ in range(n)]
    ws = [rng.randint(1, 4) for _ in range(n)]
    law = []
    for x, w in zip(xs, ws):
        m1, m2 = rng.randint(0, 2), rng.randint(0, 2)
        share = F(rng.randint(0, 2), 2)
        for m, sh in ((m1, share), (m2, 1 - share)):
            if sh > 0:
                law.append((F(w, sum(ws)) * sh, x, m))
    r = sum(p_ * x for p_, x, m in law)
    pr = prices(law)
    zero = all(charge(r, pr[m][1], x) == 0 for p_, x, m in law)
    honest = all(pr[m][1] == r or x == pr[m][1] for p_, x, m in law)
    ok &= zero == honest
check("law.random", ok)
check("notcovered", charge(h, F(3, 5), F(1)) == 0 and abs(F(1) - F(3, 5)) == F(2, 5)
      and F(3, 10) - F(1, 10) == F(1, 5)
      and F(3, 4) * 1 - F(3, 5) == F(3, 20))   # the gap: the bet priced 3/5 at her price 3/4


# ------------------------------------------------------------ §8 the grid
def lam_grid(G_, i, t, p, y):
    if p > F(i, G_) and y == 0:
        return t
    if p <= F(i, G_) and y == 1:
        return 1 - t
    return F(0)


def charge_grid(G_, a, b, x):
    tot = F(0)
    for i in range(G_):
        for t in (F(i, G_), F(i + 1, G_)):
            tot += pos(x * (lam_grid(G_, i, t, b, 1) - lam_grid(G_, i, t, a, 1))
                       + (1 - x) * (lam_grid(G_, i, t, b, 0) - lam_grid(G_, i, t, a, 0)))
    return tot / (2 * G_)


def reading(G_, p):
    return F(sum(1 for i in range(G_) if p > F(i, G_)), G_)


ok = ok_rep = True
L24 = [F(i, 24) for i in range(25)]
for G_ in (1, 2, 3, 4, 6):
    slack = F(1, 8 * G_ * G_)
    for a, b, x in itertools.product(L24, repeat=3):
        cg = charge_grid(G_, a, b, x)
        cr = charge(reading(G_, a), reading(G_, b), x)
        ok &= cr <= cg <= cr + slack
    for a, x in itertools.product(L24, repeat=2):
        ok_rep &= charge_grid(G_, a, x, x) <= F(5, 8 * G_ * G_)
check("grid.sandwich", ok)
ok = True
for G_ in (2, 3, 5):
    for _ in range(200):
        cell = rng.randint(0, G_ - 1)
        xs = [F(cell, G_) + F(rng.randint(0, 10), 10 * G_) for _ in range(3)]
        qm = sum(xs) / 3
        r = F(rng.randint(0, 10), 10)
        ok &= all(abs(x - qm) <= F(1, G_) and charge(r, qm, x) <= F(1, 2 * G_ * G_) for x in xs)
check("grid.report", ok and ok_rep)


# ------------------------------------------------------------ §8 (c) unravelling
def stable_outcomes(types, alpha, guard=True):
    """types: list of (x, prob).  Every assignment of types to classes."""
    n = len(types)
    r = sum(x * p_ for x, p_ in types)
    found = []
    for assign in itertools.product(range(n), repeat=n):
        pr = prices([(p_, x, assign[i]) for i, (x, p_) in enumerate(types)])
        price = {m: v[1] for m, v in pr.items()}
        adm = lambda x, m: (not guard) or charge(r, price[m], x) <= alpha
        G_ok = all(adm(x, assign[i]) for i, (x, p_) in enumerate(types))
        N_ok = not any(adm(x, m) and price[m] > price[assign[i]]
                       for i, (x, p_) in enumerate(types) for m in price)
        F_ok = all(price[assign[i]] >= x for i, (x, p_) in enumerate(types))
        if G_ok and N_ok and F_ok:
            found.append(assign)
    return r, found


TYPESETS = [[(F(0), h), (F(1), h)],
            [(F(1, 4), F(2, 5)), (F(1, 2), F(2, 5)), (F(1), F(1, 5))],
            [(F(0), F(1, 2)), (F(3, 4), F(1, 4)), (F(1), F(1, 4))],
            [(F(1, 5), F(1, 4)), (F(2, 5), F(1, 4)), (F(4, 5), F(1, 4)), (F(1), F(1, 4))],
            [(F(1, 10), F(1, 2)), (F(4, 5), F(1, 4)), (F(1), F(1, 4))]]
ok = True
for types in TYPESETS:
    for alpha in (F(0), F(1, 50)):
        r, found = stable_outcomes(types, alpha)
        full = all(len(set(asg)) == len(types) for asg in found)
        clash = any(charge(r, x2, x1) <= alpha for x1, _ in types for x2, _ in types if x1 < x2)
        ok &= full and (len(found) > 0) == (not clash)
        if alpha == 0:
            ok &= clash == (sum(1 for x, _ in types if x <= r) >= 2)
    r, found = stable_outcomes(types, F(0), guard=False)
    ok &= found == []
r3 = sum(x * p_ for x, p_ in TYPESETS[1])
check("U.exhaustive", ok and r3 == h and stable_outcomes(TYPESETS[1], F(0))[1] == []
      and len(stable_outcomes(TYPESETS[0], F(0))[1]) == 2
      and charge(h, F(1), F(0)) == F(3, 8) and charge(h, h, F(1, 4)) == 0)

# ------------------------------------------------------------ §8 (d)
xs = [F(0), F(1, 4), F(3, 4), F(1)]
excess_loss = lambda q, x: (q - x) ** 2 / 2
exp_loss = lambda q, x: sum(lin_pos_integral(a_, b_, lambda t: x * lam(t, q, 1) + (1 - x) * lam(t, q, 0))
                            for a_, b_ in [(F(0), q), (q, F(1))])
rep = lambda x: F(7, 8) if x > h else F(1, 8)
check("V.coarse", all(exp_loss(q, x) - exp_loss(x, x) == excess_loss(q, x) for q in LAT for x in LAT)
      and sum(excess_loss(h, x) for x in xs) / 4 == F(5, 64)
      and sum(excess_loss(rep(x), x) for x in xs) / 4 == F(1, 128)
      and [charge(h, rep(x), x) for x in xs] == [0, F(1, 128), F(1, 128), 0]
      and prices([(F(1, 4), x, rep(x)) for x in xs])[F(7, 8)][1] == F(7, 8))
gain = lambda q: -(q - F(1, 4)) ** 2 * (q - F(3, 4)) ** 2
sig = [(h * F(3, 4), F(1), "high"), (h * F(1, 4), F(0), "high"),
       (h * F(1, 4), F(1), "low"), (h * F(3, 4), F(0), "low")]
ps = prices(sig)
guarded = [-(9 * s + (1 - s)) / 256 for s in [F(i, 20) for i in range(21)]]
check("V.persuasion", ps["high"][1] == F(3, 4) and ps["low"][1] == F(1, 4)
      and sum(p_ * gain(ps[m][1]) for p_, x, m in sig) == 0
      and gain(F(0)) == gain(F(1)) == -F(9, 256) and gain(h) == -F(1, 256)
      and charge(h, F(3, 4), F(0)) == F(5, 32) == charge(h, F(1, 4), F(1))
      and (h * F(1, 4)) / ps["high"][0] == F(1, 4)
      and all(s / 2 * gain(F(0)) + s / 2 * gain(F(1)) + (1 - s) * gain(h) == -(9 * s + 1 - s) / 256
              for s in [F(i, 20) for i in range(21)])
      and max(guarded) == -F(1, 256) == guarded[0])
check("ex.never", charge(h, F(1), h) == F(1, 8))

# ------------------------------------------------------------ §11 the rate
ok = True
for dl in (F(1, 10), F(1, 100), F(1, 3)):
    blank = [(h * h, F(1), "blank"), (h * dl, F(0), "blank")]
    ok &= prices(blank)["blank"][1] == 1 / (1 + 2 * dl)
    weighted = (h * h * 1) / (h * h + h * dl)
    ok &= weighted == 1 / (1 + 2 * dl)
check("rate.instance", ok and 1 / (1 + 2 * F(1, 10)) == F(5, 6))

# ------------------------------------------------------------ report
bad = [n for n, okk in CHECKS if not okk]
for n, okk in CHECKS:
    print(("ok   " if okk else "FAIL ") + n)
print(f"{len(CHECKS) - len(bad)} of {len(CHECKS)} checks")
sys.exit(1 if bad else 0)
