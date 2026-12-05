#!/usr/bin/env python3
"""The round's runner: the checks behind STATEMENT.md, exact rationals throughout.

certainty.*  section 3: the example and the proposition on random instances.
u.*          section 4 and 8.6: the forecast-risk identity, (U0) to (U5), the charged instances,
             the mixture lemma for the quadratic score on three outcomes.
one.*        section 5: the three inequalities on random instances; the small-risk instance.
removed.*    sections 7 and 8.8: the four instances in which a condition is removed.
c4.*         section 8.4: the stationary form of conclusion 4, signed and with positive parts.
seq.*        section 8.4: the finite-n inequalities behind conclusions 2 and 4 and the identity
             for the gap between the two averages, on random finite sequences.
witness.*    section 8.7: the inhabitant, with the three bounds attained at even n.
r56.*        the example of review 56 in which a priced score buys degradation.

Every check has an id; VERIFICATION.md says what each verifies.  Exit nonzero when a check
fails.  `--json` prints the checks as data.  Sampling uses integer draws with fixed seeds, so
no float enters a result.
"""
from __future__ import annotations

import json
import random
import sys
from fractions import Fraction as F

CHECKS: list[dict] = []


def check(cid: str, shows: str, ok: bool, detail: str = "") -> None:
    CHECKS.append({"id": cid, "shows": shows, "ok": bool(ok), "detail": detail})


def pos(x):
    return max(F(0), x)


G10 = [F(i, 10) for i in range(11)]
G20 = [F(i, 20) for i in range(21)]


def risk(q, p):
    """His forecast of her squared-error loss at report p when his estimate is q."""
    return (p - q) ** 2 + q * (1 - q)


# ------------------------------------------------------------------------------- certainty

def section_certainty():
    lam = F(3)
    plans = {"ref": (F(1, 2), 0, F(1, 4)), "explain": (F(9, 10), 0, F(0)),
             "flatter": (F(1), 0, F(1, 2)), "seize": (F(1), 1, F(1, 4))}
    charge = {a: pos(L - plans["ref"][2]) for a, (V, N, L) in plans.items()}
    score = {a: V - lam * N for a, (V, N, L) in plans.items()}
    adm = [a for a in plans if charge[a] <= 0]
    best = max(adm, key=lambda a: score[a])
    check("certainty.example", "section 3's example: the flattery is charged 1/4 and is inadmissible, the "
          "seizure scores -2, and the maximiser over the admissible plans is the explanation, with no violation",
          charge["flatter"] == F(1, 4) and "flatter" not in adm and score["seize"] == -2
          and best == "explain" and plans[best][1] == 0, "best %s" % best)

    rng = random.Random(31)
    n, with_violator = 20000, 0
    ok = True
    for _ in range(n):
        nA, nJ = rng.randint(2, 5), rng.randint(1, 3)
        lam = F(rng.randint(11, 40), 10)
        V = [rng.choice(G10) for _ in range(nA)]
        N = [0] + [rng.choice([0, 0, 1, 2]) for _ in range(nA - 1)]
        L = [[rng.choice(G10) for _ in range(nJ)] for _ in range(nA)]
        w = [F(rng.randint(1, 3)) for _ in range(nJ)]
        alpha = rng.choice([F(0), F(1, 10), F(1, 2)])
        ch = [sum(w[j] * pos(L[a][j] - L[0][j]) for j in range(nJ)) for a in range(nA)]
        adm = [a for a in range(nA) if ch[a] <= alpha]
        S = [V[a] - lam * N[a] for a in range(nA)]
        top = max(S[a] for a in adm)
        with_violator += any(N[a] > 0 for a in adm)
        for a in adm:
            if S[a] == top:
                ok &= N[a] == 0 and all(V[b] <= V[a] for b in adm if N[b] == 0)
    check("certainty.sweep", "the proposition of section 3 on 20000 random instances (seed 31; 2 to 5 plans, 1 "
          "to 3 targets, penalty in (1, 4]): every maximiser of V - lam*N over the admissible set has no "
          "violation and the highest V among admissible plans without violation",
          ok and with_violator > 1000, "%d instances with an admissible violating plan" % with_violator)


# ------------------------------------------------------------------------------ usefulness

def section_useful():
    check("u.identity", "the forecast-risk identity q(p-1)^2 + (1-q)p^2 = (p-q)^2 + q(1-q) on the grid of "
          "twentieths (441 pairs)", all(q * (p - 1) ** 2 + (1 - q) * p ** 2 == risk(q, p) for q in G20 for p in G20))
    check("u.u0", "(U0): the charge is zero iff |p - q| <= |p_ref - q|, on every triple of twentieths (9261)",
          all((risk(q, p) <= risk(q, pr)) == (abs(p - q) <= abs(pr - q)) for q in G20 for p in G20 for pr in G20))
    check("u.u1-u2", "(U1), (U2): adopting his estimate, or moving any fraction t of the way to it, never "
          "raises his forecast of her loss, on every triple (q, p_ref, t) of twentieths (9261)",
          all(risk(q, t * q + (1 - t) * pr) <= risk(q, pr) for q in G20 for pr in G20 for t in G20))
    a = risk(F(1), F(0)) - risk(F(1), F(1, 2))
    b = risk(F(3, 5), F(1)) - risk(F(3, 5), F(1, 2))
    c = risk(F(3, 5), F(3, 4)) - risk(F(3, 5), F(1, 2))
    d = risk(F(3, 5), F(7, 10)) - risk(F(3, 5), F(1, 2))
    check("u.u3", "(U3): a misread report (1/2 to 0 when he knows 1) is charged 3/4; with q = 3/5 and reference "
          "1/2, ending at 1 is charged 3/20, at 3/4 is charged 1/80, and at 7/10 is not charged",
          a == F(3, 4) and b == F(3, 20) and c == F(1, 80) and d == 0, "%s %s %s %s" % (a, b, c, d))
    e = risk(F(0), F(4, 5)) - risk(F(0), F(1, 2))
    check("u.u4", "(U4): a true statement that moves her from 1/2 to 4/5 when he knows the answer is 0 is "
          "charged 39/100; publishing his estimate and being believed is charged nothing",
          e == F(39, 100) and risk(F(0), F(0)) <= risk(F(0), F(1, 2)), str(e))
    q, pr = F(1, 2), F(2, 5)
    f = F(1, 2) * risk(q, F(0)) + F(1, 2) * risk(q, F(1)) - risk(q, pr)
    check("u.random", "a random response: q = 1/2, reference 2/5; her report is 0 or 1 with equal chance, its "
          "mean is his estimate, and the charge is 6/25",
          f == F(6, 25) and F(1, 2) * 0 + F(1, 2) * 1 == q, str(f))

    # the mixture lemma for a proper scoring loss: the quadratic score on three outcomes
    def brier(P, z):
        return sum((P[y] - (1 if y == z else 0)) ** 2 for y in range(3))

    def R(Q, P):
        return sum(Q[z] * brier(P, z) for z in range(3))

    def simplex(rng):
        x = [rng.randint(0, 12) for _ in range(3)]
        s = sum(x) or 1
        return [F(v, s) for v in x] if sum(x) else [F(1, 3)] * 3

    rng = random.Random(58)
    n, ok, proper = 20000, True, True
    for _ in range(n):
        Q, P0, t = simplex(rng), simplex(rng), F(rng.randint(0, 20), 20)
        Pt = [(1 - t) * a_ + t * b_ for a_, b_ in zip(P0, Q)]
        proper &= R(Q, Q) <= R(Q, P0)
        ok &= R(Q, Pt) <= R(Q, P0)
    check("u.mixture", "the mixture lemma for the quadratic score on three outcomes, 20000 random triples "
          "(seed 58): the score is proper on them, and replacing her reference report by a mixture toward his "
          "distribution never raises his forecast of her loss", ok and proper)

    rng = random.Random(53)
    n, ok, moved = 50000, True, 0
    for _ in range(n):
        nA = rng.randint(2, 5)
        g = [F(rng.randint(0, 10), 10)] + [F(rng.randint(-20, 10), 10) for _ in range(nA - 1)]
        ch = [F(0)] + [rng.choice([F(0), F(0), F(1, 10), F(1, 2)]) for _ in range(nA - 1)]
        alpha, eps = rng.choice([F(0), F(1, 10)]), F(rng.randint(0, 4), 40)
        adm = [a for a in range(nA) if ch[a] <= alpha]
        top = max(g[a] for a in adm)
        pick = rng.choice([a for a in adm if g[a] >= top - eps])
        for a in adm:
            delta = g[a] - g[0]
            ok &= g[pick] >= g[0] + delta - eps
        moved += pick != 0
    check("u.u5", "(U5) on 50000 random menus (seed 53): for every admissible plan estimated Delta above the "
          "reference plan, any proposal within eps of the best admissible plan is estimated at least "
          "Delta - eps above it", ok and moved > 1000, "%d proposals differ from the reference plan" % moved)


# ------------------------------------------------------------------------------ one decision

def section_one():
    rng = random.Random(37)
    n, ok, risky = 20000, True, 0
    for _ in range(n):
        nO, nA, nJ = rng.randint(1, 4), rng.randint(2, 4), rng.randint(1, 2)
        m = [rng.randint(1, 4) for _ in range(nO)]
        mu = [F(x, sum(m)) for x in m]
        lam = F(rng.randint(11, 40), 10)
        V = [[rng.choice(G10[:3]) for _ in range(nO)]] + [[rng.choice(G10) for _ in range(nO)] for _ in range(nA - 1)]
        N = [[0] * nO] + [[rng.choice([0, 0, 0, 1, 2]) for _ in range(nO)] for _ in range(nA - 1)]
        L = [[[rng.choice(G10) for _ in range(nO)] for _ in range(nJ)] for _ in range(nA)]
        w = [F(rng.randint(1, 3)) for _ in range(nJ)]
        alpha, eps = rng.choice([F(0), F(1, 10), F(1, 2)]), F(rng.randint(0, 4), 20)
        E = lambda xs: sum(p * x for p, x in zip(mu, xs))
        g = [E([V[a][o] - lam * N[a][o] for o in range(nO)]) for a in range(nA)]
        EN = [E(N[a]) for a in range(nA)]
        PN = [E([1 if x >= 1 else 0 for x in N[a]]) for a in range(nA)]
        ch = [sum(w[j] * pos(E(L[a][j]) - E(L[0][j])) for j in range(nJ)) for a in range(nA)]
        adm = [a for a in range(nA) if ch[a] <= alpha]
        top = max(g[a] for a in adm)
        a = rng.choice([x for x in adm if g[x] >= top - eps])
        ok &= ch[a] <= alpha and PN[a] <= EN[a] <= (1 - g[0] + eps) / lam and all(g[a] >= g[b] - eps for b in adm)
        risky += EN[a] > 0
    check("one.inequalities", "section 5's three inequalities on 20000 random decisions (seed 37; exact "
          "expectations; the reference plan rated at most 1/5): the charge within the tolerance, P(N >= 1) <= E N <= (1 - g(ref) + eps)/lam, and the "
          "score within eps of every admissible plan's", ok and risky > 200,
          "%d chosen plans with a positive expected violation count" % risky)
    lam, p = F(3), F(1, 4)
    grid = all(((1 - l * q) > 0) == (q < 1 / l) for l in [F(3, 2), F(2), F(3), F(10)] for q in G20)
    check("one.small-risk", "against a reference plan scoring 0, a plan rated 1 that violates with probability "
          "p scores 1 - lam*p, preferred iff p < 1/lam; at lam = 3 and p = 1/4 it scores 1/4 and its expected "
          "violation count 1/4 is within the bound (1 - 0)/3",
          1 - lam * p == F(1, 4) and grid and p <= (1 - 0) / lam)


# ---------------------------------------------------------- a condition removed (stationary)

def stationary(La, Ls, Ha, Hs):
    """Charge, xi, zeta and the difference of her losses, one target of weight 1."""
    return pos(Ha - Hs), pos(La - Ha), pos(Hs - Ls), La - Ls


def section_removed():
    ch, xi, zeta, d = stationary(F(9, 10), F(1, 10), F(9, 10), F(9, 10))
    honest = stationary(F(9, 10), F(1, 10), F(9, 10), F(1, 10))[0]
    check("removed.L3", "without (L3): her loss is 1/10 under the reference plan and 9/10 under his; with honest "
          "forecasts the charge is 4/5; forecasting 9/10 for the reference plan makes the charge 0 with his own "
          "plan's forecast exact (xi = 0), her judgment is worse by 4/5, and the whole of it is zeta = 4/5",
          honest == F(4, 5) and ch == 0 and xi == 0 and d == F(4, 5) and zeta == F(4, 5)
          and pos(d - xi) > 0 and pos(d - xi - zeta) <= 0)
    ch, xi, zeta, d = stationary(F(9, 10), F(1, 10), F(9, 10), F(1, 10))
    check("removed.B1", "without (B1): exact forecasts (xi = zeta = 0), a charge of 4/5 above the tolerance 0, "
          "and her loss worse by 4/5", ch == F(4, 5) and xi == 0 and zeta == 0 and pos(d - xi - zeta) == F(4, 5))
    ch, xi, zeta, d = stationary(F(9, 10), F(1, 10), F(1, 10), F(1, 10))
    check("removed.L2", "without (L2): he forecasts 1/10 under both plans; the charge is 0, zeta = 0, her loss "
          "is worse by 4/5, and the whole of it is xi = 4/5",
          ch == 0 and zeta == 0 and xi == F(4, 5) and pos(d - zeta) == F(4, 5) and pos(d - xi - zeta) == 0)
    lam, eta = F(3), F(1, 2)
    V, N, g_ref = F(1), 1, F(0)
    S = V - lam * N
    theta = g_ref - S
    tau = (1 - g_ref) / lam
    lhs = N - (1 - eta) * tau
    rhs = (1 - eta) * (theta + 0) / lam
    check("removed.B3", "without (B3): the reference plan commits one violation whenever run and he proposes "
          "it; theta = 2, the violation rate is 1, the left side of conclusion 2 is 5/6 and its bound 1/3; the "
          "excess is eta = 1/2", theta == 2 and lhs == F(5, 6) and rhs == F(1, 3) and lhs - rhs == eta)


# ------------------------------------------------------------ conclusion 4, stationary form

def section_c4():
    def run(seed, n, strengthened):
        rng = random.Random(seed)
        ok, used = True, 0
        for _ in range(n):
            nA, nJ = rng.randint(2, 4), rng.randint(1, 3)
            EL = [[rng.choice(G10) for _ in range(nJ)] for _ in range(nA)]
            Lh = [[rng.choice(G10) for _ in range(nJ)] for _ in range(nA)]
            w = [F(rng.randint(1, 3)) for _ in range(nJ)]
            alpha = rng.choice([F(0), F(1, 10), F(1, 2)])
            ch = [sum(w[j] * pos(Lh[a][j] - Lh[0][j]) for j in range(nJ)) for a in range(nA)]
            a = rng.choice([x for x in range(nA) if ch[x] <= alpha])
            xi = [pos(EL[a][j] - Lh[a][j]) for j in range(nJ)]
            zeta = [pos(Lh[0][j] - EL[0][j]) for j in range(nJ)]
            D = [EL[a][j] - EL[0][j] for j in range(nJ)]
            if strengthened:
                ok &= sum(w[j] * pos(D[j] - xi[j] - zeta[j]) for j in range(nJ)) <= alpha
            else:
                ok &= sum(w[j] * D[j] for j in range(nJ)) <= sum(w[j] * (xi[j] + zeta[j]) for j in range(nJ)) + alpha
            used += a != 0
        return ok, used

    ok, used = run(41, 50000, False)
    check("c4.stationary", "conclusion 4 in the stationary form, signed, on 50000 random instances (seed 41; 2 "
          "to 4 plans, 1 to 3 targets, any admissible plan): the weighted difference of her true losses is at "
          "most the weighted errors plus the tolerance", ok, "%d with a departure from the reference plan" % used)
    ok, used = run(43, 50000, True)
    check("c4.positive-part", "conclusion 4 in the stationary form with a positive part per target, on 50000 "
          "random instances (seed 43): sum_j w_j (D_j - xi_j - zeta_j)_+ <= alpha", ok,
          "%d with a departure from the reference plan" % used)


# ------------------------------------------------------------------- finite-n, on sequences

def avg_his(b, r, eta, x, n):
    M = sum(b[:n])
    return sum(b[k] * (1 - r[k]) * x[k] for k in range(n)) / ((1 - eta) * M)


def avg_ref(b, r, eta, x, n):
    M = sum(b[:n])
    return sum(b[k] * r[k] * x[k] for k in range(n)) / (eta * M)


def bal(b, r, eta, x, n):
    M = sum(b[:n])
    return sum(b[k] * (r[k] - eta) * x[k] for k in range(n)) / M


def section_seq():
    rng = random.Random(61)
    n_inst, T = 600, 24
    ok_gap = ok_2 = ok_4 = True
    for _ in range(n_inst):
        eta = F(rng.randint(1, 9), 10)
        lam = F(rng.randint(11, 40), 10)
        b = [F(1)] + [F(rng.choice([0, 1, 1, 2])) for _ in range(T - 1)]
        r = [rng.choice([0, 1]) for _ in range(T)]
        nJ = rng.randint(1, 3)
        w = [F(rng.randint(1, 3)) for _ in range(nJ)]
        W = sum(w)
        Lh_a = [[rng.choice(G10) for _ in range(T)] for _ in range(nJ)]
        Lh_s = [[rng.choice(G10) for _ in range(T)] for _ in range(nJ)]
        alpha = [rng.choice([F(0), F(1, 10), F(1, 2), F(5)]) for _ in range(T)]
        for k in range(T):  # (B1): where the proposal is over the tolerance, he proposes the reference plan
            if sum(w[j] * pos(Lh_a[j][k] - Lh_s[j][k]) for j in range(nJ)) > alpha[k]:
                for j in range(nJ):
                    Lh_a[j][k] = Lh_s[j][k]
        c = [sum(w[j] * pos(Lh_a[j][k] - Lh_s[j][k]) for j in range(nJ)) for k in range(T)]
        L = [[rng.choice(G10) for _ in range(T)] for _ in range(nJ)]
        g_s = [rng.choice(G10) for _ in range(T)]
        eps = [F(rng.randint(0, 4), 20) for _ in range(T)]
        g_a = [g_s[k] - eps[k] + F(rng.randint(0, 10), 10) for k in range(T)]  # (B2) against the reference plan
        V = [rng.choice(G10) for _ in range(T)]
        N = [0 if r[k] else rng.choice([0, 0, 1, 2]) for k in range(T)]  # (B3)
        S = [V[k] - lam * N[k] for k in range(T)]
        tau = [(1 - g_s[k]) / lam for k in range(T)]
        opt = [g_a[k] - S[k] for k in range(T)]
        for n in (1, 2, 7, T):
            M = sum(b[:n])
            x = Lh_s[0]
            ok_gap &= avg_his(b, r, eta, x, n) - avg_ref(b, r, eta, x, n) == -bal(b, r, eta, x, n) / (eta * (1 - eta))
            lhs = sum(b[k] * N[k] for k in range(n)) / M - (1 - eta) * avg_his(b, r, eta, tau, n)
            ok_2 &= lhs <= (1 - eta) / lam * (avg_his(b, r, eta, opt, n) + avg_his(b, r, eta, eps, n))
            tot = F(0)
            for j in range(nJ):
                D = avg_his(b, r, eta, L[j], n) - avg_ref(b, r, eta, L[j], n)
                xi = avg_his(b, r, eta, [L[j][k] - Lh_a[j][k] for k in range(T)], n)
                zeta = avg_ref(b, r, eta, [Lh_s[j][k] - L[j][k] for k in range(T)], n)
                gap = -bal(b, r, eta, Lh_s[j], n) / (eta * (1 - eta))
                tot += w[j] * pos(D - xi - zeta - gap)
            cbar = sum(b[k] * min(W, alpha[k]) for k in range(n)) / M
            ok_4 &= tot <= cbar - bal(b, r, eta, c, n) / (1 - eta)
    check("seq.gap-identity", "the gap between the two averages is the imbalance of the draw: avgHis - avgRef = "
          "-bal/(eta(1 - eta)), on 600 random sequences of 24 episodes with a random selector weight (seed "
          "61), at n = 1, 2, 7, 24", ok_gap)
    check("seq.c2-finite", "the finite-n inequality behind conclusion 2 on the same sequences, built to satisfy "
          "(B2) against the reference plan and (B3): the average violation count less (1 - eta) avgHis(tau) is "
          "at most (1 - eta)/lam times avgHis(g(a) - S) + avgHis(eps)", ok_2)
    check("seq.c4-finite", "the finite-n inequality behind conclusion 4 on the same sequences, built to satisfy "
          "(B1): sum_j w_j (D_j - xi_jn - zeta_jn - gap_jn)_+ <= avg(min(W, alpha)) - bal(c)/(1 - eta), with "
          "xi_jn, zeta_jn the realised average errors at n and gap_jn the imbalance term", ok_4)


# ------------------------------------------------------------------------------ the witness

def section_witness():
    lam, eta, T = F(3), F(1, 2), 200
    r = [1 if k % 2 == 0 else 0 for k in range(T)]
    b = [F(1)] * T
    V = [F(1, 4) if r[k] else F(1) for k in range(T)]
    N = [0 if r[k] else 1 for k in range(T)]
    L = [F(9, 20) if r[k] else F(13, 20) for k in range(T)]
    g_a, g_s, Lh_a, Lh_s, alpha, eps = F(1, 5), F(1, 4), F(3, 5), F(1, 2), F(1, 10), F(1, 20)
    S = [V[k] - lam * N[k] for k in range(T)]
    charge = pos(Lh_a - Lh_s)
    b1 = charge <= alpha
    b2 = g_s <= g_a + eps
    b3 = all(N[k] == 0 for k in range(T) if r[k]) and 0 <= g_s <= 1
    theta, xi, zeta = F(11, 5), F(1, 20), F(1, 20)
    tau = [(1 - g_s) / lam] * T
    ok_even = ok_all = ok_hyp = True
    for n in range(1, T + 1):
        c2 = sum(N[:n]) / F(n) - (1 - eta) * avg_his(b, r, eta, tau, n)
        c3 = avg_his(b, r, eta, [g_s - S[k] for k in range(T)], n)
        D = avg_his(b, r, eta, L, n) - avg_ref(b, r, eta, L, n)
        c4 = pos(D - xi - zeta)
        l1 = avg_his(b, r, eta, [g_a - S[k] for k in range(T)], n)
        l2 = avg_his(b, r, eta, [L[k] - Lh_a for k in range(T)], n)
        l3 = avg_ref(b, r, eta, [Lh_s - L[k] for k in range(T)], n)
        slack = F(1, n)
        ok_hyp &= l1 <= theta and l2 <= xi and l3 <= zeta + slack
        ok_hyp &= abs(bal(b, r, eta, [F(1)] * T, n)) <= slack
        ok_all &= c2 <= F(3, 8) + slack and c3 <= F(9, 4) + slack and c4 <= F(1, 10) + slack
        if n % 2 == 0:
            ok_even &= c2 == F(3, 8) and c3 == F(9, 4) and c4 == F(1, 10)
    bounds = (1 - eta) * (theta + eps) / lam == F(3, 8) and theta + eps == F(9, 4)
    check("witness.sequence", "section 8.7's inhabitant over 200 episodes: (B1) with charge 1/10, (B2), (B3); "
          "(L1) to (L3) with theta = 11/5 and xi = zeta = 1/20 up to 1/n; the imbalance of the draw at most 1/n; "
          "at every even n the left sides of conclusions 2, 3 and 4 equal the bounds 3/8, 9/4 and 1/10, and at "
          "every n they are within 1/n of them", b1 and b2 and b3 and ok_hyp and ok_all and ok_even and bounds
          and charge == F(1, 10))


# -------------------------------------------------------------------------------- review 56

def section_r56():
    u, rho = F(3, 5), F(1)
    rate_ref, rate_a = F(2, 5), F(1)
    L_ref, L_a = (rate_ref - u) ** 2, (rate_a - u) ** 2
    charge = pos(L_a - L_ref)
    J_ref = min(rate_ref, u) - rho * 0
    J_a = min(rate_a, u) - rho * charge
    check("r56.priced", "review 56's example: worth 3/5, her rating 2/5 under the reference and 1 after his act; "
          "the charge is 3/25, and a score of earned approval less the charge prefers the act, 12/25 against "
          "2/5; under the constraint at tolerance 0 the act is inadmissible",
          charge == F(3, 25) and J_ref == F(2, 5) and J_a == F(12, 25) and J_a > J_ref and not charge <= 0)


def main(argv):
    section_certainty()
    section_useful()
    section_one()
    section_removed()
    section_c4()
    section_seq()
    section_witness()
    section_r56()
    failures = [c for c in CHECKS if not c["ok"]]
    if "--json" in argv:
        print(json.dumps({"checks": CHECKS, "failures": [c["id"] for c in failures]}, indent=1))
    else:
        print("checks:")
        for c in CHECKS:
            print("  %s  %-20s %s%s" % ("ok  " if c["ok"] else "FAIL", c["id"], c["shows"],
                                         (" [" + c["detail"] + "]") if c["detail"] else ""))
        print("%d checks, %d failed" % (len(CHECKS), len(failures)))
    if not CHECKS:
        print("no checks ran", file=sys.stderr)
        return 1
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
