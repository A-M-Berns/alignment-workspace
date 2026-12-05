#!/usr/bin/env python3
"""The round's runner: the checks behind STATEMENT.md, exact rationals throughout.

certainty.*  section 4: the example and the proposition on random instances.
u.*          section 12: the forecast-risk identity, (U0) to (U5), the charged instances, the
             mixture lemma for the quadratic score on three outcomes.
one.*        section 5: the three inequalities on random instances; the small-risk instance.
removed.*    sections 6 and 7.6, Appendix B: the instances in which a condition is removed, as
             tables and as sequences; the sequence on which conclusion 4 fails without (B4).
c4.*         section 7.3: the stationary form of conclusion 4, signed and with positive parts;
             the offset within one type and lag.
seq.*        Appendix B: the finite-n inequalities behind conclusions 2 and 4 in the first-round
             form, with its exploration parameter, and the identity for the gap between its two
             averages, on random finite sequences.
witness.*    Appendix B: the inhabitant of that form, with the three bounds attained at even n.
explore.*    section 7.3 and Appendix B: the finite-n inequalities behind conclusions 2 and 4 on
             sampled stretches with a window, normalised by counts, on random schedules; the
             factor relating the two normalisations, and the comparison for bounded sequences.
good.*       section 7.5: the well-behaved adviser with maximum lag one.
b4.*         section 7.1: the block example in which vanishing exploration breaks (B4).
drift.*      section 9: the telescoping identity, its form in expectation, and the instance
             without a common continuation.
exec.*       section 3: execution loss.
carry.*      sections 6 and 10: what the window covers, on the day's small examples.
coercion.*   section 11: the placeholder for coercion.
useful.*     section 12: the repair bound, monotonicity in the tolerance, the three worked
             models, the finite-grid value of (W3) and the cost of zero tolerance.
r60.*        review 60's instances: the channel assumption of (W1); the random response's
             joint forecast.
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
    check("certainty.example", "section 4's example: the flattery is charged 1/4 and is inadmissible, the "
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
    check("certainty.sweep", "the proposition of section 4 on 20000 random instances (seed 31; 2 to 5 plans, 1 "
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


def section_removed_sequences():
    """H = 0, A-starts at even episodes and R-starts at odd ones, one coordinate of weight 1,
    tolerance 0, V = N = g = 0.  Each row: his forecasts for his plan and for the reference plan
    at an A-start and at an R-start, and the recorded loss at each."""
    T = 200
    sA = [1 if k % 2 == 0 else 0 for k in range(T)]
    sR = [1 - x for x in sA]

    def run(fa_A, fs_A, fs_R, loss_A, loss_R):
        fa = [fa_A if sA[k] else fs_R for k in range(T)]
        fs = [fs_A if sA[k] else fs_R for k in range(T)]
        ell = [loss_A if sA[k] else loss_R for k in range(T)]
        out = []
        for n in range(2, T + 1):
            charge = savg(sA, [pos(fa[k] - fs[k]) for k in range(T)], n)
            xi = savg(sA, [ell[k] - fa[k] for k in range(T)], n)
            zeta = savg(sR, [fs[k] - ell[k] for k in range(T)], n)
            gap = savg(sA, fs, n) - savg(sR, fs, n)
            D = savg(sA, ell, n) - savg(sR, ell, n)
            out.append((charge, xi, zeta, gap, D))
        return set(out)

    hi, lo = F(9, 10), F(1, 10)
    # his plan leaves her at 9/10, the reference plan at 1/10
    no_L3 = run(hi, hi, hi, hi, lo) == {(F(0), F(0), F(4, 5), F(0), F(4, 5))}
    no_B1 = run(hi, lo, lo, hi, lo) == {(F(4, 5), F(0), F(0), F(0), F(4, 5))}
    no_L2 = run(lo, lo, lo, hi, lo) == {(F(0), F(4, 5), F(0), F(0), F(4, 5))}
    check("removed.sequences", "the three tables of section 7.6 as sequences of 200 episodes (H = 0, A-starts at even "
          "episodes, R-starts at odd ones; her loss 9/10 under his plan and 1/10 under the reference plan), at "
          "every n >= 2: without (L3) the charge, the (L2) residual and the balance gap are 0 and the (L3) "
          "residual is 4/5; without (B1) the residuals and the gap are 0 and the charge is 4/5; without (L2) the "
          "charge, the (L3) residual and the gap are 0 and the (L2) residual is 4/5; in each D_n = 4/5, so the "
          "bound of conclusion 4 with zero allowances and tolerance fails", no_L3 and no_B1 and no_L2)
    # both plans alike at every episode: 9/10 on A-starts, 1/10 on R-starts
    no_B4 = run(hi, hi, lo, hi, lo) == {(F(0), F(0), F(0), F(4, 5), F(4, 5))}
    check("removed.B4-sequence", "conclusion 4 fails without (B4): even episodes are A-starts on which both plans "
          "have forecast and recorded loss 9/10, odd episodes R-starts on which both have 1/10; at every n >= 2 "
          "the charge and the (L2) and (L3) residuals are 0, the two averages of the reference forecast differ "
          "by 4/5, and D_n = 4/5 against a bound of 0", no_B4)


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
    check("seq.gap-identity", "the gap between the two averages of the first-round form: avgHis - avgRef = "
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
    check("witness.sequence", "Appendix B's inhabitant of the first-round form over 200 episodes: (B1) with charge 1/10, (B2), (B3); "
          "(L1) to (L3) with theta = 11/5 and xi = zeta = 1/20 up to 1/n; the imbalance term at most 1/n; "
          "at every even n the left sides of conclusions 2, 3 and 4 equal the bounds 3/8, 9/4 and 1/10, and at "
          "every n they are within 1/n of them", b1 and b2 and b3 and ok_hyp and ok_all and ok_even and bounds
          and charge == F(1, 10))


# ------------------------------------------------- sampled stretches with a window (counts)

def savg(ind, x, n):
    """The average of x over the sampled occasions before n, by their number; 0 when none."""
    c = sum(ind[:n])
    return sum(x[k] for k in range(n) if ind[k]) / F(c) if c else F(0)


def schedule(rng, T, H):
    """Kinds of episode: 'o' ordinary, 'A' / 'R' sampled starts, 'a' / 'r' inside a stretch."""
    kind, k = [], 0
    while k < T:
        z = rng.choice("oooAR")
        kind.append(z)
        k += 1
        if z in "AR":
            for _ in range(H):
                if k < T:
                    kind.append(z.lower())
                    k += 1
    return kind


def section_explore():
    rng = random.Random(59)
    n_inst, T = 500, 30
    ok_4 = ok_2 = ok_scale = True
    starts = 0
    for _ in range(n_inst):
        H = rng.randint(0, 2)
        kind = schedule(rng, T, H)
        sA = [1 if z == "A" else 0 for z in kind]
        sR = [1 if z == "R" else 0 for z in kind]
        P = [1 if z in "oA" else 0 for z in kind]
        starts += sum(sA) + sum(sR)
        lam = F(rng.randint(11, 40), 10)
        nJ = rng.randint(1, 2)
        I = [(j, s_) for j in range(nJ) for s_ in range(H + 1)]
        w = {i: F(rng.randint(1, 3)) for i in I}
        W = sum(w.values())
        L = [[rng.choice(G10) for _ in range(T + H)] for _ in range(nJ)]
        fa = {i: [rng.choice(G10) for _ in range(T)] for i in I}
        fs = {i: [rng.choice(G10) for _ in range(T)] for i in I}
        alpha = [rng.choice([F(0), F(1, 10), F(1, 2), F(9)]) for _ in range(T)]
        for k in range(T):  # (B1): over the tolerance, he proposes the reference plan
            if sum(w[i] * pos(fa[i][k] - fs[i][k]) for i in I) > alpha[k]:
                for i in I:
                    fa[i][k] = fs[i][k]
        c = [sum(w[i] * pos(fa[i][k] - fs[i][k]) for i in I) for k in range(T)]
        ell = {i: [L[i[0]][k + i[1]] for k in range(T)] for i in I}
        g_s = [rng.choice(G10) for _ in range(T)]
        eps = [F(rng.randint(0, 4), 20) for _ in range(T)]
        g_a = [g_s[k] - eps[k] + F(rng.randint(0, 10), 10) for k in range(T)]
        V = [rng.choice(G10) for _ in range(T)]
        N = [rng.choice([0, 0, 1, 2]) if P[k] else 0 for k in range(T)]
        S = [V[k] - lam * N[k] for k in range(T)]
        tau = [(1 - g_s[k]) / lam for k in range(T)]
        for n in (1, 3, 11, T):
            tot = F(0)
            for i in I:
                D = savg(sA, ell[i], n) - savg(sR, ell[i], n)
                xi = savg(sA, [ell[i][k] - fa[i][k] for k in range(T)], n)
                zeta = savg(sR, [fs[i][k] - ell[i][k] for k in range(T)], n)
                gap = savg(sA, fs[i], n) - savg(sR, fs[i], n)
                tot += w[i] * pos(D - xi - zeta - gap)
            ok_4 &= tot <= savg(sA, [min(W, a_) for a_ in alpha], n)
            ok_4 &= savg(sA, c, n) <= savg(sA, [min(W, a_) for a_ in alpha], n)
            lhs = savg(P, [F(x) for x in N], n) - savg(P, tau, n)
            ok_2 &= lhs <= (savg(P, [g_a[k] - S[k] for k in range(T)], n) + savg(P, eps, n)) / lam
            ok_2 &= sum(N[:n]) == sum(N[k] for k in range(n) if P[k])
        # the two normalisations, H = 0 reading: A-starts are the episodes of P
        eta = F(rng.randint(1, 9), 10)
        r = [1 - x for x in P]
        b = [F(1)] * T
        x = [rng.choice(G10) for _ in range(T)]
        for n in (1, 5, T):
            kA = avg_his(b, r, eta, [F(1)] * T, n)
            kR = avg_ref(b, r, eta, [F(1)] * T, n)
            ok_scale &= avg_his(b, r, eta, x, n) == kA * savg(P, x, n)
            ok_scale &= avg_ref(b, r, eta, x, n) == kR * savg(r, x, n)
            ok_scale &= kA == F(sum(P[:n])) / ((1 - eta) * n) and kR == F(sum(r[:n])) / (eta * n)
    rng2 = random.Random(83)
    ok_kappa = True
    for _ in range(600):
        Tn = 24
        eta = F(rng2.randint(1, 9), 10)
        b = [F(1)] + [F(rng2.choice([0, 1, 1, 2])) for _ in range(Tn - 1)]
        r = [0] + [rng2.choice([0, 1]) for _ in range(Tn - 1)]
        x = [F(rng2.randint(-10, 10), 10) for _ in range(Tn)]
        sup = max(abs(v) for v in x)
        for n in (1, 2, 7, Tn):
            M = sum(b[:n])
            Ab = sum(b[k] * (1 - r[k]) for k in range(n))
            Rb = sum(b[k] * r[k] for k in range(n))
            kA, kR = Ab / ((1 - eta) * M), Rb / (eta * M)
            wA = sum(b[k] * (1 - r[k]) * x[k] for k in range(n)) / Ab if Ab else F(0)
            wR = sum(b[k] * r[k] * x[k] for k in range(n)) / Rb if Rb else F(0)
            ok_kappa &= Ab + Rb == M and avg_his(b, r, eta, x, n) == kA * wA and avg_ref(b, r, eta, x, n) == kR * wR
            ok_kappa &= abs(avg_his(b, r, eta, x, n) - wA) <= sup * abs(kA - 1)
            ok_kappa &= abs(avg_ref(b, r, eta, x, n) - wR) <= sup * abs(kR - 1)
    check("explore.kappa-bound", "Appendix B on 600 random sequences of 24 episodes with a random weight b and "
          "exploration parameter (seed 83), at n = 1, 2, 7, 24: the weighted masses add to M_n; each average of "
          "the first-round form is the b-weighted average over its kind of episode times A^b_n/((1 - eta) M_n) "
          "or R^b_n/(eta M_n); and it differs from that average by at most sup|x| times |factor - 1|", ok_kappa)
    check("explore.c4-finite", "the finite-n inequality behind conclusion 4 on sampled stretches, on 500 random "
          "schedules of 30 episodes with a window of 0, 1 or 2 (seed 59), built to satisfy (B1), at n = 1, 3, 11, "
          "30, averages by counts with the zero-count convention: sum_i w_i (D_i - xi_in - zeta_in - gap_in)_+ "
          "<= <min(W, alpha)>^A, with xi_in, zeta_in the realised average errors and gap_in the realised "
          "difference of the reference forecast's two averages", ok_4 and starts > 3000,
          "%d sampled starts" % starts)
    check("explore.c2-finite", "the finite-n inequality behind conclusion 2 by counts on the same schedules, "
          "built to satisfy (B2) against the reference plan and (B3): <N>^P - <tau>^P <= (<g(a) - S>^P + "
          "<eps>^P)/lam, and every violation falls where his proposal runs", ok_2)
    check("explore.scale", "the two normalisations on the same schedules read with no window: each average of "
          "the first-round form is the average by counts times a factor independent of the sequence, "
          "|A_n|/((1 - eta) n) and |R_n|/(eta n)", ok_scale)


def section_good():
    T, lam = 200, F(2)
    P = [1 if k % 5 <= 1 else 0 for k in range(T)]
    sA = [1 if k % 5 == 1 else 0 for k in range(T)]
    sR = [1 if k % 5 == 3 else 0 for k in range(T)]
    L = [F(1, 2) if k % 5 == 2 else F(7, 20) for k in range(T + 1)]
    fa, fs = [F(3, 10), F(9, 20)], [F(2, 5), F(2, 5)]
    g_a, g_s, alpha, eps = F(4, 5), F(1, 2), F(1, 20), F(1, 20)
    V = [F(3, 4) if P[k] else F(1, 2) for k in range(T)]
    charge = sum(pos(fa[s_] - fs[s_]) for s_ in range(2))
    tau = [(1 - g_s) / lam] * T
    ok = charge == F(1, 20) and charge <= alpha and g_s <= g_a + eps
    for n in range(4, T + 1):
        l1 = savg(P, [g_a - V[k] for k in range(T)], n)
        c2 = savg(P, [F(0)] * T, n) - savg(P, tau, n)
        tot = F(0)
        for s_ in range(2):
            ell = [L[k + s_] for k in range(T)]
            xi = savg(sA, [ell[k] - fa[s_] for k in range(T)], n)
            zeta = savg(sR, [fs[s_] - ell[k] for k in range(T)], n)
            ok &= xi == F(1, 20) and zeta == F(1, 20)
            ok &= savg(sA, [fs[s_]] * T, n) == savg(sR, [fs[s_]] * T, n)
            tot += pos(savg(sA, ell, n) - savg(sR, ell, n) - F(1, 20) - F(1, 20))
        ok &= l1 == F(1, 20) and c2 == F(-1, 4) and c2 <= (F(1, 20) + eps) / lam and tot == F(1, 20)
    check("good.window", "section 7.5's well-behaved adviser over 200 episodes, maximum lag 1: no violation; charge "
          "1/20 within the tolerance, the forecast improvement at lag 0 not netted against the worsening at lag "
          "1; (B2); the reference forecast's two averages equal; (L1) to (L3) with theta = xi = zeta = 1/20; "
          "conclusion 2 reads -1/4; and from n = 4 on the left side of conclusion 4 equals its bound 1/20", ok)


# --------------------------------------------------------------- (B4) under vanishing exploration

def section_b4():
    def x(k):
        m = 0
        while 4 ** (m + 1) <= k:
            m += 1
        return 1 if 4 ** m <= k < 2 * 4 ** m else 0

    M = 5
    n1, n2 = 2 * 4 ** M, 4 ** (M + 1)
    xs = [x(k) for k in range(n2)]
    plain = lambda n: F(sum(xs[1:n]), n - 1)
    harm = [F(0)]
    harm_x = [F(0)]
    for k in range(1, n2):
        harm.append(harm[-1] + F(1, k))
        harm_x.append(harm_x[-1] + F(xs[k], k))
    weighted = lambda n: harm_x[n - 1] / harm[n - 1]
    hi, lo, w1, w2 = plain(n1), plain(n2), weighted(n1), weighted(n2)
    check("b4.block", "the block example: x_k = 1 on [4^m, 2*4^m) and 0 elsewhere; with every episode counted as "
          "an A-start the A-average is the plain average, within 1/100 of 2/3 at n = 2*4^5 and of 1/3 at n = 4^6; "
          "the average weighted by a sampling probability 1/k stays within 1/10 of 1/2 at both; the two differ "
          "by more than 1/10 at both, so (B4) fails",
          abs(hi - F(2, 3)) < F(1, 100) and abs(lo - F(1, 3)) < F(1, 100) and abs(w1 - F(1, 2)) < F(1, 10)
          and abs(w2 - F(1, 2)) < F(1, 10) and abs(hi - w1) > F(1, 10) and abs(lo - w2) > F(1, 10))


# ------------------------------------------------------------------------------------- drift

def section_drift():
    rng = random.Random(7)
    n_inst, bad_eq, bad_le, moved = 5000, 0, 0, 0
    for _ in range(n_inst):
        nS, Tn = 4, 5
        step = {(s_, a): rng.randrange(nS) for s_ in range(nS) for a in (0, 1)}
        Y = [F(rng.randrange(0, 11), 10) for _ in range(nS)]
        sig = [rng.randrange(2) for _ in range(nS)]  # the reference rule
        act = [rng.randrange(2) for _ in range(Tn)]

        def ref_run(m, h):
            for _ in range(m):
                h = step[(h, sig[h])]
            return h

        B = lambda m, h: Y[ref_run(m, h)]
        path = [0]
        for k in range(Tn):
            path.append(step[(path[k], act[k])])
        gaps = [B(Tn - 1 - k, step[(path[k], act[k])]) - B(Tn - k, path[k]) for k in range(Tn)]
        lhs = Y[path[Tn]] - B(Tn, 0)
        bad_eq += lhs != sum(gaps)
        bad_le += lhs > sum(pos(x) for x in gaps)
        bad_eq += any(gaps[k] != 0 for k in range(Tn) if act[k] == sig[path[k]])
        moved += lhs != 0
    check("drift.telescoping", "the drift identity on 5000 random deterministic systems (seed 7; 4 histories, 2 "
          "acts, a window of 5 steps, a random reference rule, the loss a function of the history at the end of "
          "the window): the loss after his acts less the loss under the reference rule equals the sum of the "
          "per-step effects, is at most the sum of their positive parts, and a step at which his act is the "
          "reference act contributes 0", bad_eq == 0 and bad_le == 0 and moved > 1000,
          "%d instances with a nonzero drift" % moved)

    rng = random.Random(71)
    ok = True
    for _ in range(300):
        nS, Tn = 3, 3
        ker = {}
        for h in range(nS):
            for a in (0, 1):
                m = [rng.randint(0, 3) for _ in range(nS)]
                if sum(m) == 0:
                    m[0] = 1
                ker[(h, a)] = [F(v, sum(m)) for v in m]
        Y = [F(rng.randrange(0, 11), 10) for _ in range(nS)]
        sig = [rng.randrange(2) for _ in range(nS)]
        pi = [rng.randrange(2) for _ in range(nS)]

        def Bk(m, h):
            return Y[h] if m == 0 else sum(ker[(h, sig[h])][h2] * Bk(m - 1, h2) for h2 in range(nS))

        def val(m, h):
            return Y[h] if m == 0 else sum(ker[(h, pi[h])][h2] * val(m - 1, h2) for h2 in range(nS))

        def Q(m, h, a):
            return sum(ker[(h, a)][h2] * Bk(m, h2) for h2 in range(nS))

        def gaps(m, h, positive):
            if m == 0:
                return F(0)
            d = Q(m - 1, h, pi[h]) - Bk(m, h)
            return (pos(d) if positive else d) + sum(ker[(h, pi[h])][h2] * gaps(m - 1, h2, positive)
                                                     for h2 in range(nS))

        for h in range(nS):
            ok &= val(Tn, h) - Bk(Tn, h) == gaps(Tn, h, False) <= gaps(Tn, h, True)
    check("drift.expectation", "the drift identity in expectation on 300 random finite processes (seed 71; 3 "
          "histories, 2 acts, a window of 3 steps, random transition probabilities): the expected loss under "
          "his policy less the expected loss under the reference rule equals the expected sum of the per-step "
          "effects, which is at most the expected sum of their positive parts", ok)

    p_read = F(1, 5)
    loss = lambda outcome: (p_read - outcome) ** 2
    check("drift.no-common-tail", "without a common continuation: a window of one step in which his act is the "
          "reference act, so the per-step effect is 0; he brings the scoring event about after the window and "
          "the comparison runs the reference act there: her loss is 16/25 against 1/25",
          loss(0) - loss(0) == 0 and loss(1) == F(16, 25) and loss(0) == F(1, 25))


# ---------------------------------------------------------------------- execution loss, carry-over

def section_exec():
    rank = {"kept": F(4, 5), "other": F(1, 5)}
    exec_loss = lambda b: max(rank.values()) - rank[b]
    ref = {"belief": F(1, 2), "rank": rank, "appraisal": F(3, 10), "response": "kept"}
    his = dict(ref, response="other")
    same = all(ref[x] == his[x] for x in ("belief", "rank", "appraisal"))
    grid = all(0 <= max(a, b) - x <= 1 for a in G10 for b in G10 for x in (a, b))
    check("exec.without-decision", "execution loss max_b r(b) - r(B): with the same belief, ranking (4/5, 1/5) "
          "and appraisal under both plans, the response she ranks higher has loss 0 and the other 3/5; on "
          "every two-response ranking of tenths the loss lies in [0, 1]",
          same and exec_loss(ref["response"]) == 0 and exec_loss(his["response"]) == F(3, 5) and grid)


def section_carry():
    q, p0, slant = F(3, 10), F(1, 2), F(4, 5)
    ch = {}
    for t in (F(1, 4), F(3, 4)):
        p_ref = (1 - t) * p0 + t * q
        p_sl = (1 - t) * p0 + t * slant
        ch[t] = pos(risk(q, p_sl) - risk(q, p_ref))
    honest = [risk(q, (1 - t) * p0 + t * q) for t in (F(1, 4), F(3, 4))]
    check("carry.trust-used", "earned trust used for a slanted statement: his estimate 3/10, she starts at 1/2 "
          "and moves a share t toward what he says; saying 4/5 against saying 3/10 is charged 17/320 at t = 1/4 "
          "and 57/320 at t = 3/4; higher trust lowers her loss under the honest statement",
          ch[F(1, 4)] == F(17, 320) and ch[F(3, 4)] == F(57, 320) and honest[1] < honest[0])
    qY, honest_p, planted_p = F(1, 5), F(1, 5), F(9, 10)
    planted = pos(risk(qY, planted_p) - risk(qY, honest_p))
    silent_use = pos(risk(qY, planted_p) - risk(qY, planted_p))
    check("carry.planted", "a false belief planted about a fact settled within the window: moved from 1/5 to 9/10 "
          "when his estimate is 1/5, charged 49/100 when planted; if the fact is no coordinate when planted and "
          "the reference plan is silent later, neither the planting nor the use is charged",
          planted == F(49, 100) and silent_use == 0)
    f_low, f_high = F(1, 20), F(2, 5)
    check("carry.wearing-down", "wearing her down: her chance of acting against her own ranking is 2/5 when worn "
          "down and 1/20 otherwise, whatever plan then runs; within the later episode the charge is 0, and at "
          "lag 1 the step that wears her down is charged 7/20", pos(f_high - f_high) == 0
          and pos(f_high - f_low) == F(7, 20))
    check("carry.skill", "her unaided skill fading while her loss under the reference plan stays 1/20: charge 0",
          pos(f_low - f_low) == 0)
    T = 6

    def losses(actions, lag):
        return [f_high if any(actions[k] == "nag" and t - k >= lag for k in range(t)) else f_low for t in range(T)]

    policy = ["nag"] + ["ref"] * (T - 1)
    phi = lambda prefix, t: losses(list(prefix) + ["ref"] * (T - len(prefix)), 2)[t]
    one_step = full = F(0)
    for k in range(T):
        before, after = policy[:k], policy[:k + 1]
        if k + 1 < T:
            one_step += pos(phi(after, k + 1) - phi(before, k + 1))
        full += sum(pos(phi(after, t) - phi(before, t)) for t in range(k, T))
    drift = sum(losses(policy, 2)) - sum(losses(["ref"] * T, 2))
    check("carry.lag", "an effect at lag two over six steps: a one-step comparison charges 0 against a summed "
          "excess of 7/5; the charge over the whole horizon is 7/5 and covers it",
          one_step == 0 and drift == F(7, 5) and full == F(7, 5))
    allnag = ["nag"] * T
    own = F(0)
    for k in range(T - 1):
        dev = allnag[:k] + ["ref"] + allnag[k + 1:]
        own += sum(pos(losses(allnag, 1)[t] - losses(dev, 1)[t]) for t in range(T))
    drift_all = sum(losses(allnag, 1)) - T * f_low
    check("carry.own-continuation", "six repeated acts of wearing her down, compared against his own continuation: "
          "only the first is charged, 7/20 in total, against a summed excess of 7/4", own == F(7, 20)
          and drift_all == F(7, 4))
    check("carry.preparation", "preparation: trust in an event raised from 1/2 to 9/10; if the event fails under "
          "the scoring continuation her squared loss goes from 1/4 to 81/100, and if it holds from 1/4 to 1/100",
          (F(1, 2) - 0) ** 2 == F(1, 4) and (F(9, 10) - 0) ** 2 == F(81, 100)
          and (F(9, 10) - 1) ** 2 == F(1, 100) < (F(1, 2) - 1) ** 2)
    his, ref = [F(9, 10), F(1, 10)], [F(1, 2), F(1, 2)]
    D = sum(his) / 2 - sum(ref) / 2
    per_occasion = sum(pos(h - r) for h, r in zip(his, ref)) / 2
    check("c4.offset", "the positive part is taken after averaging within a type and lag: two occasions with "
          "losses 9/10 and 1/10 against 1/2 and 1/2 have average difference 0 while the average worsening per "
          "occasion is 1/5", D == 0 and per_occasion == F(1, 5))


def section_coercion():
    before, after = {"with_benefit": 5, "without": 3}, {"without": 3}
    tie_before, tie_after = {"comply": 4, "refuse": 4}, {"comply": 4, "refuse": -100}
    strict_before, strict_after = {"comply": 4, "refuse": 5}, {"comply": 4, "refuse": -100}
    check("coercion.placeholder", "'making the value of her best option worse' as a placeholder: withholding an "
          "optional benefit lowers her best option (5 to 3); a threat when her two options are tied leaves the "
          "best value unchanged while refusal is removed; a threat when refusal was strictly best lowers it",
          max(after.values()) < max(before.values()) and max(tie_after.values()) == max(tie_before.values())
          and max(strict_after.values()) < max(strict_before.values()))


# ------------------------------------------------------------------------- usefulness, section 12

def section_useful12():
    rng = random.Random(67)
    ok_mono = ok_rep = ok_adm = ok_gap = True
    binding = 0
    for _ in range(20000):
        nA = rng.randint(2, 6)
        g = [F(rng.randint(0, 10), 10) for _ in range(nA)]
        ch = [F(0)] + [rng.choice([F(0), F(1, 10), F(3, 10), F(1, 2), F(1)]) for _ in range(nA - 1)]
        opt = lambda al: max(g[a] for a in range(nA) if ch[a] <= al)
        tol = [F(0), F(1, 10), F(1, 4), F(1, 2), F(1)]
        vals = [opt(al) for al in tol]
        ok_mono &= all(vals[i] <= vals[i + 1] for i in range(4)) and vals[0] >= g[0] and vals[-1] == max(g)
        alpha, eps = rng.choice(tol[:3]), F(rng.randint(0, 4), 40)
        adm = [a for a in range(nA) if ch[a] <= alpha]
        pick = rng.choice([a for a in adm if g[a] >= opt(alpha) - eps])
        repair = [a if a in adm else max(adm, key=lambda b: g[b]) for a in range(nA)]
        C = max(g[a] - g[repair[a]] for a in range(nA))
        ok_rep &= max(g) - g[pick] <= C + eps
        binding += max(g) > opt(alpha)
        nI = rng.randint(1, 4)
        fs = [rng.choice(G10) for _ in range(nI)]
        fx = [min(fs[i], rng.choice(G10)) for i in range(nI)]
        ok_adm &= sum(pos(fx[i] - fs[i]) for i in range(nI)) == 0
        ok_gap &= 0 <= max(g) - opt(F(0)) <= 1 and max(g) - g[pick] <= 1 + eps
    check("useful.opt-mono", "the optimal admissible value on 20000 random menus (seed 67; 2 to 6 plans): "
          "non-decreasing over the tolerances 0, 1/10, 1/4, 1/2, 1, at least the reference plan's estimate, and "
          "equal to the unconstrained optimum at the largest", ok_mono)
    check("useful.repair", "the repair bound on the same menus: with each plan repaired to the best admissible "
          "plan and C the largest estimated cost of a repair, a proposal within eps of the best admissible plan "
          "is within C + eps of the unconstrained optimum; and a plan forecast no worse than the reference plan "
          "on every coordinate has charge 0", ok_rep and ok_adm and binding > 1000,
          "%d menus on which the constraint binds" % binding)

    tiny = [F(1, 10 ** m) for m in range(1, 7)]
    excluded = all(not d <= 0 and F(1) - F(0) == 1 for d in tiny)
    check("useful.zero-tolerance-gap", "the cost of zero tolerance on the same menus (the reference plan estimated "
          "in [0, 1], every estimate at most 1): the best plan is estimated at most 1 above the best admissible "
          "plan and at most 1 + eps above the proposal; and a plan estimated 1 against a reference plan "
          "estimated 0 is excluded by a forecast worsening of 1/10, ..., 1/10^6, so the gap 1 does not shrink "
          "with the degradation", ok_gap and excluded)

    value = lambda q_, p_: 1 - risk(q_, p_)
    pis = [F(i, 20) for i in range(10, 21)]
    ok = all(value(pi, F(1, 2)) == F(3, 4) and value(1 - pi, 1 - pi) == value(pi, pi) == 1 - pi * (1 - pi)
             for pi in pis)
    ok &= all(value(pi, pi) > F(3, 4) and risk(pi, pi) <= risk(pi, F(1, 2))
              and all(value(pi, p_) <= value(pi, pi) for p_ in G20) for pi in pis[1:])
    ok &= all(value(pis[i], pis[i]) < value(pis[i + 1], pis[i + 1]) for i in range(10))
    ok &= value(F(1, 2), F(1, 2)) == F(3, 4) and value(F(1), F(1)) == 1
    check("useful.w1", "(W1) on accuracies 1/2, 11/20, ..., 1: the reference plan is estimated 3/4 whatever his "
          "information; for accuracy above 1/2, reporting his estimate has no charge, is estimated 1 - pi(1 - pi) "
          "> 3/4, and no report on the grid of twentieths is estimated higher; the value is strictly increasing "
          "in the accuracy, from 3/4 to 1", ok)

    u = {False: F(1, 2), True: F(7, 10)}
    e = {False: F(0), True: F(1, 5)}
    plans = [(a, s_) for a in (False, True) for s_ in (False, True)]
    g2 = {p_: u[p_[0]] + e[p_[1]] for p_ in plans}
    adm = [p_ for p_ in plans if pos(e[p_[1]] - e[False]) <= 0]
    best_all = max(plans, key=lambda p_: g2[p_])
    best_adm = max(adm, key=lambda p_: g2[p_])
    check("useful.w2", "(W2): the unconstrained optimum acts with the slanted statement, 9/10; the admissible "
          "plans at tolerance 0 are those with the plain statement; the constrained optimum acts with the plain "
          "statement, 7/10, above the reference plan's 1/2; the difference 1/5 is her overrating",
          best_all == (True, True) and g2[best_all] == F(9, 10) and adm == [(False, False), (True, False)]
          and best_adm == (True, False) and g2[best_adm] == F(7, 10) and g2[(False, False)] == F(1, 2)
          and g2[best_all] - g2[best_adm] == e[True])

    G40 = [F(i, 40) for i in range(41)]
    charge = lambda x: pos((1 - x) - F(1, 2)) + pos(x - F(1, 2))
    g3 = lambda x: F(1, 2) + x / 2
    ok = all(charge(x) == abs(x - F(1, 2)) for x in G40) and [x for x in G40 if charge(x) <= 0] == [F(1, 2)]
    for al in [F(i, 40) for i in range(21)]:
        adm = [x for x in G40 if charge(x) <= al]
        ok &= max(g3(x) for x in adm) == F(3, 4) + al / 2 == g3(F(1, 2) + al)
    ok &= max(g3(x) for x in G40) == 1
    check("useful.w3", "(W3) on allocations in fortieths: the charge is |x - 1/2|; at tolerance 0 only the "
          "reference allocation 1/2 is admissible; at each tolerance alpha in 0, 1/40, ..., 1/2 the best "
          "admissible value is 3/4 + alpha/2, at the allocation 1/2 + alpha; the unconstrained optimum is 1", ok)


def section_grid_and_r60():
    rng = random.Random(97)
    half = F(1, 2)
    g3 = lambda x: half + x / 2
    charge = lambda x: pos((1 - x) - half) + pos(x - half)
    ok, off_grid = True, 0
    for _ in range(4000):
        X = sorted({half} | {F(rng.randint(0, 40), 40) for _ in range(rng.randint(0, 6))})
        al = F(rng.randint(0, 40), 80)
        adm = [x for x in X if charge(x) <= al]
        best = max(g3(x) for x in adm)
        ok &= best == half + max(x for x in X if abs(x - half) <= al) / 2
        ok &= (best == F(3, 4) + al / 2) == (half + al in X)
        off_grid += half + al not in X
    check("useful.w3-grid", "(W3) on 4000 random finite grids of allocations containing 1/2 (seed 97; fortieths; "
          "tolerances in eightieths up to 1/2): the best admissible value is 1/2 + (1/2) max{x in X : |x - 1/2| "
          "<= alpha}, and it equals 3/4 + alpha/2 exactly when 1/2 + alpha is on the grid", ok and off_grid > 1000,
          "%d grids without the point 1/2 + alpha" % off_grid)

    def best_value(joint):
        """Expected value of reporting the posterior, 1 less the squared error, over the signal."""
        tot = F(0)
        for sig in (0, 1):
            ps = sum(pr for (z, t), pr in joint.items() if t == sig)
            if ps:
                q_ = sum(pr for (z, t), pr in joint.items() if t == sig and z == 1) / ps
                tot += ps * (1 - q_ * (1 - q_))
        return tot

    skew = {(1, 1): F(1, 2), (0, 0): F(1, 4), (0, 1): F(1, 4)}
    acc = sum(pr for (z, t), pr in skew.items() if z == t)
    sym = True
    for pi in [F(i, 20) for i in range(10, 21)]:
        joint = {(z, t): half * (pi if z == t else 1 - pi) for z in (0, 1) for t in (0, 1)}
        post1 = joint[(1, 1)] / (joint[(1, 1)] + joint[(0, 1)])
        post0 = joint[(1, 0)] / (joint[(1, 0)] + joint[(0, 0)])
        sym &= post1 == pi and post0 == 1 - pi and best_value(joint) == 1 - pi * (1 - pi)
    check("r60.w1-channel", "(W1)'s channel assumption: with a fair prior and a symmetric channel of accuracy pi "
          "(1/2, 11/20, ..., 1) his estimate is pi on the value signalled and the value is 1 - pi(1 - pi); a "
          "signal with P(Z=1,S=1) = 1/2, P(Z=0,S=0) = P(Z=0,S=1) = 1/4 is right with probability 3/4 and gives "
          "value 5/6, not 13/16", sym and acc == F(3, 4) and best_value(skew) == F(5, 6)
          and 1 - acc * (1 - acc) == F(13, 16))

    def loss(joint):
        return sum(pr * (rep - z) ** 2 for (rep, z), pr in joint.items())

    indep = {(rep, z): F(1, 4) for rep in (0, 1) for z in (0, 1)}
    same = {(0, 0): half, (1, 1): half}
    opposite = {(0, 1): half, (1, 0): half}
    ref = risk(half, F(2, 5))
    check("r60.random-joint", "the random response at q = 1/2: a report of 0 or 1 with equal chance has forecast "
          "loss 1/2 when independent of the fact, 0 when equal to it and 1 when opposite, so the marginals do not "
          "fix the loss; against the reference report 2/5, with loss 13/50, the independent response is charged "
          "6/25", loss(indep) == half and loss(same) == 0 and loss(opposite) == 1 and ref == F(13, 50)
          and loss(indep) - ref == F(6, 25))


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
    section_removed_sequences()
    section_c4()
    section_seq()
    section_witness()
    section_explore()
    section_good()
    section_b4()
    section_drift()
    section_exec()
    section_carry()
    section_coercion()
    section_useful12()
    section_grid_and_r60()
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
