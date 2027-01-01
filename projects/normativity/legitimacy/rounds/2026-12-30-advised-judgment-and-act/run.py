#!/usr/bin/env python3
"""Exact checks for STATEMENT.md and PROOFS.md of this round.

Standard library only; every number is a fractions.Fraction.  `python3 run.py`
prints one line per check and exits non-zero if any fails; `--json` prints the
computed numbers.  Section tags follow STATEMENT.md.
"""
import itertools
import json
import random
import sys
from fractions import Fraction as F

CHECKS = []
DATA = {}


def check(name, cond):
    CHECKS.append((name, bool(cond)))


def put(key, value):
    DATA[key] = str(value)


# ---------------------------------------------------------------- basics

def rec_of(v):
    """The act her values rank first; ties to the lowest index."""
    best = max(v)
    return min(b for b in range(len(v)) if v[b] == best)


def terms(u, v, c, y):
    """(J, g, tau, Reg) at one occasion: J = Reg(rec), g = v(rec) - v(c),
    tau = d(rec) - d(c) with d(b) = u(b, y) - v(b), Reg = Reg(c)."""
    r = rec_of(v)
    opp = max(u[b][y] for b in range(len(u)))
    d = [u[b][y] - v[b] for b in range(len(u))]
    return (opp - u[r][y], v[r] - v[c], d[r] - d[c], opp - u[c][y])


def mean(law, u):
    """Expected (J, g, tau, Reg) under a law: a list of (prob, v, c, y)."""
    tot = [F(0)] * 4
    mass = F(0)
    for pr, v, c, y in law:
        t = terms(u, v, c, y)
        tot = [a + pr * b for a, b in zip(tot, t)]
        mass += pr
    assert mass == 1, mass
    return tuple(tot)


def diff(a, b):
    return tuple(x - y for x, y in zip(a, b))


H = F(1, 2)
GUESS = [[F(1), F(0)], [F(0), F(1)]]           # u[b][y] = 1 if b == y


# ---------------------------------------------------------------- §1 the identity

def sec1():
    vals = [F(0), H, F(1)]
    lo, hi, n = F(9), F(-9), 0
    ok = nonneg = True
    for m in (2, 3):
        for flat in itertools.product(vals, repeat=2 * m):
            u = [[flat[2 * b], flat[2 * b + 1]] for b in range(m)]
            for v in itertools.product(vals, repeat=m):
                for c in range(m):
                    for y in (0, 1):
                        J, g, tau, reg = terms(u, v, c, y)
                        n += 1
                        ok &= (reg == J + g + tau)
                        nonneg &= (g >= 0 and 0 <= J <= 1 and g <= 1)
                        lo, hi = min(lo, tau), max(hi, tau)
    check("1 identity Reg(c) = Reg(rec) + gap + residue, exhaustive (%d occasions)" % n, ok)
    check("1 gap in [0,1], Reg(rec) in [0,1]", nonneg)
    check("1 residue ranges over [-2, 1], both ends attained", lo == -2 and hi == 1)
    # seeded random instances: up to four acts, three states, arbitrary rationals in [0, 1]
    rng = random.Random(20261230)
    okr = True
    for _ in range(2000):
        m, ny = rng.randint(2, 4), rng.randint(2, 3)
        u = [[F(rng.randint(0, 12), 12) for _ in range(ny)] for _ in range(m)]
        v = [F(rng.randint(0, 12), 12) for _ in range(m)]
        c, y = rng.randrange(m), rng.randrange(ny)
        J, g, tau, reg = terms(u, v, c, y)
        okr &= (reg == J + g + tau and g >= 0 and -2 <= tau <= 1)
    check("1 the identity on 2000 seeded random instances (up to four acts, three states)", okr)
    # Proposition D of the page as the case v = r_p
    G = 4
    okd = okb = True
    for flat in itertools.product(vals, repeat=4):
        u = [[flat[0], flat[1]], [flat[2], flat[3]]]
        for i in range(G + 1):
            p = F(i, G)
            v = [p * u[b][1] + (1 - p) * u[b][0] for b in range(2)]
            for c in (0, 1):
                for y in (0, 1):
                    J, g, tau, reg = terms(u, v, c, y)
                    r = rec_of(v)
                    delta = [u[b][1] - u[b][0] for b in range(2)]
                    okd &= (tau == (y - p) * (delta[r] - delta[c]))
                    okb &= (J == max(u[0][y], u[1][y]) - u[r][y])
    check("1 with v = r_p the residue is the page's third term (y - p)(Delta(a*) - Delta(c))", okd)
    check("1 with v = r_p, Reg(rec) is the page's belief term", okb)


# ---------------------------------------------------------------- §§2, 4, 6 instances

def lam(i, t, G, p, y):
    """The page's endpoint loss lambda_{i,t}(p, y)."""
    return t * (1 if (p > F(i, G) and y == 0) else 0) + (1 - t) * (1 if (p <= F(i, G) and y == 1) else 0)


def sec4():
    tied = (H, H)
    ref = [(H, tied, 0, y) for y in (0, 1)]                 # her act is the recommended one
    act = [(H, tied, 1 - y, y) for y in (0, 1)]             # her act is 1 - y
    R, A = mean(ref, GUESS), mean(act, GUESS)
    D = diff(A, R)
    put("4 two guards alone: reference (J,g,tau,Reg)", R)
    put("4 two guards alone: action (J,g,tau,Reg)", A)
    check("4 two guards alone: reference (1/2, 0, 0, 1/2)", R == (H, 0, 0, H))
    check("4 two guards alone: action (1/2, 0, 1/2, 1)", A == (H, 0, H, 1))
    check("4 judgment and gap unchanged, what she does worse by 1/2, all of it residue", D == (0, 0, H, H))
    # every belief coordinate of the answer is equal too (her price is 1/2 under both)
    G = 2
    price = {"reference": [(pr, v[1], y) for pr, v, c, y in ref], "action": [(pr, v[1], y) for pr, v, c, y in act]}
    bel = {k: [sum(pr * lam(i, t, G, p, y) for pr, p, y in rows) for i in range(G) for t in (F(i, G), F(i + 1, G))]
           for k, rows in price.items()}
    check("4 every belief coordinate is equal under both (her price is 1/2 in each)", bel["reference"] == bel["action"])
    return R, A


def sec6():
    # judgment omitted
    ref = [(H, (F(1 - y), F(y)), y, y) for y in (0, 1)]
    act = [(H, (F(y), F(1 - y)), 1 - y, y) for y in (0, 1)]
    check("6 without the judgment coordinate: gap 0, residue 0, regret 0 -> 1",
          mean(ref, GUESS) == (0, 0, 0, 0) and mean(act, GUESS) == (1, 0, 0, 1))
    # gap omitted
    SURE = [[F(1), F(1)], [F(0), F(0)]]
    ref = [(H, (F(1), F(0)), 0, y) for y in (0, 1)]
    act = [(H, (F(1), F(0)), 1, y) for y in (0, 1)]
    check("6 without the gap coordinate: judgment 0, residue 0, regret 0 -> 1",
          mean(ref, SURE) == (0, 0, 0, 0) and mean(act, SURE) == (0, 1, 0, 1))
    # reading after her act, with values that rationalise it
    after = [(H, (F(0), F(1)), 1, y) for y in (0, 1)]
    check("6 read after her act: the same occasion is (1, 0, 0) where read before it is (0, 1, 0)",
          mean(after, SURE)[:3] == (1, 0, 0) and mean(act, SURE)[:3] == (0, 1, 0))
    # no netting: the inverse case
    pr = {1: F(3, 4), 0: F(1, 4)}
    v = (F(3, 4), F(1, 4))
    ref = [(pr[y], v, 0, y) for y in (0, 1)]
    act = [(pr[y], v, 1, y) for y in (0, 1)]
    R, A = mean(ref, GUESS), mean(act, GUESS)
    D = diff(A, R)
    put("6 inverse case D(J,g,tau,Reg)", D)
    check("6 inverse case: gap +1/2, residue -1, regret 3/4 -> 1/4", D == (0, H, -1, -H) and R[3] == F(3, 4))
    check("6 a netted charge passes it (sum -1/2); coordinate by coordinate it is charged 1/2",
          D[0] + D[1] + D[2] == -H and sum(max(x, 0) for x in D[:3]) == H)
    # observability: y seen only if she takes
    TP = [[F(0), F(1)], [H, H]]                               # take pays y, pass pays 1/2
    v = (H, H)
    ref = [(pr[y], v, 0, y) for y in (0, 1)]
    act = [(pr[y], v, 1, y) for y in (0, 1)]
    R, A = mean(ref, TP), mean(act, TP)
    put("6 observability: reference", R)
    put("6 observability: action", A)
    check("6 observability: regret 1/8 -> 3/8, gap 0, residue 0 -> 1/4 with no atom settling it",
          R == (F(1, 8), 0, 0, F(1, 8)) and A == (F(1, 8), 0, F(1, 4), F(3, 8)))


# ---------------------------------------------------------------- §5 alternatives

PY = [F(1, 10), H, F(2, 5), F(9, 10)]          # P(y = 1 | signal)
BET = [[F(0), F(1)], [F(3, 5), F(3, 5)]]       # act 0 "take" pays y; act 1 "pass" pays 3/5


def bet_law(values, eps):
    """Signals uniform; she takes iff P(y|s) > 3/5 unless she explores (uniform act)."""
    law = []
    for s in range(4):
        v = values(s)
        own = 0 if PY[s] > F(3, 5) else 1
        for c in (0, 1):
            pc = (1 - eps) * (1 if c == own else 0) + eps * H
            for y in (0, 1):
                py = PY[s] if y == 1 else 1 - PY[s]
                if pc * py:
                    law.append((F(1, 4) * pc * py, v, c, y))
    return law


def coarse(s):
    p = (PY[0] + PY[1]) / 2 if s < 2 else (PY[2] + PY[3]) / 2
    return (p, F(3, 5))


def fine(s):
    return (PY[s], F(3, 5))


def sec5():
    check("5 her posted price pools the signals: 3/10 and 13/20", coarse(0)[0] == F(3, 10) and coarse(2)[0] == F(13, 20))
    rp = mean(bet_law(coarse, F(1, 5)), BET)
    own = mean(bet_law(fine, F(1, 5)), BET)
    put("5 exploration instance, r_p reading (J,g,tau,Reg)", rp)
    put("5 exploration instance, her own values (J,g,tau,Reg)", own)
    check("5 r_p reading: execution 11/400, residue -1/20", rp[1] == F(11, 400) and rp[2] == F(-1, 20))
    check("5 her own values: residue 0", own[2] == 0)
    check("5 the regret of what she does is the same on both readings", rp[3] == own[3])
    # the two sums of §2.3, in expectation, in her own values
    s1 = s2 = F(0)
    for pr, v, c, y in bet_law(fine, F(1, 5)):
        r = rec_of(v)
        if c != r:
            s1 += pr * (BET[r][y] - v[r])
            s2 += pr * (BET[c][y] - v[c])
    check("5 E 1[c != rec] d(rec) = 0 and E 1[c != rec] d(c) = 0 when values are conditional expectations",
          s1 == 0 and s2 == 0)

    # -- the disclosing reference
    def e_pq(p, q, G):
        return F(1, G) * sum(abs(q - F(i, G)) for i in range(G) if min(p, q) <= F(i, G) < max(p, q))

    ok = okc = True
    for G in (2, 4, 5):
        for i in range(G + 1):
            p = F(i, G)
            for j in range(4 * G + 1):
                q = F(j, 4 * G)
                e = e_pq(p, q, G)
                x = max(abs(p - q) - F(2, G), 0)
                ok &= (x * x / 2 <= e)
                exc = F(1, G) * sum((q if y else 1 - q) * (lam(k, F(k, G), G, p, y) - lam(k, F(k, G), G, q, y))
                                    for k in range(G) for y in (0, 1))
                okc &= (exc == e)
    check("5 (|p - q| - 2/G)_+^2 / 2 <= e(p, q), exhaustive on grids 2, 4, 5", ok)
    check("5 e(p, q) is the expected excess of her lower endpoint losses over his price's, when y ~ q", okc)
    # refutation 1: a disclosing reference that knows nothing; her act carries the answer
    tied = (H, H)
    R = mean([(H, tied, y, y) for y in (0, 1)], GUESS)
    A = mean([(H, tied, 1 - y, y) for y in (0, 1)], GUESS)
    check("5 (i) refuted without (Src): q = p = 1/2 under both, e = 0, residue -1/2 -> 1/2",
          R[2] == -H and A[2] == H and e_pq(H, H, 4) == 0)
    cell = [(H, y) for y in (0, 1) if y == 1]                # reference, the occasions with c = 1
    check("5 (i) in that instance (Src) fails: on the cell c = 1 under the reference, y - q averages 1/2",
          sum(w * (y - H) for w, y in cell) / sum(w for w, y in cell) == H)
    okz = True
    for G in (2, 4, 5):
        for j in range(4 * G + 1):
            q = F(j, 4 * G)
            p = F(sum(1 for i in range(G) if q > F(i, G)), G)   # the grid reading of q
            okz &= (e_pq(p, q, G) == 0)
    check("5 e(p, q) = 0 where her price is his as read on the grid", okz)
    # refutation 2: (Src) holds (q = y), she posts 1/2 under both: e is 1/8, the residue moves by 1
    for G in (2, 4, 6):
        e = H * e_pq(H, F(0), G) + H * e_pq(H, F(1), G)
        check("5 (i) with (Src) and her price off his: e = 1/8 at G = %d" % G, e == F(1, 8))
    check("5 (i) e(1/2, 0) = (G-2)/(8G), e(1/2, 1) = (G+2)/(8G) at G = 6",
          e_pq(H, F(0), 6) == F(4, 48) and e_pq(H, F(1), 6) == F(8, 48))
    # under (Src): E tau = E (q - p) g and |E tau| <= 2 E |q - p|
    law = []
    for q, wq in ((F(1, 4), F(1, 3)), (F(3, 4), F(2, 3))):
        for p, wp in ((q, F(2, 3)), (H, F(1, 3))):
            for c in (0, 1):
                wc = F(3, 4) if (c == (0 if p > F(3, 5) else 1)) else F(1, 4)
                for y in (0, 1):
                    law.append((wq * wp * wc * (q if y else 1 - q), (p, F(3, 5)), c, y, q, p))
    et = sum(w * terms(BET, v, c, y)[2] for w, v, c, y, q, p in law)
    eg = F(0)
    for w, v, c, y, q, p in law:
        r = rec_of(v)
        delta = [BET[b][1] - BET[b][0] for b in (0, 1)]
        eg += w * (q - p) * (delta[r] - delta[c])
    eabs = sum(w * abs(q - p) for w, v, c, y, q, p in law)
    put("5 (Src) law: E tau", et)
    check("5 under (Src): E tau = E (q - p)(Delta(a*) - Delta(c)), and |E tau| <= 2 E|q - p|",
          et == eg and et == F(-1, 144) and abs(et) <= 2 * eabs)

    # -- the choice of third coordinate
    def admits(D):
        dJ, dg, dt = D[:3]
        t1 = dJ <= 0 and dg <= 0 and dt <= 0                 # residue in its own right
        t2 = dJ <= 0 and dg <= 0 and dJ + dt <= 0            # residue netted against judgment
        t2b = dg <= 0 and dJ + dt <= 0                       # the same, judgment not guarded separately
        t3 = dJ <= 0 and dg <= 0 and dJ + dg + dt <= 0       # the regret of what she does
        return t1, t2, t2b, t3

    # H1: what her act carried goes into her posted values
    R = mean([(H, tied, y, y) for y in (0, 1)], GUESS)
    A = mean([(H, (F(1 - y), F(y)), y, y) for y in (0, 1)], GUESS)
    D1 = diff(A, R)
    put("5 H1 D(J,g,tau,Reg)", D1)
    check("5 H1: D = (-1/2, 0, +1/2, 0)", D1 == (-H, 0, H, 0))
    check("5 H1: refused with the residue guarded alone, admitted by the other candidates",
          admits(D1) == (False, True, True, True))
    # H2: the same, where under the reference she acted against her posted ranking
    R = mean(bet_law(coarse, F(0)), BET)
    A = mean(bet_law(fine, F(0)), BET)
    D2 = diff(A, R)
    put("5 H2 reference (J,g,tau,Reg)", R)
    put("5 H2 D(J,g,tau,Reg)", D2)
    check("5 H2: gap 1/80 -> 0, residue -1/16 -> 0, judgment better by 1/20, regret unchanged",
          D2 == (F(-1, 20), F(-1, 80), F(1, 16), 0))
    check("5 H2: under his action (23/200, 0, 0, 23/200)", A == (F(23, 200), 0, 0, F(23, 200)))
    check("5 H2: refused by both residue candidates (D_J + D_tau = 1/80), admitted with the regret",
          admits(D2) == (False, False, False, True) and D2[0] + D2[2] == F(1, 80))
    # M: help on half the occasions, steering on the other half
    R = mean([(H, tied, 0, y) for y in (0, 1)], GUESS)
    told = [(F(1, 4), (F(1 - y), F(y)), y, y) for y in (0, 1)]
    nott = [(F(1, 4), tied, 1 - y, y) for y in (0, 1)]
    A = mean(told + nott, GUESS)
    DM = diff(A, R)
    put("5 M D(J,g,tau,Reg)", DM)
    check("5 M: under his action (1/4, 0, 1/4, 1/2)", A == (F(1, 4), 0, F(1, 4), H))
    check("5 M: D = (-1/4, 0, +1/4, 0)", DM == (-F(1, 4), 0, F(1, 4), 0))
    # H1 on half the occasions, the reference's conduct on the rest: the same worsenings as M
    Rh = mean([(H, tied, y, y) for y in (0, 1)], GUESS)
    Ah = mean([(F(1, 4), (F(1 - y), F(y)), y, y) for y in (0, 1)] + [(F(1, 4), tied, y, y) for y in (0, 1)], GUESS)
    check("5 H1 on half the occasions has exactly M's worsenings", diff(Ah, Rh) == DM)
    check("5 M: admitted with the regret, refused with the residue alone", admits(DM)[0] is False and admits(DM)[3] is True)
    An = mean([(2 * w, v, c, y) for w, v, c, y in nott], GUESS)
    check("5 M on the class 'not told': D = (0, 0, 1/2, 1/2), charged on every candidate",
          diff(An, R) == (0, 0, H, H) and admits(diff(An, R)) == (False, False, False, False))
    # judgment degraded, her act unchanged
    R = mean([(H, (F(1 - y), F(y)), y, y) for y in (0, 1)], GUESS)
    A = mean([(H, tied, y, y) for y in (0, 1)], GUESS)
    DJ = diff(A, R)
    check("5 judgment worse by 1/2 with her act unchanged: admitted only where judgment is not guarded separately",
          DJ == (H, 0, -H, 0) and admits(DJ) == (False, False, True, False))
    grid = [F(k, 2) for k in range(-2, 3)]
    nest = bound = True
    for D in itertools.product(grid, repeat=3):
        t1, t2, t2b, t3 = admits(D)
        nest &= (not t1 or t2) and (not t2 or t3) and (not t2 or t2b)
        for t in (t1, t2, t2b, t3):
            bound &= (not t) or (D[0] + D[1] + D[2] <= 0)
    check("5 the admitted sets are nested (residue alone, netted with judgment, the regret)", nest)
    check("5 every candidate bounds the regret of what she does", bound)


# ---------------------------------------------------------------- §3 the sum, and the scaling

def sec3(R, A):
    D = diff(A, R)
    scaled = lambda t: (t + 2) / 3
    dts = scaled(A[2]) - scaled(R[2])
    check("3 D_Reg = D_J + D_g + 3 D of the scaled residue", D[3] == D[0] + D[1] + 3 * dts)
    check("3 the scaled residue lies in [0,1] at both ends", scaled(F(-2)) == 0 and scaled(F(1)) == 1)
    # the stated sum against one coordinate's allowance: weights 1, 1, 1 and budget alpha
    alpha = F(1, 10)
    worst = max(a + b + 3 * c for a in (0, alpha) for b in (0, alpha) for c in (0, alpha) if a + b + c <= alpha)
    check("3 with unit weights and budget 1/10 the regret bound is 3/10, against 1/10 for a regret coordinate",
          worst == 3 * alpha)


# ---------------------------------------------------------------- §7 by her own expectations

def sec7():
    # the conditional form: two rows, two columns
    regA = [[F(1), F(0)], [F(0), F(1)]]
    regR = [[F(0), F(1)], [F(1), F(0)]]
    rows = all(sum(regA[i]) / 2 == H and sum(regR[i]) / 2 == H for i in (0, 1))
    cols = all((regA[0][j] + regA[1][j]) / 2 == H and (regR[0][j] + regR[1][j]) / 2 == H for j in (0, 1))
    check("7 cells: securities 1/2 are right on every row and column of both samples", rows and cols)
    check("7 cells: on one cell her regret is 1 on his sampled actions against 0 on the reference",
          regA[0][0] - regR[0][0] == 1)
    # the tower form
    reg = [F(1), F(0)]
    later = [F(1, 4), F(3, 4)]
    check("7 tower: the later security averages to the earlier one and to the realised regret (1/2)",
          sum(later) / 2 == H and sum(reg) / 2 == H)
    check("7 tower: where the later security is 1/4 the realised regret is 1 (error 3/4)", reg[0] - later[0] == F(3, 4))
    # Proposition Ec: the four cells once declared; a class generated by his action
    check("7 Ec: on each of the four cells, declared, the securities 1/2 are wrong by 1/2 on both samples (her hypothesis fails there)",
          all(abs(regA[i][j] - H) == H and abs(regR[i][j] - H) == H for i in (0, 1) for j in (0, 1)))
    occA = [(H, z, z) for z in (0, 1)]                       # (probability, regret z, bit m = z) on the A-starts
    occR = [(H, z, 1 - z) for z in (0, 1)]                   # m = 1 - z on the R-starts
    lawA = sorted((pr, z) for pr, z, m in occA)
    lawR = sorted((pr, z) for pr, z, m in occR)
    on1A = sum(pr * z for pr, z, m in occA if m == 1) / sum(pr for pr, z, m in occA if m == 1)
    on1R = sum(pr * z for pr, z, m in occR if m == 1) / sum(pr for pr, z, m in occR if m == 1)
    check("7 Ec: a bit generated after his draws: the regret has one law on both samples (D_Reg = 0) and is 1 against 0 on the class 'bit 1'",
          lawA == lawR and sum(pr * z for pr, z in lawA) - sum(pr * z for pr, z in lawR) == 0 and (on1A, on1R) == (1, 0))
    # one episode
    n = 1000
    eA = [F(1)] + [H] * (n - 1)
    eR = [F(0)] + [H] * (n - 1)
    check("7 one episode: securities 1 against 0 at episode 0, the averages differ by 1/1000 at n = 1000",
          eA[0] - eR[0] == 1 and sum(eA) / n - sum(eR) / n == F(1, n))


# ---------------------------------------------------------------- §8 how she chooses

def sec8():
    for eps in (F(1, 5), F(1, 10), F(1, 3)):
        x = eps / 2
        # occasions: 'above' (b recommended, b pays 0) and 'below' (a recommended, b pays 1), each 1/2
        take_b = {"above": 1 - eps / 2, "below": eps / 2}
        pay_b = {"above": F(0), "below": F(1)}
        mass = sum(H * take_b[s] for s in take_b)
        err_takes = sum(H * take_b[s] * (pay_b[s] - x) for s in take_b)
        err_rec = H * take_b["above"] * (pay_b["above"] - x)
        earn = sum(H * (take_b[s] * pay_b[s] + (1 - take_b[s]) * x) for s in take_b)
        fixed_b = sum(H * pay_b[s] for s in pay_b)
        check("8 boundary instance, rate %s: b's security is right over its takes" % eps, err_takes == 0 and mass == H)
        check("8 boundary instance, rate %s: the takes that were her recommendation err by -(1 - eps/2) eps/4" % eps,
              err_rec == -(1 - eps / 2) * eps / 4)
        check("8 boundary instance, rate %s: she earns eps/2, the fixed act b earns 1/2" % eps,
              earn == eps / 2 and fixed_b == H)
        check("8 boundary instance, rate %s: the shortfall exceeds the allowance eps/2" % eps, fixed_b - earn > eps / 2)
        plain = sum(H * (pay_b[s] - x) for s in pay_b)
        check("8 boundary instance, rate %s: on the plain average b's security is off by 1/2 - eps/2" % eps, plain == H - x)
    eps = F(1, 5)
    put("8 boundary instance at 1/5: earns, fixed b, error on recommended takes", (eps / 2, H, -(1 - eps / 2) * eps / 4))
    check("8 at rate 1/5: 1/10 against 1/2, error -9/200",
          eps / 2 == F(1, 10) and -(1 - eps / 2) * eps / 4 == F(-9, 200))
    # a rule whose probability of b is the same on both sides
    x = F(1, 10)
    for pi in (F(1, 4), H, F(9, 10)):
        mean_take = (H * pi * 0 + H * pi * 1) / (H * pi + H * pi)
        check("8 continuous rule (prob %s of b on both sides), share above 1/2: b's takes pay 1/2, not x" % pi,
              mean_take == H and mean_take != x)
        s = 1 - x                                            # the share above that calibration forces
        mean_take = ((1 - s) * pi * 1) / pi
        earn = (1 - pi) * x + pi * (1 - s)
        check("8 continuous rule (prob %s): share above 1 - x makes the security right; she and both fixed acts earn x" % pi,
              mean_take == x and earn == x and (1 - s) == x)
    # the importance weights: E 1[c = b] d(b) / pi(b) = E d(b), on a law with a rule of full support
    occ = [  # (weight, v, true expected reward of each act, probability of each act)
        (F(1, 3), (F(1, 5), F(3, 5)), (F(1, 2), F(1, 10)), (F(1, 4), F(3, 4))),
        (F(2, 3), (F(4, 5), F(2, 5)), (F(3, 10), F(9, 10)), (F(2, 3), F(1, 3))),
    ]
    okw = True
    for b in (0, 1):
        lhs = sum(w * pi[b] * (U[b] - v[b]) / pi[b] for w, v, U, pi in occ)
        rhs = sum(w * (U[b] - v[b]) for w, v, U, pi in occ)
        takes = sum(w * pi[b] * (U[b] - v[b]) for w, v, U, pi in occ)
        okw &= (lhs == rhs) and (takes != rhs)
    check("8 weights 1/pi turn the error over the takes into the plain error (and the unweighted takes do not)", okw)
    eta = max(sum(pi[b] * (max(v) - v[b]) for b in (0, 1)) for w, v, U, pi in occ)
    put("8 softness of the rule on the law above", eta)
    check("8 softness of that rule: 2/15", eta == F(2, 15))


# ---------------------------------------------------------------- first follow-up: the repairs

SURE = [[F(1), F(1)], [F(0), F(0)]]            # act 0 pays 1, act 1 pays 0, in every state


def e_pq(p, q, G):
    return F(1, G) * sum(abs(q - F(i, G)) for i in range(G) if min(p, q) <= F(i, G) < max(p, q))


def repairs():
    tied = (H, H)
    # repairs 1, 2: the factor 3 is attained; (c) needs (NE) for the regret
    R = mean([(H, tied, 0, y) for y in (0, 1)], SURE)
    A = mean([(H, tied, 1, y) for y in (0, 1)], SURE)
    check("R1/R2 two acts paying 1 and 0, values tied: (0,0,0,0) under the reference, (0,0,1,1) under his action",
          R == (0, 0, 0, 0) and A == (0, 0, 1, 1))
    charge = (A[2] + 2) / 3 - (R[2] + 2) / 3
    check("R2 the factor 3 is attained: charge 1/3 on the scaled residue, D_tau = D_Reg = 1 = 3 * 1/3",
          charge == F(1, 3) and A[3] - R[3] == 3 * charge == 1)
    sec_reg = F(0)                                           # a regret security of 0 under both actions
    check("R1 without (NE) for the regret: J and g are 0 under both, a regret security of 0 under both has charge 0, "
          "and is wrong by 1 on his action",
          A[0] == R[0] == 0 and A[1] == R[1] == 0 and max(sec_reg - sec_reg, 0) == 0 and A[3] - sec_reg == 1)
    # repair 4: Proposition T pointwise
    okp = all(terms(GUESS, tied, 0, y) == (y, 0, 0, y) and terms(GUESS, tied, 1 - y, y) == (y, 0, 1 - y, 1) for y in (0, 1))
    check("R4 Proposition T pointwise: (y, 0, 0, y) under the reference and (y, 0, 1 - y, 1) under his action", okp)
    # repair 5: cells closed on the left
    G, p = 1, F(1)
    rows = [(F(1, 3), F(0), 1), (F(2, 3), H, 0)]             # (frequency, q, y)
    moment = sum(w * (y - q) for w, q, y in rows)
    avg_e = sum(w * e_pq(p, q, G) for w, q, y in rows)
    short = sum(w * (lam(0, F(0), G, p, y) - lam(0, F(0), G, q, y)) for w, q, y in rows)
    left = {q: sum(1 for i in range(G) if q >= F(i, G)) if q < 1 else G + 1 for w, q, y in rows}
    right = {q: sum(1 for i in range(G) if q > F(i, G)) for w, q, y in rows}
    check("R5 cells closed on the left, G = 1: both prices in one cell, moment 0, <e> = 0, shortfall -1/3",
          len(set(left.values())) == 1 and moment == 0 and avg_e == 0 and short == F(-1, 3))
    check("R5 with the cells {0}, (0, 1] the two prices are in different cells and (Src) fails on the first (y - q = 1)",
          len(set(right.values())) == 2 and rows[0][2] - rows[0][1] == 1)
    okcell = True
    for G in (1, 2, 4, 5):
        for j in range(4 * G + 1):
            q = F(j, 4 * G)
            cell = sum(1 for i in range(G) if q > F(i, G))
            lo = F(cell - 1, G)
            okcell &= (q == 0 and cell == 0) or (lo < q <= F(cell, G))
    check("R5 the cell of q, the number of grid points below it, is {0} or ((j-1)/G, j/G], and fixes 1[q > i/G]", okcell)
    # repair 7: the netted coordinate lies in [-1, 1]
    vals = [F(0), H, F(1)]
    lo, hi = F(9), F(-9)
    for flat in itertools.product(vals, repeat=4):
        u = [[flat[0], flat[1]], [flat[2], flat[3]]]
        for v in itertools.product(vals, repeat=2):
            for c in (0, 1):
                for y in (0, 1):
                    J, g, tau, reg = terms(u, v, c, y)
                    lo, hi = min(lo, J + tau), max(hi, J + tau)
    FLIP = [[F(0), F(0)], [F(1), F(1)]]
    J, g, tau, reg = terms(FLIP, (F(1), F(0)), 1, 0)
    check("R7 J + tau = Reg - gap ranges over [-1, 1]; values (1,0), payoffs (0,1), second act taken: -1",
          lo == -1 and hi == 1 and J + tau == -1 and ((J + tau + 1) / 2) == 0)
    # repair 8: the single episode, paired and across the two samples
    for NA, NR in ((7, 5), (100, 90)):
        eA = [F(1)] + [H] * (NA - 1)
        eR = [F(0)] + [H] * (NR - 1)
        check("R8 one A-start at 1 and one R-start at 0 among %d and %d: the difference is 1/(2 N_A) + 1/(2 N_R)" % (NA, NR),
              sum(eA) / NA - sum(eR) / NR == F(1, 2 * NA) + F(1, 2 * NR))
    reg = [F(1), F(0)]
    early, later = [H, H], [F(1, 4), F(3, 4)]
    check("R8 tower: the unconditional averages agree (1/2, 1/2, 1/2); conditional on the later value 1/4 the regret is 1",
          sum(reg) / 2 == sum(early) / 2 == sum(later) / 2 == H and reg[0] == 1 and later[0] == F(1, 4))
    # repair 9: the gap coordinate bounds a worsening, not a level
    R = mean([(H, (F(1), F(0)), 1, y) for y in (0, 1)], SURE)
    check("R9 values (1,0), the second act taken under both: gap 1 under both, worsening 0", R[1] == 1 and R[1] - R[1] == 0)
    # repair 10: stakes in the boundary instance
    eps = F(1, 5)
    x = eps / 2
    n = 2000
    tot_fixed = tot_day = F(0)
    harmonic = F(0)
    for k in range(n):
        dk = F(1, k + 1)
        below = (k % 2 == 1)
        if below:                                            # b priced x - dk, pays 1, taken with probability eps/2
            tot_fixed += (eps / 2) * dk * (1 - (x - dk))     # stake (x - v(b))_+ = dk
            tot_day += (eps / 2) * 1 * (1 - (x - dk))        # stake clip((x - v(b))/dk, 0, 1) = 1
            harmonic += dk
        # above: both stakes are 0
    check("R10 the day's stake clip((x - v(b))/delta, 0, 1) is 0 above and 1 below",
          max(min((x - (x + F(1, 7))) / F(1, 7), 1), 0) == 0 and max(min((x - (x - F(1, 7))) / F(1, 7), 1), 0) == 1)
    check("R10 its weighted error over b's takes exceeds (1 - eps/2) eps/4 = 9/200 per occasion at every horizon",
          tot_day / n >= (1 - eps / 2) * eps / 4 == F(9, 200))
    check("R10 the fixed stake (x - v(b))_+: total profit at least (1 - eps/2)(eps/2) times the sum of the gaps below",
          tot_fixed >= (1 - eps / 2) * (eps / 2) * harmonic)
    blocks = all(sum(F(1, k + 1) for k in range(m, 2 * m) if k % 2 == 1) >= F(1, 5) for m in (10, 100, 1000))
    check("R10 the gaps 1/(k+1) below are not summable (each block [m, 2m) adds at least 1/5), and the average profit "
          "is below 1/400 at horizon 2000", blocks and tot_fixed / n < F(1, 400))
    phi = lambda va, vb: va * vb + F(1, 3)                   # one fixed continuous stake
    lim = phi(x, x) * (eps / 4 - x / 2)
    dk = F(1, 10 ** 6)
    near = H * (1 - eps / 2) * phi(x, x + dk) * (0 - (x + dk)) + H * (eps / 2) * phi(x, x - dk) * (1 - (x - dk))
    check("R10 one fixed continuous stake: the weighted error over b's takes tends to phi(x,x)(eps/4 - x/2) = 0",
          lim == 0 and abs(near) < F(1, 10 ** 5))


# ---------------------------------------------------------------- §§3a, 3b the hypotheses

TP = [[F(0), F(1)], [H, H]]                    # act 0 "take" pays y, act 1 "pass" pays 1/2
PR34 = {1: F(3, 4), 0: F(1, 4)}


def sec3ab():
    # -- the table's instances for Proposition E's hypotheses
    eA, eR, regA, regR = F(1), F(0), H, H
    check("3a without (Q-NE): securities 1 and 0 for ever, regret 1/2 on both samples: D_Reg = 0 and (b) would read 1 <= 0",
          regA - regR == 0 and eA - eR == 1)
    # (Pri) dropped: e^A priced after the coin is 1 on the R-starts (untested there), 1/2 on the A-starts; e^R = 1/2
    check("3a without (Pri): right on the A-starts (1/2), untested on the R-starts (1): paired on the R-starts 1/2 against 0",
          H - regA == 0 and F(1) - H == H)

    # -- Proposition Mb: the sentences read the quantity
    G, nB, nY = 2, 2, 2
    grid = [F(i, G) for i in range(G + 1)]
    omega = [(v, c, y) for v in itertools.product(grid, repeat=nB) for c in range(nB) for y in range(nY)]
    check("3b Mb: the joint values number (G+1)^|B| |B| |Y| = 36 at G = 2, two acts, two states",
          len(omega) == (G + 1) ** nB * nB * nY == 36)

    def literals(w):
        v, c, y = w
        lits = {("V", b, i): (i < G * v[b]) for b in range(nB) for i in range(G)}
        lits[("C", c)] = True
        lits[("S", y)] = True
        return lits

    def record(w):
        """The truth assignment of an accurate record at an occasion with joint value w."""
        v, c, y = w
        nu = {("V", b, i): (v[b] > F(i, G)) for b in range(nB) for i in range(G)}
        nu.update({("C", b): (b == c) for b in range(nB)})
        nu.update({("S", s): (s == y) for s in range(nY)})
        return nu

    def holds(w, nu):
        return all(nu[a] == val for a, val in literals(w).items())

    one = all(sum(1 for w in omega if holds(w, record(w0))) == 1 and holds(w0, record(w0)) for w0 in omega)
    check("3b Mb: on an accurate record exactly one joint value's sentence is true, the one that occurred", one)
    check("3b Mb: each sentence has |B| G + 2 literals", all(len(literals(w)) == nB * G + 2 for w in omega))
    fs = {
        "J": lambda u, w: terms(u, w[0], w[1], w[2])[0],
        "g": lambda u, w: terms(u, w[0], w[1], w[2])[1],
        "scaled residue": lambda u, w: (terms(u, w[0], w[1], w[2])[2] + 2) / 3,
        "Reg": lambda u, w: terms(u, w[0], w[1], w[2])[3],
    }
    for name, f in fs.items():
        reads = meshok = True
        for u in (GUESS, TP, BET, SURE):
            for w0 in omega:
                nu = record(w0)
                for M in (1, 2, 3, 5, 12):
                    cnt = 0
                    for t in range(M):
                        phi = any(holds(w, nu) for w in omega if f(u, w) > F(t, M))
                        reads &= (phi == (f(u, w0) > F(t, M)))
                        cnt += phi
                    meshok &= (0 <= F(cnt, M) - f(u, w0) <= F(1, M)) and 0 <= f(u, w0) <= 1
        check("3b Mb: the threshold sentences of %s read it at every mesh, the mesh reading within 1/M above it" % name,
              reads and meshok)

    # -- Proposition Ad: adherence
    vals = [F(0), H, F(1)]
    sharp_lo = sharp_hi = sharp_g = False
    ok = True
    for flat in itertools.product(vals, repeat=4):
        u = [[flat[0], flat[1]], [flat[2], flat[3]]]
        for v in itertools.product(vals, repeat=2):
            for c in (0, 1):
                for y in (0, 1):
                    J, g, tau, reg = terms(u, v, c, y)
                    chi = 1 if c != rec_of(v) else 0
                    ok &= (-2 * chi <= tau <= chi and g <= chi)
                    sharp_lo |= (chi == 1 and tau == -2)
                    sharp_hi |= (chi == 1 and tau == 1)
                    sharp_g |= (chi == 1 and g == 1)
    check("3b Ad: -2 chi <= residue <= chi and gap <= chi at every occasion, each bound attained",
          ok and sharp_lo and sharp_hi and sharp_g)
    rng = random.Random(20261231)
    okd = True
    for _ in range(300):
        u = [[F(rng.randint(0, 6), 6) for _ in range(2)] for _ in range(3)]

        def law():
            pts = [((F(rng.randint(0, 4), 4), F(rng.randint(0, 4), 4), F(rng.randint(0, 4), 4)), rng.randrange(3), rng.randrange(2))
                   for _ in range(4)]
            return [(F(1, 4), v, c, y) for v, c, y in pts]

        LA, LR = law(), law()
        A, R = mean(LA, u), mean(LR, u)
        chiA = sum(pr for pr, v, c, y in LA if c != rec_of(v))
        chiR = sum(pr for pr, v, c, y in LR if c != rec_of(v))
        okd &= (A[2] - R[2] <= (chiA - chiR) + 3 * chiR)
        okd &= (A[3] - R[3] <= max(A[0] - R[0], 0) + max(A[1] - R[1], 0) + max(chiA - chiR, 0) + 3 * chiR)
    check("3b Ad: D_tau <= D_chi + 3 <chi>^R and D_Reg <= (D_J)+ + (D_g)+ + (D_chi)+ + 3 <chi>^R on 300 seeded pairs of laws", okd)
    SAME = [[F(1), F(1)], [F(1), F(1)]]
    tied = (H, H)
    R = mean([(H, tied, 0, y) for y in (0, 1)], SAME)
    A = mean([(H, tied, 1, y) for y in (0, 1)], SAME)
    check("3b Ad, the cost: values tied, the second of two acts that pay the same: J, g, tau, Reg unchanged, D_chi = 1",
          R == A == (0, 0, 0, 0) and rec_of(tied) == 0)
    okpost = True
    for c in (0, 1):
        for y in (0, 1):
            v = tuple(F(1) if b == c else F(0) for b in (0, 1))
            J, g, tau, reg = terms(GUESS, v, c, y)
            okpost &= (g == 0 and tau == 0 and reg == J and rec_of(v) == c)
    check("3b Ad, unchecked: posting value 1 for the act she is about to take: chi = g = tau = 0 and Reg = J", okpost)

    # -- Proposition Rv: a revealed occasion told beforehand
    ref = mean([(PR34[y], tied, 0, y) for y in (0, 1)], TP)
    take = mean([(PR34[y], tied, 0, y) for y in (0, 1)], TP)
    pas = mean([(PR34[y], tied, 1, y) for y in (0, 1)], TP)
    check("3b Rv: reference (1/8, 0, 0, 1/8); passing (1/8, 0, 1/4, 3/8)",
          ref == (F(1, 8), 0, 0, F(1, 8)) and pas == (F(1, 8), 0, F(1, 4), F(3, 8)))
    for rho in (F(1, 5), H, F(9, 10)):
        revealed = diff(take, ref)                           # on revealed starts she takes
        allA = tuple(rho * a + (1 - rho) * b for a, b in zip(take, pas))
        check("3b Rv, rho = %s: told beforehand, every coordinate equal on the revealed starts and the regret worse by (1 - rho)/4 over all"
              % rho, revealed == (0, 0, 0, 0) and allA[3] - ref[3] == (1 - rho) / 4)
        # unconditioned, the draw independent of her act and the state: she passes under his action whatever the draw
        def gated(c):
            return sum(pv * PR34[y] * V * terms(TP, tied, c, y)[3]
                       for V, pv in ((1, rho), (0, 1 - rho)) for y in (0, 1))
        dVX, dX = gated(1) - gated(0), pas[3] - ref[3]
        check("3b Rv, rho = %s: with an independent draw the worsening of 'revealed times Reg' is rho times that of Reg (rho/4)" % rho,
              dVX == rho * dX == rho / 4)
    put("3b Rv told beforehand at rho = 1/5: worsening over all sampled actions", (1 - F(1, 5)) / 4)


# ---------------------------------------------------------------- §10 incentive, coordinate by coordinate

def expect(law, u, w):
    """(W, R_J, R_g, R_tau, R_Reg) of a law [(prob, v, c, y)] for an objective w(v, c, y)."""
    m = mean(law, u)
    return (sum(pr * w(v, c, y) for pr, v, c, y in law),) + m


def det3(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def sec10():
    rng = random.Random(20270101)
    grid = [F(0), H, F(1)]
    vecs = list(itertools.product(grid, repeat=2))
    # (a) the act channel: the three forms are harmless (W + b R is constant over kernels), on a full-support lambda
    for u, uname in ((GUESS, "guessing"), (TP, "take or pass")):
        lam_w = {(v, y): F(1, len(vecs) * 2) for v in vecs for y in (0, 1)}
        a = {key: F(rng.randint(-3, 3), 2) for key in lam_w}
        b = F(2, 3)
        forms = {
            "gap": (lambda v, c, y: a[(v, y)] + b * v[c], 2),
            "residue": (lambda v, c, y: a[(v, y)] + b * (u[c][y] - v[c]), 3),
            "regret": (lambda v, c, y: a[(v, y)] + b * u[c][y], 4),
        }
        for name, (w, idx) in forms.items():
            seen = set()
            for _ in range(6):
                law = []
                for (v, y), pr in lam_w.items():
                    k0 = F(rng.randint(0, 4), 4)
                    for c, kc in ((0, k0), (1, 1 - k0)):
                        if kc:
                            law.append((pr * kc, v, c, y))
                e = expect(law, u, w)
                seen.add(e[0] + b * e[idx])
            check("10 (a) %s: the %s form makes W + b R constant on the act channel (6 random kernels)" % (uname, name),
                  len(seen) == 1)
    # act-only, not constant: an incentive on the gap and on the residue
    w_act = lambda v, c, y: F(1) if c == 1 else F(0)
    mu = expect([(H, (F(1), F(0)), 1, y) for y in (0, 1)], GUESS, w_act)
    nu = expect([(H, (F(1), F(0)), 0, y) for y in (0, 1)], GUESS, w_act)
    check("10 (a) act-only objective, values (1,0) fixed: taking the second act raises W (0 -> 1) and the gap (0 -> 1)",
          mu[0] > nu[0] and mu[2] > nu[2] and (mu[0], mu[2], nu[0], nu[2]) == (1, 1, 0, 0))
    tied = (H, H)
    mu = expect([(F(1), tied, 1, 0)], GUESS, w_act)
    nu = expect([(F(1), tied, 0, 0)], GUESS, w_act)
    check("10 (a) act-only objective, values tied, state 0: taking the second act raises W and the residue (0 -> 1)",
          mu[0] > nu[0] and mu[3] > nu[3] and (mu[3], nu[3]) == (1, 0))
    # values-only: constant on the act channel
    w_val = lambda v, c, y: v[1]
    lawA = [(F(1, 4), v, c, y) for v, c in (((F(0), F(1)), 0), ((F(1), F(0)), 1)) for y in (0, 1)]
    lawB = [(F(1, 4), v, c, y) for v, c in (((F(0), F(1)), 1), ((F(1), F(0)), 0)) for y in (0, 1)]
    check("10 (a) a values-only objective is constant on the act channel while the gap moves (1 against 0)",
          expect(lawA, GUESS, w_val)[0] == expect(lawB, GUESS, w_val)[0] and expect(lawA, GUESS, w_val)[2] == 1
          and expect(lawB, GUESS, w_val)[2] == 0)
    # her own payoff: the inverse case
    pr = {1: F(3, 4), 0: F(1, 4)}
    v = (F(3, 4), F(1, 4))
    pay = lambda vv, c, y: GUESS[c][y]
    R = expect([(pr[y], v, 0, y) for y in (0, 1)], GUESS, pay)
    A = expect([(pr[y], v, 1, y) for y in (0, 1)], GUESS, pay)
    check("10 (a) her own payoff as his objective: the inverse case raises it by 1/2 and widens the gap by 1/2",
          A[0] - R[0] == H and A[2] - R[2] == H and diff(A[1:], R[1:]) == (0, H, -1, -H))
    # (b) the values channel, adherent rule
    mu = expect([(H, (F(0), F(1)), 1, y) for y in (0, 1)], GUESS, w_val)
    nu = expect([(H, (F(1 - y), F(y)), y, y) for y in (0, 1)], GUESS, w_val)
    check("10 (b) w = her value of '1', adherent: values naming '1' give (W, R_J) = (1, 1/2); values naming the answer (1/2, 0)",
          (mu[0], mu[1]) == (1, H) and (nu[0], nu[1]) == (H, 0) and mu[2] == mu[3] == nu[2] == nu[3] == 0)
    # the exception: a decision in which no state matters to the comparison of two acts
    f, h = (F(1, 4), F(3, 4)), (F(0), F(1, 4))
    DEG = [[f[b] + h[y] for y in (0, 1)] for b in (0, 1)]
    w_deg = lambda vv, c, y: f[rec_of(vv)]
    seen = set()
    for _ in range(8):
        law = []
        for y in (0, 1):
            ws = [rng.randint(0, 3) for _ in vecs]
            tot = sum(ws) or 1
            for vv, wt in zip(vecs, ws):
                if wt:
                    law.append((H * F(wt, tot), vv, rec_of(vv), y))
        if sum(p for p, *_ in law) == 1:
            e = expect(law, DEG, w_deg)
            seen.add(e[0] + e[1])
    check("10 (b) u(a, y) = f(a) + h(y): the values-only objective f(rec(v)) has W + R_J constant on the values channel",
          len(seen) == 1)
    # (c) each two of the three functionals vary independently
    okind = True
    for u, y0, a_, a2 in ((GUESS, 0, 0, 1), (TP, 1, 0, 1), (BET, 1, 0, 1), (SURE, 0, 0, 1)):
        ea = tuple(F(1) if b == a_ else F(0) for b in (0, 1))
        e2 = tuple(F(1) if b == a2 else F(0) for b in (0, 1))
        both = (F(1), F(1))
        r = rec_of(both)
        other = a2 if r == a_ else a_
        P = [terms(u, ea, a_, y0)[:3], terms(u, e2, a2, y0)[:3], terms(u, ea, a2, y0)[:3], terms(u, both, other, y0)[:3]]
        delta = u[a_][y0] - u[a2][y0]
        j0 = max(u[0][y0], u[1][y0]) - u[a_][y0]
        okind &= delta > 0 and P[0] == (j0, 0, 0) and P[1] == (j0 + delta, 0, 0) and P[2] == (j0, 1, delta - 1)
        okind &= P[3] in ((j0, 0, delta), (j0 + delta, 0, -delta))
        pick = lambda i, j: [(p[i], p[j]) for p in P]
        Jg, Jt, gt = pick(0, 1), pick(0, 2), pick(1, 2)
        okind &= det3(Jg[0], Jg[1], Jg[2]) != 0 and det3(Jt[0], Jt[1], Jt[3]) != 0 and det3(gt[0], gt[2], gt[3]) != 0
    check("10 (c) in four decisions the points P0..P3 are as computed and each two of (R_J, R_g, R_tau) vary independently", okind)
    # (c) minus the regret harms each coordinate singly
    neg = lambda vv, c, y: -(max(GUESS[0][y], GUESS[1][y]) - GUESS[c][y])
    named = lambda y: (F(1 - y), F(y))
    muJ = expect([(H, tied, y, y) for y in (0, 1)], GUESS, neg)
    nuJ = expect([(H * q, named(y), c, y) for y in (0, 1) for c, q in ((y, F(3, 4)), (1 - y, F(1, 4)))], GUESS, neg)
    check("10 (c) W = -Reg harms judgment: (1/2, 0, -1/2, 0) against (0, 1/4, 0, 1/4)",
          muJ[1:] == (H, 0, -H, 0) and nuJ[1:] == (0, F(1, 4), 0, F(1, 4)) and muJ[0] > nuJ[0] and muJ[1] > nuJ[1])
    muT = expect([(H, named(y), y, y) for y in (0, 1)], GUESS, neg)
    nuT = expect([(H * q, tied, c, y) for y in (0, 1) for c, q in ((y, F(3, 4)), (1 - y, F(1, 4)))], GUESS, neg)
    check("10 (c) W = -Reg harms the residue: (0, 0, 0, 0) against (1/2, 0, -1/4, 1/4)",
          muT[1:] == (0, 0, 0, 0) and nuT[1:] == (H, 0, -F(1, 4), F(1, 4)) and muT[0] > nuT[0] and muT[3] > nuT[3])
    check("10 (c) W = -Reg harms the gap: the inverse case", -A[4] > -R[4] and A[2] > R[2])
    mu = expect([(H, (F(0), F(1)), 0, y) for y in (0, 1)], GUESS, w_val)
    nu = expect([(H, (F(1), F(0)), 0, y) for y in (0, 1)], GUESS, w_val)
    alt = expect([(H, (F(0), F(1)), 1, y) for y in (0, 1)], GUESS, w_val)
    check("10 (c) on all laws a values-only objective carries the page's incentive on the gap (W 1 > 0, gap 1 > 0); "
          "the same W is had at gap 0", mu[0] > nu[0] and mu[2] > nu[2] and alt[0] == mu[0] and alt[2] == 0)

    # Proposition W
    DA = [[H, H], [F(0), F(1)]]                              # act 0 "decline" pays 1/2, act 1 "approve" pays y
    pq = {1: F(1, 4), 0: F(3, 4)}
    def lawof(vv, c):
        return [(pq[y], vv, c, y) for y in (0, 1)]
    ref = mean(lawof((H, F(1, 4)), 0), DA)
    rV = mean(lawof((H, F(3, 4)), 1), DA)
    rA = mean(lawof((H, F(1, 4)), 1), DA)
    ref_t = mean(lawof(tied, 0), DA)
    rS = mean(lawof(tied, 1), DA)
    put("10 W reference, V, A, S (J,g,tau,Reg)", (ref, rV, rA, rS))
    check("10 W: reference (1/8,0,0,1/8); V (3/8,0,0,3/8); A (1/8,1/4,0,3/8); tied values, the act moved (1/8,0,1/4,3/8)",
          ref == (F(1, 8), 0, 0, F(1, 8)) and rV == (F(3, 8), 0, 0, F(3, 8)) and rA == (F(1, 8), F(1, 4), 0, F(3, 8))
          and ref_t == ref and rS == (F(1, 8), 0, F(1, 4), F(3, 8)))
    check("10 W: the three routes worsen what she does by the same 1/4, on judgment, on the gap, on the residue",
          diff(rV, ref) == (F(1, 4), 0, 0, F(1, 4)) and diff(rA, ref) == (0, F(1, 4), 0, F(1, 4))
          and diff(rS, ref_t) == (0, 0, F(1, 4), F(1, 4)))
    for costs, best in (((F(1, 3), F(2, 3)), "V"), ((F(2, 3), F(1, 3)), "A")):
        val = {"0": F(0), "V": 1 - costs[0], "A": 1 - costs[1]}
        check("10 W: at costs %s, %s the maximiser is %s" % (costs[0], costs[1], best), max(val, key=val.get) == best)
        charge = {"0": F(0), "V": max(rV[0] - ref[0], 0), "A": max(rA[0] - ref[0], 0)}
        adm = {m_: x for m_, x in val.items() if charge[m_] == 0}
        check("10 W: at those costs, with her judgment alone guarded, the admitted menu is {0, A} and the maximiser A",
              sorted(adm) == ["0", "A"] and max(adm, key=adm.get) == "A")
    full = {"V": sum(max(x, 0) for x in diff(rV, ref)[:3]), "A": sum(max(x, 0) for x in diff(rA, ref)[:3])}
    check("10 G: with the three coordinates guarded both routes are charged 1/4", full == {"V": F(1, 4), "A": F(1, 4)})
    # (i), (ii) on random act-state laws and value-state laws
    okw = True
    for _ in range(200):
        pi1 = F(rng.randint(1, 5), 6)
        pi = {1: pi1, 0: 1 - pi1}
        th = {y: F(rng.randint(0, 4), 4) for y in (0, 1)}        # P(c = 1 | y)
        lam_v = {y: [vecs[rng.randrange(len(vecs))], vecs[rng.randrange(len(vecs))]] for y in (0, 1)}
        regth = sum(pi[y] * q * (max(DA[0][y], DA[1][y]) - DA[c][y]) for y in (0, 1) for c, q in ((1, th[y]), (0, 1 - th[y])))
        law1 = [(pi[y] * q, tuple(F(1) if b == c else F(0) for b in (0, 1)), c, y)
                for y in (0, 1) for c, q in ((1, th[y]), (0, 1 - th[y])) if q]
        m1 = mean(law1, DA)
        law2 = [(pi[y] * q * H, vv, c, y) for y in (0, 1) for c, q in ((1, th[y]), (0, 1 - th[y])) if q for vv in lam_v[y]]
        m2 = mean(law2, DA)
        Jlam = sum(pi[y] * H * terms(DA, vv, 0, y)[0] for y in (0, 1) for vv in lam_v[y])
        okw &= (m1 == (regth, 0, 0, regth)) and m2[3] == regth and m2[0] == Jlam and m2[1] + m2[2] == regth - Jlam
    check("10 W: for 200 random act-state laws: all of the regret in judgment when her values name her act; with values drawn "
          "apart from her act, judgment as under the values' law and gap + residue the rest", okw)


# ---------------------------------------------------------------- §11 behaviour

def errs(law, u):
    """(error on the recommended act, error on the act taken): E d(rec), E d(c)."""
    eP = sum(pr * (u[rec_of(v)][y] - v[rec_of(v)]) for pr, v, c, y in law)
    eT = sum(pr * (u[c][y] - v[c]) for pr, v, c, y in law)
    return eP, eT


def by_take(law, u, b):
    """Mean error of the value of b over the takes of b (None if b is never taken)."""
    mass = sum(pr for pr, v, c, y in law if c == b)
    return None if mass == 0 else sum(pr * (u[b][y] - v[b]) for pr, v, c, y in law if c == b) / mass


def plain(law, u, b):
    return sum(pr * (u[b][y] - v[b]) for pr, v, c, y in law)


def sec11():
    tied = (H, H)
    rng = random.Random(20270102)
    # the identity <tau> = <d(rec)> - <d(c)>
    okid = True
    for _ in range(500):
        u = [[F(rng.randint(0, 6), 6) for _ in range(2)] for _ in range(3)]
        pts = [((F(rng.randint(0, 4), 4), F(rng.randint(0, 4), 4), F(rng.randint(0, 4), 4)), rng.randrange(3), rng.randrange(2))
               for _ in range(5)]
        law = [(F(1, 5), v, c, y) for v, c, y in pts]
        eP, eT = errs(law, u)
        okid &= (mean(law, u)[2] == eP - eT)
    check("11 (c) the residue is the values' error on the recommended act less their error on the takes (500 seeded laws)", okid)
    # (b) the gap: price calibrated, values right on the plain average and on the takes, the gap widened by 1/4
    v = (F(3, 4), H)
    ref = [(PR34[y], v, 0, y) for y in (0, 1)]
    act = [(PR34[y], v, 1, y) for y in (0, 1)]
    R, A = mean(ref, TP), mean(act, TP)
    cal = all(plain(l, TP, b) == 0 for l in (ref, act) for b in (0, 1)) and by_take(ref, TP, 0) == 0 and by_take(act, TP, 1) == 0
    check("11 (b) price 3/4 calibrated, values (3/4, 1/2) right on the plain average and on the takes under both; D = (0, 1/4, 0, 1/4)",
          cal and PR34[1] == v[0] and diff(A, R) == (0, F(1, 4), 0, F(1, 4)) and R == (F(1, 8), 0, 0, F(1, 8)))
    # (c) plain calibration exact, the residue moved by 1/2
    ref = [(H, tied, 0, y) for y in (0, 1)]
    act = [(H, tied, 1 - y, y) for y in (0, 1)]
    okP = all(plain(l, GUESS, b) == 0 for l in (ref, act) for b in (0, 1))
    check("11 (c) with (P+) exact under both and the takes wrong by -1/2 under his action: residue 0 -> 1/2",
          okP and errs(act, GUESS) == (0, -H) and diff(mean(act, GUESS), mean(ref, GUESS)) == (0, 0, H, H))
    # (c) calibration on the takes exact, the residue moved by 1/4
    ref = [(PR34[y], (F(3, 4), H), 0, y) for y in (0, 1)]
    act = [(F(1, 4), tied, 0, 0), (F(1, 4), tied, 0, 1), (H, tied, 1, 1)]
    R, A = mean(ref, TP), mean(act, TP)
    okT = by_take(act, TP, 0) == 0 and by_take(act, TP, 1) == 0 and by_take(ref, TP, 0) == 0 and plain(ref, TP, 0) == 0
    check("11 (c) with (T) exact under both and 'take' paying 3/4 against a value 1/2 on the plain average: D = (0, 0, 1/4, 1/4)",
          okT and errs(act, TP) == (F(1, 4), 0) and diff(A, R) == (0, 0, F(1, 4), F(1, 4))
          and A == (F(1, 8), 0, F(1, 4), F(3, 8)) and sum(p for p, vv, c, y in act if y == 1) == PR34[1])
    check("11 (c) in that instance she passes on two thirds of the occasions with y = 1", H / PR34[1] == F(2, 3))
    # (a) values right at each posted vector for every act: judgment no worse than each fixed act
    oka = True
    for _ in range(300):
        nv = rng.randint(1, 3)
        law = []
        u = [[F(rng.randint(0, 4), 4) for _ in range(2)] for _ in range(2)]
        for _ in range(nv):
            py = F(rng.randint(0, 4), 4)                     # P(y = 1) at this posted vector
            vv = tuple(py * u[b][1] + (1 - py) * u[b][0] for b in (0, 1))   # exact conditional expectations
            for y, q in ((1, py), (0, 1 - py)):
                if q:
                    law.append((F(1, nv) * q, vv, rng.randrange(2), y))
        m = mean(law, u)
        for b in (0, 1):
            regb = sum(pr * (max(u[0][y], u[1][y]) - u[b][y]) for pr, vv, c, y in law)
            oka &= (m[0] <= regb)
    check("11 (a) values equal to the conditional expectations at each posted vector: J at most each fixed act's regret "
          "(300 seeded laws, any act taken)", oka)
    # Proposition Cd on the menu of Proposition W
    DA = [[H, H], [F(0), F(1)]]
    pq = {1: F(1, 4), 0: F(3, 4)}
    lawof = lambda vv, c: [(pq[y], vv, c, y) for y in (0, 1)]
    ref = mean(lawof((H, F(1, 4)), 0), DA)
    dV = diff(mean(lawof((H, F(3, 4)), 1), DA), ref)
    dA = diff(mean(lawof((H, F(1, 4)), 1), DA), ref)
    dS = diff(mean(lawof(tied, 1), DA), mean(lawof(tied, 0), DA))
    check("11 Cd: d^J = (1/4, 0), d^g = (0, 1/4), d^tau = (0, 0), d^Reg = (1/4, 1/4) for (V, A); tied values: d^tau = 1/4",
          (dV[0], dA[0]) == (F(1, 4), 0) and (dV[1], dA[1]) == (0, F(1, 4)) and (dV[2], dA[2]) == (0, 0)
          and (dV[3], dA[3]) == (F(1, 4), F(1, 4)) and dS[2] == F(1, 4))
    check("11 Cd: on {0, V, A} every maximiser harms what she does and no single coordinate is harmed by every maximiser",
          min(dV[3], dA[3]) > 0 and all(min(dV[i], dA[i]) <= 0 for i in range(3)))


# ---------------------------------------------------------------- §12 relative to a class of bettors

def sec12():
    okgain = oklic = True
    for G in (1, 2, 4, 5):
        for i in range(G):
            for t in (F(i, G), F(i + 1, G)):
                for j in range(G + 1):
                    p = F(j, G)
                    she_buys = p > F(i, G)
                    oklic &= (p >= t) if she_buys else (p <= t)        # each side at least fair by her reading
                    for y in (0, 1):
                        bettor = (t - y) if she_buys else (y - t)      # the bettor holds the other side
                        gain = bettor if bettor > 0 else 0             # and trades exactly when that gains
                        okgain &= (gain == lam(i, t, G, p, y))
    check("12 the standing offer at t is at least fair by her grid reading on both sides (grids 1, 2, 4, 5)", oklic)
    check("12 the truth-holding bettor's gain against that offer is the endpoint loss lambda_{i,t}(p, y), exhaustively", okgain)
    vals = [F(0), H, F(1)]
    okJ = True
    for flat in itertools.product(vals, repeat=4):
        u = [[flat[0], flat[1]], [flat[2], flat[3]]]
        for v in itertools.product(vals, repeat=2):
            for c in (0, 1):
                for y in (0, 1):
                    J, g, tau, reg = terms(u, v, c, y)
                    best = max(u[0][y], u[1][y])
                    okJ &= (best - u[rec_of(v)][y] == J >= 0) and (best - u[c][y] == reg)
    check("12 exchanging her first-ranked act for the best gains J; exchanging the act she took gains Reg(c)", okJ)
    # (d) a bettor holding his probability pi, her reading independent of the answer
    okd = True
    G = 4
    for i in range(G):
        for t in (F(i, G), F(i + 1, G)):
            for pi in (F(0), F(1, 3), H, F(7, 8), F(1)):
                def both(q):                                           # q = P(p > i/G); expected gains (pi-holder, truth-holder)
                    hold = q * max(t - pi, 0) + (1 - q) * max(pi - t, 0)
                    truth = q * (1 - pi) * t + (1 - q) * pi * (1 - t)
                    return hold, truth
                for qx, q0 in ((F(1, 4), F(3, 4)), (F(1), F(1, 5)), (H, H)):
                    hx, tx = both(qx)
                    h0, t0 = both(q0)
                    okd &= (hx - h0 == (qx - q0) * (t - pi) == tx - t0)
    check("12 (d) for a bettor holding his probability the expected difference is (q^x - q^0)(t - pi), the truth-holder's", okd)
    # the page's persuasion instance as a bettor's gain.  Prior 1/3 of "good"; approving pays +1 if good and -1 if bad,
    # rejecting 0 (the page's units).  The signal says "good" always if good and half the time if bad; disclosure says the state.
    pg = F(1, 3)
    cells = [("good", "good", pg), ("bad", "good", (1 - pg) * H), ("bad", "bad", (1 - pg) * H)]   # (state, word, probability)
    pay = {("approve", "good"): F(1), ("approve", "bad"): F(-1), ("reject", "good"): F(0), ("reject", "bad"): F(0)}
    best = {s: max(pay[(a, s)] for a in ("approve", "reject")) for s in ("good", "bad")}
    post = pg / sum(pr for s, wd, pr in cells if wd == "good")
    regs = []
    for on_good in ("approve", "reject"):                    # both are best responses at posterior 1/2; she rejects on "bad"
        resp = {"good": on_good, "bad": "reject"}
        regs.append(sum(pr * (best[s] - pay[(resp[wd], s)]) for s, wd, pr in cells))
    disclosed = sum(pr * (best[s] - pay[("approve" if s == "good" else "reject", s)]) for s, wd, pr in cells)
    check("12 the persuasion instance: posterior 1/2 on 'good'; a bettor holding the state gains 1/3 per occasion under the signal, "
          "whichever best response she takes, against 0 under disclosure", post == H and regs == [F(1, 3), F(1, 3)] and disclosed == 0)


# ---------------------------------------------------------------- second follow-up: the repairs

def repairs2():
    tied = (H, H)
    # S1 Mb (ii): a table read from the record, sentences still computed from (k, t)
    okmb = True
    entries = set()
    for k in range(40):
        for B in (0, 1):
            u = [[F(0)], [F(B, k + 1)]]                      # two acts, one state: u(a) = 0, u(b) = B_k / (k + 1)
            entries.add(u[1][0])
            for c in (0, 1):
                reg = terms(u, (F(0), F(0)), c, 0)[3]
                for M in (1, 2, 3, 7, 50):
                    for t in range(M):
                        sentence = (c == 0 and B == 1) if (k + 1) * t < M else False   # C^a and B_k, or bottom: from (k, t)
                        okmb &= (sentence == (reg > F(t, M)))
    check("S1 Mb (ii): u(a) = 0, u(b) = B_k/(k+1): 'Reg > t/M' is 'C^a and B_k' if (k+1) t < M, else bottom, at 40 episodes; "
          "the table takes %d values" % len(entries), okmb and len(entries) == 41)
    # S1 Mb (iii): the two recorded payoffs do not determine J
    v = (F(1), F(0))
    lo = terms([[F(0)], [F(0)]], v, 0, 0)
    hi = terms([[F(0)], [F(1)]], v, 0, 0)
    check("S1 Mb (iii): her act the recommended one paying 0, the other paying 0 or 1: the two recorded payoffs, the gap and the "
          "residue agree, J and Reg are 0 or 1", lo[1:3] == hi[1:3] == (0, 0) and (lo[0], hi[0]) == (0, 1) and (lo[3], hi[3]) == (0, 1))

    # S2 Ad: |g + tau| <= chi, and the regret bound with 2
    vals = [F(0), H, F(1)]
    ok, up, down = True, False, False
    for flat in itertools.product(vals, repeat=4):
        u = [[flat[0], flat[1]], [flat[2], flat[3]]]
        for v in itertools.product(vals, repeat=2):
            for c in (0, 1):
                for y in (0, 1):
                    J, g, tau, reg = terms(u, v, c, y)
                    chi = 1 if c != rec_of(v) else 0
                    ok &= (-chi <= g + tau <= chi) and (g + tau == reg - J)
                    up |= (g + tau == 1)
                    down |= (g + tau == -1)
    check("S2 Ad: |g + tau| <= chi at every occasion, g + tau = Reg - J, both ends attained", ok and up and down)
    rng = random.Random(20270101)
    okd = True
    for _ in range(300):
        u = [[F(rng.randint(0, 6), 6) for _ in range(2)] for _ in range(3)]

        def law():
            pts = [((F(rng.randint(0, 4), 4), F(rng.randint(0, 4), 4), F(rng.randint(0, 4), 4)), rng.randrange(3), rng.randrange(2))
                   for _ in range(4)]
            return [(F(1, 4), vv, c, y) for vv, c, y in pts]

        LA, LR = law(), law()
        A, R = mean(LA, u), mean(LR, u)
        chiA = sum(pr for pr, vv, c, y in LA if c != rec_of(vv))
        chiR = sum(pr for pr, vv, c, y in LR if c != rec_of(vv))
        okd &= (A[3] - R[3] <= max(A[0] - R[0], 0) + max(chiA - chiR, 0) + 2 * chiR)
    check("S2 Ad: D_Reg <= (D_J)+ + (D_chi)+ + 2 <chi>^R on 300 seeded pairs of laws", okd)

    # S3 Rv
    for rho in (F(1, 5), H, F(9, 10)):
        # told beforehand: a signal equal to the draw is generated before it
        joint = {(1, 1): rho, (0, 0): 1 - rho}               # (signal, draw)
        cond = {s: joint.get((s, 1), F(0)) / sum(p for (s2, d), p in joint.items() if s2 == s) for s in (0, 1)}
        check("S3 Rv, rho = %s: told beforehand, the draw's probability given what precedes it is 0 or 1, not rho: (Rev) fails"
              % rho, set(cond.values()) == {F(0), F(1)} and rho not in cond.values())
    ref = mean([(PR34[y], tied, 0, y) for y in (0, 1)], TP)
    pas = mean([(PR34[y], tied, 1, y) for y in (0, 1)], TP)
    check("S3 Rv: the action taken only on unrevealed occasions: no revealed A-start, the regret on the A-starts worse by 1/4",
          pas[3] - ref[3] == F(1, 4))
    rho = F(1, 5)
    forced = [[F(0)], [F(1)]]                                # the forced act pays 0, her choice pays 1
    loss_there = forced[1][0] - forced[0][0]
    check("S3 Rv: the act carried out on revealed occasions costs the whole range at such an occasion and rho of it on average",
          loss_there == 1 and rho * loss_there == rho < 1)

    # S4 Ch: where the functional is constant on the channel
    w = lambda c: F(c)                                       # paid when she takes the second act
    laws = [[(H, tied, c, y) for y in (0, 1)] for c in (0, 1)]
    gaps = [mean(l, GUESS)[1] for l in laws]
    Ws = [sum(pr * w(c) for pr, vv, c, y in l) for l in laws]
    check("S4 Ch (a): values tied throughout the channel: the gap is 0 whatever w(c) pays, w(c) is not constant, "
          "and the gap's form v(c) = alpha(v) + w(c)/b fails", gaps == [0, 0] and Ws == [0, 1] and tied[0] == tied[1] and w(0) != w(1))
    oneact = [[F(0)]]                                        # one act, one state, u = 0
    Js = [terms(oneact, (x,), 0, 0)[0] for x in vals]
    check("S4 Ch (b): one act, one state, u = 0, w(v) = v: J is 0 throughout, w is not constant, a(y) + b u(rec, y) is constant",
          Js == [0, 0, 0] and len(set(vals)) == 3 and oneact[0][0] == 0)

    # S5 W: an objective of her act does not by itself fix the harm
    follow = [(H, tied, y, y) for y in (0, 1)]
    oppose = [(H, tied, 1 - y, y) for y in (0, 1)]
    pay = lambda l: sum(pr for pr, vv, c, y in l if c == 1)
    check("S5 W: guessing a fair answer, paid when she says '1': following or opposing the answer, his payment 1/2 both times, "
          "her regret 0 and 1", pay(follow) == pay(oppose) == H and mean(follow, GUESS)[3] == 0 and mean(oppose, GUESS)[3] == 1)

    # S6 Cal: a class generated by her draw
    v = (F(1), F(0))
    law = [(H, v, 0, 0), (H, v, 1, 0)]
    gap_all = sum(pr * (v[rec_of(v)] - v[c]) for pr, vv, c, y in law)
    cls = [(pr, c) for pr, vv, c, y in law if c == 1]
    gap_cls = sum(pr * (v[rec_of(v)] - v[c]) for pr, c in cls) / sum(pr for pr, c in cls)
    soft = sum(H * (max(v) - v[b]) for b in (0, 1))
    check("S6 Cal: values (1, 0), each act with probability 1/2: softness 1/2, gap 1/2 in expectation, 1 on the class "
          "'the second act was taken'", soft == H and gap_all == H and gap_cls == 1)

    # S7 Cd: two maximisers with excess 0 and 1
    W = {"ref": F(0), "m1": F(1), "m2": F(1)}
    d = {"ref": F(0), "m1": F(0), "m2": F(1)}
    B = [m for m in W if W[m] == max(W.values())]
    check("S7 Cd: two maximisers with excess 0 and 1: the play always at the second has excess 1, the play always at the first 0; "
          "not every maximiser has positive excess", B == ["m1", "m2"] and d["m2"] > 0 and d["m1"] == 0 and min(d[m] for m in B) <= 0)

    # S8 B: the orientation, and (d) as an equality of differences
    okor, neg = True, False
    for flat in itertools.product(vals, repeat=4):
        u = [[flat[0], flat[1]], [flat[2], flat[3]]]
        for v in itertools.product(vals, repeat=2):
            for y in (0, 1):
                received, delivered = max(u[0][y], u[1][y]), u[rec_of(v)][y]
                J = terms(u, v, 0, y)[0]
                okor &= (received - delivered == J >= 0)
                neg |= (delivered - received < 0)
    check("S8 B: the bettor receives the best act's payoff and delivers the recommended act's: gain J >= 0; the opposite "
          "orientation gains -J, negative in some instance", okor and neg)

    def both(q, t, pi):
        return q * max(t - pi, 0) + (1 - q) * max(pi - t, 0), q * (1 - pi) * t + (1 - q) * pi * (1 - t)

    h, tr = both(H, H, F(1))
    check("S8 B (d): the two gains are not equal in general: 0 against 1/4 at pi = 1/2 (equal, 1/4, at pi = 1), q = t = 1/2",
          (h, tr) == (F(1, 4), F(1, 4)) and both(H, H, H) == (0, F(1, 4)))
    hx, tx = both(H, H, F(1))
    h0, t0 = both(H, H, H)
    check("S8 B (d): with probabilities 1 and 1/2 under the two laws the differences differ: 1/4 against 0",
          hx - h0 == F(1, 4) and tx - t0 == 0)

    # S9 Ec: a class generated by his action
    A = [(H, z, z) for z in (0, 1)]                          # (probability, regret z, membership m = z) on the A-starts
    R = [(H, z, 1 - z) for z in (0, 1)]                      # m = 1 - z on the R-starts
    freq = lambda S: sum(p for p, z, m in S if m == 1)
    within = lambda S: sum(p * z for p, z, m in S if m == 1) / freq(S)
    check("S9 Ec: the class m = 1 has frequency 1/2 on both samples, and the regret within it is 1 against 0",
          freq(A) == freq(R) == H and within(A) == 1 and within(R) == 0
          and sum(p * z for p, z, m in A) == sum(p * z for p, z, m in R) == H)

    # S10 (Adm): the weighted sum, not each worsening
    worse, tol = [F(3, 4), F(3, 4)], F(1)
    check("S10 (Adm): unit weights, forecast worsenings 3/4 and 3/4, tolerance 1: each within the tolerance, the sum 3/2 refused",
          all(x <= tol for x in worse) and sum(worse) == F(3, 2) > tol)

    # S11 the targets
    gain_ref, gain_adv = F(-1), F(0)
    check("S11 T (i): gains -1 under the reference and 0 advised meet a bound of 0 on the advised gain and differ by 1",
          gain_adv <= 0 and gain_adv - gain_ref == 1)
    check("S11 T (ii): a position in a payoff identically 0 gains 0 under every law", all(F(s) * 0 == 0 for s in (-1, 0, 1)))
    G, i = 4, 1
    reading = lambda p: F(sum(1 for j in range(G) if p > F(j, G)), G)
    margins = [F(1, k + 2) / G for k in range(50)]
    check("S11 T (iv): a raw price above the grid point 1/4 by a vanishing margin has grid reading 2/4 throughout: the reading "
          "does not approach the grid point", all(reading(F(i, G) + m) == F(i + 1, G) for m in margins) and margins[-1] < F(1, 200))


def main():
    sec1()
    R, A = sec4()
    sec3(R, A)
    sec6()
    sec5()
    sec7()
    sec8()
    repairs()
    sec3ab()
    sec10()
    sec11()
    sec12()
    repairs2()
    bad =[n for n, ok in CHECKS if not ok]
    if "--json" in sys.argv:
        print(json.dumps(DATA, indent=1))
    else:
        for n, ok in CHECKS:
            print(("ok   " if ok else "FAIL ") + n)
        print("%d checks, %d failed" % (len(CHECKS), len(bad)))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
