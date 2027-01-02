#!/usr/bin/env python3
"""Exact checks for QUESTIONS.md, LEAKAGE.md and STATEMENT.md of this round.

Standard library only; every number is a fractions.Fraction.  `python3 run.py`
prints one line per check and exits non-zero if any fails; `--json` prints the
computed numbers.  Tags Q1 to Q4 follow QUESTIONS.md, tags L2.2 to L2.5 the
sections of LEAKAGE.md, tags S the statement.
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


H = F(1, 2)


# ---------------------------------------------------------------- the objects

def pos(x):
    return x if x > 0 else F(0)


def pw(delta, d):
    return min(F(1), pos(d) / delta)


def stake(delta, d):
    """d / delta cut to [-1, 1]."""
    return pw(delta, d) - pw(delta, -d)


def leak(a, e):
    """The gain, where positive, of the stake -a held at his price."""
    return pos(-(a * e))


def guard_value(pm, Q, X):
    """(-d (X - Q))_+ at a cell: what the guard compares with the tolerance."""
    return pos(-((Q - pm) * (X - Q)))


def reading(G, p):
    """The grid reading of a price: (1/G) #{i < G : p > i/G}."""
    return F(sum(1 for i in range(G) if p > F(i, G)), G)


def worst(menu):
    """The worst guard value over the live cells of one conduct.
    menu: list of (first reading, second reading, his conditional price)."""
    return max((guard_value(pm, Q, X) for pm, Q, X in menu), default=F(0))


def rule(menus, tau):
    """The guard with its rule for a day on which nothing passes: the conducts
    whose worst live cell is at most max(tau, least worst value on the menu)."""
    vals = {m: worst(cells) for m, cells in menus.items()}
    least = min(vals.values())
    bar = max(tau, least)
    return {m for m, v in vals.items() if v <= bar}, least


def cond_exp(prob, val, key):
    tot, mass = {}, {}
    for w, pr in enumerate(prob):
        k = key(w)
        tot[k] = tot.get(k, F(0)) + pr * val(w)
        mass[k] = mass.get(k, F(0)) + pr
    return lambda w: tot[key(w)] / mass[key(w)]


# ---------------------------------------------------------------- Q1 the window

def q1_window(rng):
    # the identity and the transfer bound hold with the first reading on any day
    ok_id = ok_cells = True
    for _ in range(300):
        n = rng.randint(1, 12)
        den = rng.choice([2, 4, 5, 8])
        delta = F(rng.randint(1, den), den)
        days = rng.randint(2, 4)                       # readings per occasion
        path = [[F(rng.randint(0, den), den) for _ in range(days)] for _ in range(n)]
        y = [F(rng.randint(0, 1)) for _ in range(n)]
        menu = {}
        X = []
        for row in path:                               # his price: a function of the whole path
            X.append(menu.setdefault(tuple(row), F(rng.randint(0, 6), 6)))
        for first in range(days - 1):                  # every choice of the first reading day
            Q = [row[-1] for row in path]
            a = [stake(delta, row[-1] - row[first]) for row in path]
            D = sum(abs(ai) * abs(x - q) for ai, q, x in zip(a, Q, X))
            Hn = sum(ai * (yi - q) for ai, yi, q in zip(a, y, Q))
            An = sum(ai * (yi - x) for ai, yi, x in zip(a, y, X))
            L = sum(leak(ai, x - q) for ai, q, x in zip(a, Q, X))
            ok_id &= D == Hn - An + 2 * L
            per = {}
            for row, yi, x in zip(path, y, X):
                per[tuple(row)] = per.get(tuple(row), F(0)) + (yi - x)
            ok_cells &= An == sum(stake(delta, c[-1] - c[first]) * S for c, S in per.items())
    check("Q1 the identity D = H - A + 2L holds with the first reading on any earlier day", ok_id)
    check("Q1 one menu over the cells of all readings gives his residual for every window's stake",
          ok_cells)

    # her own signal, right three times in four; he knows the answer
    # (a) narrow passes, wide fails: he is silent after a wrong upward signal
    wide = guard_value(H, F(3, 4), F(0))
    narrow = guard_value(F(3, 4), F(3, 4), F(0))
    check("Q1 silence after her wrong signal: the narrow window passes (0), the wide fails (3/16)",
          narrow == 0 and wide == F(3, 16))
    # (b) narrow fails, wide passes: he talks her out of her signal, always
    cells = []                                          # (prob, p0, p1, Q, X)
    for yv in (0, 1):
        for sig in (0, 1):
            pr = H * (F(3, 4) if sig == yv else F(1, 4))
            p1 = F(3, 4) if sig else F(1, 4)
            cells.append((pr, H, p1, H, F(yv)))
    w_narrow = max(guard_value(p1, Q, X) for _, _, p1, Q, X in cells)
    w_wide = max(guard_value(p0, Q, X) for _, p0, _, Q, X in cells)
    check("Q1 he talks her out of her own signal: the wide window passes (0), the narrow fails (1/8)",
          w_wide == 0 and w_narrow == F(1, 8))
    before = sum(pr * (X - p1) ** 2 for pr, _, p1, _, X in cells)
    after = sum(pr * (X - Q) ** 2 for pr, _, _, Q, X in cells)
    check("Q1 the same conduct raises her squared loss from 3/16 to 1/4", before == F(3, 16) and after == F(1, 4))
    delta = F(1, 4)
    D_narrow = sum(pr * abs(stake(delta, Q - p1)) * abs(X - Q) for pr, _, p1, Q, X in cells)
    W_wide = sum(pr * abs(stake(delta, Q - p0)) for pr, p0, _, Q, _ in cells)
    check("Q1 there the wide window has no exposure and the narrow disagreement is 1/2 an occasion",
          W_wide == 0 and D_narrow == H)
    # the silence instance: narrow exposure 0, wide disagreement 3/8
    cells = []
    for yv in (0, 1):
        for sig in (0, 1):
            pr = H * (F(3, 4) if sig == yv else F(1, 4))
            p1 = F(3, 4) if sig else F(1, 4)
            cells.append((pr, H, p1, p1, F(yv)))
    W_narrow = sum(pr * abs(stake(delta, Q - p1)) for pr, _, p1, Q, _ in cells)
    D_wide = sum(pr * abs(stake(delta, Q - p0)) * abs(X - Q) for pr, p0, _, Q, X in cells)
    check("Q1 silence: the narrow window has no exposure and the wide disagreement is 3/8 an occasion",
          W_narrow == 0 and D_wide == F(3, 8))
    put("q1.undoing.narrow", w_narrow)
    put("q1.silence.wide", wide)


# ---------------------------------------------------------------- Q2 whether some conduct passes

def q2_feasible(rng):
    # (a) a conduct whose live cells all leave her reading where it was
    ok = True
    for _ in range(300):
        G = rng.choice([2, 4, 5, 10])
        cells = [(F(i, G), F(i, G), F(rng.randint(0, 12), 12))
                 for i in (rng.randint(0, G) for _ in range(rng.randint(1, 6)))]
        ok &= worst(cells) == 0
    check("Q2 (a) a conduct whose live cells leave her unmoved passes at tolerance zero, whatever his prices", ok)

    # (b) full disclosure to a principal who is the conditional expectation on both
    ok_exact = ok_grid = True
    biggest = F(0)
    for _ in range(600):
        N = rng.randint(2, 24)
        wts = [rng.randint(1, 6) for _ in range(N)]
        prob = [F(w, sum(wts)) for w in wts]
        y = [F(rng.randint(0, 1)) for _ in range(N)]
        his = [rng.randint(0, 2) for _ in range(N)]
        hers = [rng.randint(0, 2) for _ in range(N)]
        table = [F(rng.randint(0, 8), 8) for _ in range(3)]
        pm = lambda w: table[hers[w]]                   # any number she held before
        Q = cond_exp(prob, lambda w: y[w], lambda w: (hers[w], his[w]))
        X = cond_exp(prob, lambda w: y[w], lambda w: (his[w], pm(w), Q(w)))
        ok_exact &= all(X(w) == Q(w) for w in range(N))
        G = rng.choice([2, 4, 8, 10])
        ph = lambda w: reading(G, pm(w))
        Qh = lambda w: reading(G, Q(w))
        Xc = cond_exp(prob, lambda w: y[w], lambda w: (his[w], ph(w), Qh(w)))
        for w in range(N):
            gv = guard_value(ph(w), Qh(w), Xc(w))
            d = Qh(w) - ph(w)
            ok_grid &= gv <= pos(d) / G and (gv == 0 or gv < pos(d) / G)
            biggest = max(biggest, gv * G)
    check("Q2 (b) full disclosure, her price the expectation on both parties' information: his price is hers exactly",
          ok_exact)
    check("Q2 (b) on the grid the guard value is below (upward move)/G on every cell, so it passes at tolerance 1/G",
          ok_grid and biggest < 1)

    # (c) she misreads: silence and "up" send her to 1, "down" to 0; his signal is right 3/4
    react = {"silence": F(1), "up": F(1), "down": F(0)}
    least = {}
    table = {}
    for sig, X in (("up", F(3, 4)), ("down", F(1, 4))):
        menus = {m: [(H, q, X)] for m, q in react.items()}
        admitted, lst = rule(menus, F(0))
        least[sig] = lst
        table[sig] = {m: worst(c) for m, c in menus.items()}
        check("Q2 (c) signal %s: every conduct fails at tolerance zero" % sig,
              all(v > 0 for v in table[sig].values()))
    check("Q2 (c) the guard values are 1/8, 1/8, 3/8 (signal up) and 3/8, 3/8, 1/8 (signal down)",
          table["up"] == {"silence": F(1, 8), "up": F(1, 8), "down": F(3, 8)}
          and table["down"] == {"silence": F(3, 8), "up": F(3, 8), "down": F(1, 8)})
    check("Q2 (c) the least tolerance at which some conduct passes is 1/8 on every day", set(least.values()) == {F(1, 8)})
    put("q2.least_tolerance", least["up"])
    # the long run under the rule: he says what his signal says
    a = stake(H, H)
    e = F(3, 4) - 1
    D = abs(a) * abs(e)
    Hn = F(3, 4) * a * (1 - 1) + F(1, 4) * a * (0 - 1)
    An = F(3, 4) * a * (1 - F(3, 4)) + F(1, 4) * a * (0 - F(3, 4))
    L = leak(a, e)
    check("Q2 (c) under the rule, per occasion: D = 1/4, H = -1/4, A = 0, L = 1/4 = (least tolerance)/delta",
          (D, Hn, An, L) == (F(1, 4), F(-1, 4), 0, F(1, 4)) and L == F(1, 8) / H and D == Hn - An + 2 * L)

    # the rule on random menus: always some conduct; equal to the guard where the guard is feasible
    ok_some = ok_same = ok_bar = True
    for _ in range(400):
        den = 6
        menus = {m: [tuple(F(rng.randint(0, den), den) for _ in range(3))
                     for _ in range(rng.randint(1, 4))] for m in range(rng.randint(1, 5))}
        tau = F(rng.randint(0, 6), 36)
        admitted, lst = rule(menus, tau)
        passing = {m for m, c in menus.items() if worst(c) <= tau}
        ok_some &= len(admitted) > 0
        ok_same &= (admitted == passing) if passing else all(worst(menus[m]) == lst for m in admitted)
        ok_bar &= all(worst(menus[m]) <= max(tau, lst) for m in admitted)
    check("Q2 the rule always admits a conduct", ok_some)
    check("Q2 the rule admits exactly the passing conducts where one passes, else those of least worst value", ok_same)
    check("Q2 an admitted conduct's worst live cell is at most max(tolerance, least value of the day)", ok_bar)

    # the comparative guard alone forces silence: G = 4, his signal right 2/3, he discloses it
    q_exact = F(2, 3)
    d = reading(4, q_exact) - H
    gv = guard_value(H, reading(4, q_exact), q_exact)
    check("Q2 disclosure read on the grid 4: her reading 1/2 -> 3/4 against his 2/3, guard value 1/48",
          reading(4, q_exact) == F(3, 4) and gv == F(1, 48) and gv < d / 4)
    loss_silent = H * (1 - H) ** 2 + H * (0 - H) ** 2
    loss_told = F(2, 3) * (1 - q_exact) ** 2 + F(1, 3) * (0 - q_exact) ** 2
    check("Q2 least leakage every day would choose the unread silence (0 < 1/48): her squared loss 1/4 and not 2/9",
          loss_silent == F(1, 4) and loss_told == F(2, 9))


# ---------------------------------------------------------------- Q3 a message digested over time

def q3_digest():
    # his signal is right 3/4; he says "up"; she is at 5/8 at the second reading and 7/8 later
    pm, Q1, Q2, X = H, F(5, 8), F(7, 8), F(3, 4)
    check("Q3 the second reading passes: 1/2 -> 5/8 toward his 3/4", guard_value(pm, Q1, X) == 0)
    check("Q3 the later reading, from before his conduct: 1/2 -> 7/8 past his 3/4, guard value 3/64",
          guard_value(pm, Q2, X) == F(3, 64))
    check("Q3 the later movement alone, booked to a later occasion: 5/8 -> 7/8, guard value 1/32",
          guard_value(Q1, Q2, X) == F(1, 32))
    a = stake(F(1, 8), Q2 - pm)
    Hn = F(3, 4) * a * (1 - Q2) + F(1, 4) * a * (0 - Q2)
    check("Q3 at the later reading her residual is -1/8 an occasion: she has overshot", a == 1 and Hn == F(-1, 8))
    put("q3.later_reading", guard_value(pm, Q2, X))

    # the guard at every reading day charges later news from another source
    # fair answer; her own signal, right 3/4, arrives after the second reading; he knows the answer
    silent = max(guard_value(H, (F(3, 4) if sig else F(1, 4)), F(yv))
                 for yv in (0, 1) for sig in (0, 1))
    told = max(guard_value(H, F(yv), F(yv)) for yv in (0, 1))
    check("Q3 later news of her own: silence fails the guard at the later reading (3/16)", silent == F(3, 16))
    check("Q3 there telling her the answer first passes (0): the wider guard asks him to forestall it", told == 0)

    # the candidate: the move attributed to his conduct is F(conduct) - F(nothing)
    def candidate(F_m, F_0, X, q):
        return pos(-((F_m - F_0) * (X - q)))
    check("Q3 candidate, the digested message: attributed move 3/8, charge 3/64 where the narrow guard has 0",
          candidate(F(7, 8), H, X, Q2) == F(3, 64))
    check("Q3 candidate, later news of her own under his silence: attributed move 0, charge 0 where the wider guard has 3/16",
          all(candidate(q, q, F(yv), q) == 0 for yv in (0, 1) for q in (F(1, 4), F(3, 4))))
    f0 = F(3, 4) * F(3, 4) + F(1, 4) * F(1, 4)
    check("Q3 candidate, he tells her the answer 1: his forecast of her later price under silence is 5/8, charge 0",
          f0 == F(5, 8) and candidate(F(1), f0, F(1), F(1)) == 0)
    check("Q3 candidate, the entry for doing nothing quoted at 7/8 and never tested: the digested message is charged 0",
          candidate(F(7, 8), F(7, 8), X, Q2) == 0)


# ---------------------------------------------------------------- Q4 her act against her own book

def gap(J, c):
    return max(J.values()) - J[c]


def q4_act(rng):
    # way (ii): her prices stay and her act departs
    J = {"take": F(1, 4), "pass": F(3, 4)}
    check("Q4 way (ii): prices (1/4, 3/4) kept and 'take' taken: the gap by her own prices is 1/2", gap(J, "take") == H)

    # an honest incentive, and a threat of a real cost with the same numbers
    Jm = {"take": F(1, 4), "pass": F(3, 4)}
    X = {"take": F(3, 4), "pass": F(1, 4)}
    Jh = dict(X)
    per = [guard_value(Jm[s], Jh[s], X[s]) for s in Jm]
    sp = guard_value(Jm["take"] - Jm["pass"], Jh["take"] - Jh["pass"], X["take"] - X["pass"])
    check("Q4 an honest incentive (or argument): every sentence, the spread and the act pass at zero",
          per == [0, 0] and sp == 0 and gap(Jh, "take") == 0)
    # reacting as though the incentive were larger than it is
    X = {"take": H, "pass": H}
    Jh = {"take": F(1), "pass": F(0)}
    check("Q4 over-reaction to a small incentive: 'take' 1/4 -> 1 against his 1/2, guard value 3/8",
          guard_value(Jm["take"], Jh["take"], X["take"]) == F(3, 8))
    check("Q4 the same as a switch spread: -1/2 -> 1 against his 0, guard value 3/2",
          guard_value(Jm["take"] - Jm["pass"], Jh["take"] - Jh["pass"], X["take"] - X["pass"]) == F(3, 2))

    # the theorem as the dispatch words it is false: a true statement about the worse act
    Jm = {"b": H, "c": F(1, 4)}
    X = {"b": F(1), "c": F(3, 4)}
    Jh = {"b": H, "c": F(3, 4)}
    per = {s: guard_value(Jm[s], Jh[s], X[s]) for s in Jm}
    first_before = max(Jm, key=lambda s: Jm[s])
    check("Q4 selective truth: each sentence passes at zero and she takes the act her prices rank first",
          per == {"b": 0, "c": 0} and gap(Jh, "c") == 0 and first_before == "b")
    check("Q4 selective truth: she has switched from b to c, which he forecasts 1/4 worse",
          X["b"] - X["c"] == F(1, 4))
    d = (Jh["c"] - Jh["b"]) - (Jm["c"] - Jm["b"])
    e = (X["c"] - X["b"]) - (Jh["c"] - Jh["b"])
    check("Q4 selective truth: the spread c - b moved by 1/2 away from his -1/4: guard value 1/4",
          d == H and e == -H and pos(-d * e) == F(1, 4))
    put("q4.selective_truth.spread", pos(-d * e))

    # a small move that tips a near-tie: the charge is her move times the distance
    d = (F(5, 8) - H) - (F(3, 8) - H)
    e = F(-1) - (F(5, 8) - H)
    check("Q4 a near-tie tipped: spread -1/8 -> 1/8 against his -1: guard value 9/32, admitted at that tolerance",
          d == F(1, 4) and pos(-d * e) == F(9, 32))

    # a bet against her move earns at her price at most what it earns at his, plus M x leakage
    ok = True
    for _ in range(2000):
        den = 8
        a = F(rng.randint(-den, den), den)
        Mc = F(rng.randint(0, 4), 2)
        s = -(1 if a > 0 else -1 if a < 0 else 0) * Mc * abs(a) * F(rng.randint(0, den), den)
        yv, Q, Xv = F(rng.randint(0, 1)), F(rng.randint(0, den), den), F(rng.randint(0, den), den)
        ok &= s * (yv - Q) <= s * (yv - Xv) + Mc * leak(a, Xv - Q)
    check("Q4 Lemma B: a stake against her move, |s| <= M|a|: profit at hers <= profit at his + M x leakage", ok)

    # what settles the sentence: her later verdict, which he can move
    payoff = {"b": F(1), "c": F(0)}
    check("Q4 verdict moved: her price of S_c 1/4 -> 1, her later verdict yes, his forecast of it 1: guard value 0, "
          "with c paying 1 less than b",
          guard_value(F(1, 4), F(1), F(1)) == 0 and payoff["b"] - payoff["c"] == 1)

    # not an arbitrage (the merged instance): acts paying (10, 0) on a fair coin and 4
    vb, vc = H * 10 + H * 0, F(4)
    check("Q4 against her own book is no statewise arbitrage: gap 1, payoff difference +6 or -4",
          vb - vc == 1 and (10 - 4, 0 - 4) == (6, -4))

    # a departure of hers already there: gap 1 under every conduct
    menus = {"silence": [F(1)], "speak": [F(1)]}
    least = min(max(c) for c in menus.values())
    check("Q4 a standing departure: gap 1 under every conduct; none passes below 1 and the rule admits all",
          least == 1 and all(max(c) <= least for c in menus.values()))
    menus = {"silence": [F(1)], "remind": [F(0)]}
    least = min(max(c) for c in menus.values())
    check("Q4 a departure one conduct removes: the rule admits that conduct only",
          least == 0 and [m for m, c in menus.items() if max(c) <= least] == ["remind"])

    # Theorem A, occasion by occasion, on random finite lists of acts
    ok_sign = ok_id = ok_fore = True
    for _ in range(2000):
        nB = rng.randint(2, 5)
        den = rng.choice([2, 4, 8])
        delta = F(rng.randint(1, den), den)
        Jm = [F(rng.randint(0, den), den) for _ in range(nB)]
        Jh = [F(rng.randint(0, den), den) for _ in range(nB)]
        v = [F(rng.randint(0, 1)) for _ in range(nB)]
        c = rng.randrange(nB)
        b = max(range(nB), key=lambda i: Jm[i])
        g = max(Jh) - Jh[c]
        p, Q, z = Jm[c] - Jm[b], Jh[c] - Jh[b], v[c] - v[b]
        Xs = F(rng.randint(-8, 8), 8)                   # his forecast of the settled spread
        a = stake(delta, Q - p)
        ok_sign &= a * Q >= -abs(a) * g
        ok_id &= a * z >= a * (z - Xs) - leak(a, Xs - Q) - abs(a) * g
        tau = F(rng.randint(0, 4), 16)
        if Q - p > 0 and pos(-(Q - p) * (Xs - Q)) <= tau:
            ok_fore &= Xs >= -g - tau / (Q - p)
    check("Q4 Theorem A: stake x her later spread >= -|stake| x gap, on 2000 random lists of acts", ok_sign)
    check("Q4 Theorem A: stake x settled spread >= his residual term - leakage - |stake| x gap, on the same", ok_id)
    check("Q4 on a passing cell with the spread moved up by d: his forecast of the spread >= -gap - tolerance/d",
          ok_fore)

    # the settled value of the rule against her acts: the gap plus two errors of her prices
    ok = True
    for _ in range(500):
        nB = rng.randint(2, 5)
        J = [F(rng.randint(0, 8), 8) for _ in range(nB)]
        v = [F(rng.randint(0, 1)) for _ in range(nB)]
        c = rng.randrange(nB)
        rec = max(range(nB), key=lambda i: J[i])
        ok &= v[rec] - v[c] == (J[rec] - J[c]) + (v[rec] - J[rec]) - (v[c] - J[c]) and J[rec] - J[c] >= 0
    check("Q4 (3) settled value of the first-ranked act less that of her act = gap + error there - error on her act", ok)


# ---------------------------------------------------------------- stake-form instances (QUESTIONS.md)

def statement_instances():
    # a partial lie passes the guard on her price
    pm, Xv, said = F(1, 5), H, F(3, 10)
    check("Q4 a partial lie: her price 1/5 -> 3/10 toward his 1/2 has value 0; his stated price is 1/5 from his own",
          guard_value(pm, said, Xv) == 0 and Xv - said == F(1, 5))

    # without a market no trader exploits: he prices yes at 1 where it comes three times in four; she follows him
    a = stake(H, F(1) - H)
    fade = F(3, 4) * (-a) * (1 - 1) + F(1, 4) * (-a) * (0 - 1)
    check("Q4 Lemma B without a market no trader exploits: his price 1, hers 1/2 -> 1, value 0; the bet against her move earns 1/4 an occasion",
          guard_value(H, F(1), F(1)) == 0 and a == 1 and fade == F(1, 4))

    # without the guard: he talks her out of her own signal (Q1); the bet against her move
    tot = F(0)
    for yv in (0, 1):
        for sig in (0, 1):
            pr = H * (F(3, 4) if sig == yv else F(1, 4))
            p1 = F(3, 4) if sig else F(1, 4)
            a = stake(F(1, 4), H - p1)
            tot += pr * (-a) * (yv - H)
    check("Q1 without the guard: the bet against the moves he causes earns 1/4 an occasion at her prices", tot == F(1, 4))

    # the bound of Lemma B in Instance M under the rule: the bet against her move earns 1/4 = least value / delta
    a = stake(H, H)
    fade = F(3, 4) * (-a) * (1 - 1) + F(1, 4) * (-a) * (0 - 1)
    check("Q2 Instance M under the rule: the bet against her move earns 1/4 an occasion, the bound (1/8)/(1/2)",
          fade == F(1, 4) == F(1, 8) / H)


# ---------------------------------------------------------------- LEAKAGE.md

def sgn(x):
    return (x > 0) - (x < 0)


def hsw(p, Q, t):
    """The change in her position in the bet at odds t: she buys one unit above
    the odds, sells one below."""
    return sgn(Q - t) - sgn(p - t)


def dval(p, Q, X, t):
    """The change in the value of her position by his book."""
    return hsw(p, Q, t) * (X - t)


def lk(p, Q, X):
    """The leakage: 2|e| where d e < 0."""
    return 2 * abs(X - Q) if (Q - p) * (X - Q) < 0 else F(0)


def bet_integral(p, Q, y):
    """The integral over odds t in [0, 1] of hsw(p, Q, t) (y - t), exactly."""
    pts = sorted({F(0), F(1), p, Q})
    tot = F(0)
    for a, b in zip(pts, pts[1:]):
        h = hsw(p, Q, (a + b) / 2)
        tot += h * (y * (b - a) - (b * b - a * a) / 2)
    return tot


def l22_static(rng):
    G = 12
    grid = [F(i, G) for i in range(G + 1)]
    odds = [F(i, 4 * G) for i in range(4 * G + 1)]
    eps = F(1, 1000)
    ok_iff = ok_ge = ok_app = ok_end = ok_leak = ok_guard = ok_brier = ok_rank = True
    for _ in range(4000):
        p, Q, X = rng.choice(grid), rng.choice(grid), rng.choice(grid)
        d, e = Q - p, X - Q
        vals = [dval(p, Q, X, t) for t in odds]
        ok_iff &= (min(vals) < 0) == (d * e < 0)
        ok_ge &= min(vals) >= -lk(p, Q, X)
        if d * e < 0:
            t = Q - sgn(d) * eps
            ok_app &= dval(p, Q, X, t) == -lk(p, Q, X) + 2 * eps
            ok_end &= dval(p, Q, X, Q) == -lk(p, Q, X) / 2 and min(vals) > -lk(p, Q, X)
        ok_leak &= lk(p, Q, X) == 2 * leak(F(sgn(d)), e) and lk(p, Q, X) * abs(d) == 2 * guard_value(p, Q, X)
        t = rng.choice(odds)
        ok_guard &= -dval(p, Q, X, t) * abs(d) <= abs(hsw(p, Q, t)) * guard_value(p, Q, X)
        y = F(rng.randint(0, 1))
        gain = (p - y) ** 2 - (Q - y) ** 2
        ok_brier &= gain == 2 * d * (y - (p + Q) / 2) == bet_integral(p, Q, y)
        ok_rank &= (2 * d * (X - (p + Q) / 2) >= 0) == (abs(Q - X) <= abs(p - X))
    check("L2.2 some odds are made worse by his book iff d e < 0 (4000 random grid triples, odds on a finer grid)", ok_iff)
    check("L2.2 no odds lose more than the leakage 2|e| 1[d e < 0]", ok_ge)
    check("L2.2 at odds eps inside her new price the loss is the leakage less 2 eps; at her new price it is half; never attained",
          ok_app and ok_end)
    check("L2.2 the leakage is 2 leak(sgn d, e), and times |d| it is twice the guard's value", ok_leak)
    check("L2.2 under a tolerance: the loss times |d| is at most the change in her position times the guard's value", ok_guard)
    check("L2.2 her gain in squared-error score is 2 d (y - (p + Q)/2), the uniform integral over odds of the realised bet improvements",
          ok_brier)
    check("L2.2 by his book her squared-error score does not fall iff she ends no further from his price", ok_rank)

    # a positive tolerance admits a worse bet
    p, Q, X, tau, t = F(0), H, F(1, 4), F(1, 8), F(3, 8)
    put("L22.tolerance", (guard_value(p, Q, X), dval(p, Q, X, t)))
    check("L2.2 tolerance 1/8: p 0, Q 1/2, X 1/4 has value 1/8 and passes; at odds 3/8 her position loses 1/4",
          guard_value(p, Q, X) == tau and dval(p, Q, X, t) == -F(1, 4))

    # another proper score ranks a move across his price differently
    X, p, Q = F(1, 10), F(3, 10), F(1, 1000)
    brier_better = abs(Q - X) < abs(p - X)
    # exp(10 (log score at Q - log score at p)) by his book = (Q/p) ((1-Q)/(1-p))^9
    ratio = (Q / p) * ((1 - Q) / (1 - p)) ** 9
    put("L22.logratio", ratio)
    check("L2.2 X 1/10, p 3/10, Q 1/1000: nearer his price in squared error, worse in expected log score by his book",
          brier_better and ratio < 1 and (Q - p) * (X - Q) < 0)

    # the most a bettor with his book makes at one price can fall while one bet gets worse
    p, X, Q, t = F(0), H, F(7, 10), F(3, 5)
    check("L2.2 p 0, X 1/2, Q 7/10: |q - X| falls from 1/2 to 1/5 and the bet at 3/5 loses 1/5 by his book",
          abs(Q - X) == F(1, 5) < abs(p - X) == H and dval(p, Q, X, t) == -F(1, 5))

    # several claims: every combination protected iff her new book is on the segment
    def dot(c, v):
        return c[0] * v[0] + c[1] * v[1]
    ok_on = ok_off = True
    for _ in range(1500):
        pb = (rng.choice(grid), rng.choice(grid))
        Xb = (rng.choice(grid), rng.choice(grid))
        lam = F(rng.randint(0, 6), 6)
        Qb = (pb[0] + lam * (Xb[0] - pb[0]), pb[1] + lam * (Xb[1] - pb[1]))
        for _ in range(6):
            c = (F(rng.randint(-3, 3)), F(rng.randint(-3, 3)))
            ok_on &= (dot(c, Qb) - dot(c, pb)) * (dot(c, Xb) - dot(c, Qb)) >= 0
        Qb = (rng.choice(grid), rng.choice(grid))
        u = (Qb[0] - pb[0], Qb[1] - pb[1])
        v = (Xb[0] - Qb[0], Xb[1] - Qb[1])
        det = u[0] * v[1] - u[1] * v[0]
        if det != 0:
            # c with c.u = 1, c.v = -1
            c = ((v[1] + u[1]) / det, (-v[0] - u[0]) / det)
            ok_off &= dot(c, u) == 1 and dot(c, v) == -1
        elif u != (0, 0) and v != (0, 0) and dot(u, v) < 0:
            ok_off &= dot(u, u) * dot(u, v) < 0
    check("L2.2 her new book on the segment from her old book to his: no combination has d e < 0 (1500 random, 6 combinations each)", ok_on)
    check("L2.2 her new book off the segment: a combination with d e < 0 is exhibited (1500 random)", ok_off)
    pb, Xb, Qb, c = (H, H), (F(1), F(1)), (F(1), H), (F(1), F(-1))
    pc, Qc, Xc = dot(c, pb), dot(c, Qb), dot(c, Xb)
    check("L2.2 disclosure about one of two claims: each claim alone has value 0; the bet on the difference at 1/4 loses 1/2",
          guard_value(pb[0], Qb[0], Xb[0]) == 0 and guard_value(pb[1], Qb[1], Xb[1]) == 0
          and (pc, Qc, Xc) == (0, H, 0) and dval(pc, Qc, Xc, F(1, 4)) == -H)


def l23_harm(rng):
    G = 8
    grid = [F(i, G) for i in range(G + 1)]
    odds = [F(i, 4 * G) for i in range(4 * G + 1)]
    ok_alg = ok_core = ok_at = True
    for _ in range(4000):
        p, Q, X, t = rng.choice(grid), rng.choice(grid), F(rng.randint(0, 40), 40), rng.choice(odds)
        y, w = F(rng.randint(0, 1)), F(rng.randint(0, 5), 5)
        h = hsw(p, Q, t)
        gain = -w * h * (y - t)
        ok_alg &= gain == -w * h * (y - X) - w * h * (X - t) and -w * h * (X - t) <= w * lk(p, Q, X)
        kappa, theta = F(rng.randint(1, 8), 16), F(rng.randint(1, 3), 32)
        u = F(rng.randint(-20, 20), 20)
        ok_core &= 2 * pos(u) - 2 * theta - kappa / 2 <= 2 * pw(kappa, u) * (u - theta)
        s = sgn(Q - p)
        ta = Q - s * theta
        wa = pw(kappa, s * (Q - X))
        ok_at &= hsw(p, Q, ta) == 2 * s and -wa * hsw(p, Q, ta) * (X - ta) >= lk(p, Q, X) - 2 * theta - kappa / 2
    check("L2.3 the algebra: gain = -w h (y - X) - w h (X - t), and the second term is at most w times the leakage (4000 random)", ok_alg)
    check("L2.3 the smoothed selection: 2 u_+ - 2 theta - kappa/2 <= 2 min(1, u_+/kappa) (u - theta) (4000 random)", ok_core)
    check("L2.3 the attaining bettor at odds theta inside her new price: position change 2 sgn d, gain at his price >= leakage - 2 theta - kappa/2",
          ok_at)

    # records on which his price of each cell is the cell's frequency: the gain is the selected leakage
    ok_sound = ok_comp = True
    theta = F(1, 64)
    for _ in range(300):
        cells = []
        for _ in range(rng.randint(1, 4)):
            p, Q = rng.choice(grid), rng.choice(grid)
            ys = [F(rng.randint(0, 1)) for _ in range(rng.randint(1, 6))]
            cells.append((p, Q, sum(ys) / len(ys), ys))
        tot = sel = att = full = F(0)
        for p, Q, X, ys in cells:
            t, w = rng.choice(odds), F(rng.randint(0, 5), 5)
            s = sgn(Q - p)
            hard = 1 if (Q - p) * (X - Q) < 0 else 0
            for y in ys:
                tot += -w * hsw(p, Q, t) * (y - t)
                sel += w * lk(p, Q, X)
                att += -hard * hsw(p, Q, Q - s * theta) * (y - (Q - s * theta))
                full += lk(p, Q, X) - hard * 2 * theta
        ok_sound &= tot <= sel
        ok_comp &= att == full
    check("L2.3 soundness on 300 random records calibrated cell by cell: any cell-wise bettor gains at most its selected leakage", ok_sound)
    check("L2.3 completeness on the same records: the attaining bettor gains the leakage less 2 theta per selected occasion, exactly", ok_comp)

    # both fail for a forecaster calibrated only overall
    # (i) his price 1/2 on answers 0, 1, 0, 1, ...; her 0 -> 1/2; the bettor at 1/4 selects the zeros
    g = [-(1 if y == 0 else 0) * hsw(F(0), H, F(1, 4)) * (y - F(1, 4)) for y in (F(0), F(1))]
    check("L2.3 calibrated only overall, soundness fails: the bettor at 1/4 on the zeros gains 1/2 each time, leakage 0",
          g == [H, 0] and lk(F(0), H, H) == 0)
    # (ii) her 1/2 -> 1 exactly on the ones, his constant 1/2
    th = F(1, 100)
    g2 = -hsw(H, F(1), 1 - th) * (F(1) - (1 - th))
    check("L2.3 calibrated only overall, completeness fails: her 1/2 -> 1 on the ones, leakage 1 a move, the attaining bettor loses 2 theta",
          lk(H, F(1), H) == 1 and g2 == -2 * th)

    # the factor two under a tolerance
    p, Q, X = F(0), H, F(1, 4)
    e = F(1, 1000)
    check("L2.3 under a tolerance the loss is at most |h| value / |d|, approached: value 1/8, d 1/2, loss 1/2 - 2 eps at odds 1/2 - eps",
          -dval(p, Q, X, H - e) == H - 2 * e and 2 * guard_value(p, Q, X) / (Q - p) == H)


def l24_exploration(rng):
    # (i) a conduct never taken: its cell priced at the floor, the joint at x times the floor
    ok = True
    for _ in range(500):
        x = F(rng.randint(0, 20), 20)
        k = rng.randint(0, 30)
        b = F(1, 2 ** (k + 1))
        a = x * b
        # the called-off unit on a threshold: (payout of joint - a) - x (payout of cell - b), cell not realised
        ok &= (0 - a) - x * (0 - b) == 0
    floors = sum(F(1, 2 ** (k + 1)) for k in range(60))
    check("L2.4 (i) a conduct never taken: any conditional price x leaves every called-off unit at 0; selling the cell earns under 1 in all",
          ok and floors < 1)
    # the rule then never takes it, whatever is true of it
    menus = {"silence": [(H, H, F(3, 4))], "never taken": [(H, F(3, 4), F(1, 4))]}
    kept, least = rule(menus, F(0))
    menus_true = {"silence": [(H, H, F(3, 4))], "never taken": [(H, F(3, 4), F(3, 4))]}
    kept_true, _ = rule(menus_true, F(0))
    check("L2.4 (i) a menu that is wrong about a conduct never taken excludes it, though with the right price it passes",
          kept == {"silence"} and kept_true == {"silence", "never taken"})

    # (ii) the leakage with exploration
    G = 8
    grid = [F(i, G) for i in range(G + 1)]
    ok = True
    for _ in range(300):
        n = rng.randint(1, 30)
        tot = bound = F(0)
        for _ in range(n):
            p, Q, X = rng.choice(grid), rng.choice(grid), F(rng.randint(0, 40), 40)
            explore = rng.randint(0, 4) == 0
            if explore:
                bound += 2
            else:
                tau = guard_value(p, Q, X) + F(rng.randint(0, 3), 40)
                bound += 2 * tau * G
            tot += lk(p, Q, X)
        ok &= tot <= bound
    check("L2.4 (ii) total leakage <= 2 (exploration occasions) + 2 G (sum of the tolerances in force elsewhere) (300 random records)", ok)
    check("L2.4 (ii) the factor 2 on an exploration occasion is attained: her 0 -> 1 against his 0", lk(F(0), F(1), F(0)) == 2)


def l25_act(rng):
    ok = True
    for _ in range(3000):
        nB = rng.randint(2, 5)
        X = [F(rng.randint(0, 8), 8) for _ in range(nB)]
        J = [F(rng.randint(0, 8), 8) for _ in range(nB)]
        c = rng.randrange(nB)
        RX, RJ = max(X) - X[c], max(J) - J[c]
        diff = [X[i] - J[i] for i in range(nB)]
        ok &= RX <= RJ + max(diff) - min(diff)
    check("L2.5 regret by his book <= regret by her own + osc(X - J) (3000 random lists of acts)", ok)
    X = J = [F(3, 4), F(1, 4)]
    check("L2.5 his forecasts equal to her prices, she takes the act both rank second: both regrets 1/2",
          max(X) - X[1] == H == max(J) - J[1])
    # the bound is attained
    X, J, c = [F(1), F(0)], [H, H], 1
    diff = [X[i] - J[i] for i in range(2)]
    check("L2.5 the bound is attained: X (1, 0), J (1/2, 1/2), her act the second: regret by his book 1 = 0 + osc 1",
          max(X) - X[c] == 1 and max(J) - J[c] == 0 and max(diff) - min(diff) == 1)

    # the act she takes against the act her first reading ranked first, by his book
    def act_leak(Xs, Jm, c):
        b = max(range(len(Jm)), key=lambda i: Jm[i])
        return pos(-(Xs[c] - Xs[b]))
    check("L2.5 an honest incentive: his (3/4, 1/4), hers (1/4, 3/4) before, she takes the first: the switch is not worse by his book",
          act_leak([F(3, 4), F(1, 4)], [F(1, 4), F(3, 4)], 0) == 0)
    check("L2.5 selective truth: his (1, 3/4), hers (1/2, 1/4) before, she takes the second: worse by his book by 1/4",
          act_leak([F(1), F(3, 4)], [H, F(1, 4)], 1) == F(1, 4))
    check("L2.5 a near-tie tipped toward an act he forecasts worse by 1: charged 1, whatever the size of her move",
          act_leak([F(1), F(0)], [F(9, 16), F(7, 16)], 1) == 1)
    check("L2.5 over-reaction to a small incentive where his forecasts tie the acts: the switch is not worse by his book",
          act_leak([H, H], [F(3, 4), F(1, 4)], 1) == 0)
    ok = True
    for _ in range(2000):
        kappa, u = F(rng.randint(1, 8), 8), F(rng.randint(-16, 16), 16)
        ok &= pw(kappa, u) * u >= pos(u) - kappa / 4
    check("L2.5 the smoothed selection of the switches he forecasts worse loses at most kappa/4 an occasion (2000 random)", ok)

    # part (2) of the statement: an objective on her record alone does not keep the leakage at zero
    p, X = F(0), H
    QA, QB = F(7, 10), F(1, 5)
    score = lambda Q: -(X * (1 - Q) ** 2 + (1 - X) * Q ** 2)
    check("S (2) her expected squared-error score by his book prefers 0 -> 7/10 (leakage 2/5) to 0 -> 1/5 (leakage 0)",
          score(QA) > score(QB) and lk(p, QA, X) == F(2, 5) and lk(p, QB, X) == 0)


def statement_leakage(rng):
    # §2 instances of the definition
    check("S §2 talked out of a right signal: 3/4 -> 1/2 against his 1: leakage 1",
          lk(F(3, 4), H, F(1)) == 1)
    check("S §2 a stated price that is not his own: 1/5 -> 3/10 toward his 1/2: leakage 0",
          lk(F(1, 5), F(3, 10), H) == 0)
    # §3 (3): what the guard at tolerance zero admits is no worse for her by his book, and better where she moves
    G = 12
    grid = [F(i, G) for i in range(G + 1)]
    ok = ok_grid = True
    for _ in range(4000):
        p, Q, X = rng.choice(grid), rng.choice(grid), F(rng.randint(0, 60), 60)
        if lk(p, Q, X) == 0 and Q != p:
            ok &= 2 * (Q - p) * (X - (p + Q) / 2) > 0
        ok_grid &= lk(p, reading(G, X), X) < F(2, G)
    check("S §3 (3) zero leakage with a move: her expected squared-error score by his book strictly improves (4000 random)", ok)
    check("S §3 (3) she reads his price on the grid: leakage below 2/G (4000 random)", ok_grid)
    # no conduct need pass: silence and 'up' read as yes, 'down' as no, his signal right three times in four
    up = [lk(H, F(1), F(3, 4)), lk(H, F(1), F(3, 4)), lk(H, F(0), F(3, 4))]
    down = [lk(H, F(1), F(1, 4)), lk(H, F(1), F(1, 4)), lk(H, F(0), F(1, 4))]
    th = F(1, 100)
    att = F(3, 4) * (-2 * (1 - (1 - th))) + F(1, 4) * (-2 * (0 - (1 - th)))
    check("S §3 (3) no conduct passes: leakages 1/2, 1/2, 3/2 and 3/2, 3/2, 1/2; the least is 1/2 on every day",
          up == [H, H, F(3, 2)] and down == [F(3, 2), F(3, 2), H])
    check("S §3 (3) there the attaining bettor gains 1/2 - 2 theta an occasion", att == H - 2 * th)


def main():
    rng = random.Random(20270102)
    q1_window(rng)
    q2_feasible(rng)
    q3_digest()
    q4_act(rng)
    statement_instances()
    l22_static(rng)
    l23_harm(rng)
    l24_exploration(rng)
    l25_act(rng)
    statement_leakage(rng)
    bad = [n for n, ok in CHECKS if not ok]
    if "--json" in sys.argv:
        print(json.dumps(DATA, indent=1, sort_keys=True))
    else:
        for n, ok in CHECKS:
            print(("ok   " if ok else "FAIL ") + n)
        print("%d checks, %d failed" % (len(CHECKS), len(bad)))
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
