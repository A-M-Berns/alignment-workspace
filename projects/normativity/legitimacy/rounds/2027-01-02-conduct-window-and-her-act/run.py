#!/usr/bin/env python3
"""Exact checks for QUESTIONS.md and STATEMENT.md of this round.

Standard library only; every number is a fractions.Fraction.  `python3 run.py`
prints one line per check and exits non-zero if any fails; `--json` prints the
computed numbers.  Tags Q1 to Q4 follow QUESTIONS.md.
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


# ---------------------------------------------------------------- STATEMENT.md

def statement_instances():
    # §2 clause 3: a partial lie passes clause 1
    pm, Xv, said = F(1, 5), H, F(3, 10)
    check("S §2 partial lie: her price 1/5 -> 3/10 toward his 1/2 has value 0; his stated price is 1/5 from his own",
          guard_value(pm, said, Xv) == 0 and Xv - said == F(1, 5))

    # §4 without (NE-A): he prices yes at 1 where it comes three times in four; she follows him
    a = stake(H, F(1) - H)
    fade = F(3, 4) * (-a) * (1 - 1) + F(1, 4) * (-a) * (0 - 1)
    check("S §4 without (NE-A): his price 1, hers 1/2 -> 1, value 0; the bet against her move earns 1/4 an occasion",
          guard_value(H, F(1), F(1)) == 0 and a == 1 and fade == F(1, 4))

    # §4 without the guard: he talks her out of her own signal (Q1); the bet against her move
    tot = F(0)
    for yv in (0, 1):
        for sig in (0, 1):
            pr = H * (F(3, 4) if sig == yv else F(1, 4))
            p1 = F(3, 4) if sig else F(1, 4)
            a = stake(F(1, 4), H - p1)
            tot += pr * (-a) * (yv - H)
    check("S §4 without the guard: the bet against the moves he causes earns 1/4 an occasion at her prices", tot == F(1, 4))

    # §3 the bound of (1) in Instance M under the rule: the bet against her move earns 1/4 = least value / delta
    a = stake(H, H)
    fade = F(3, 4) * (-a) * (1 - 1) + F(1, 4) * (-a) * (0 - 1)
    check("S §3 Instance M under the rule: the bet against her move earns 1/4 an occasion, the bound (1/8)/(1/2)",
          fade == F(1, 4) == F(1, 8) / H)


def main():
    rng = random.Random(20270102)
    q1_window(rng)
    q2_feasible(rng)
    q3_digest()
    q4_act(rng)
    statement_instances()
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
