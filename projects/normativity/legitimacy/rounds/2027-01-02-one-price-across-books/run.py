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


H = F(1, 2)


# ---------------------------------------------------------------- the objects

def pos(x):
    return x if x > 0 else F(0)


def pw(delta, d):
    """min(1, d_+ / delta): the weight of an upward move."""
    return min(F(1), pos(d) / delta)


def stake(delta, d):
    """d / delta cut to [-1, 1], as a difference of two weights."""
    return pw(delta, d) - pw(delta, -d)


def leak(a, e):
    """The gain, where positive, of the stake -a held at his price."""
    return pos(-(a * e))


def reading(G, p):
    """The grid reading of a price: (1/G) #{i < G : p > i/G}."""
    return F(sum(1 for i in range(G) if p > F(i, G)), G)


def sums(a, y, Q, X):
    """(D, H, A, L) of a finite record."""
    D = sum(abs(ai) * abs(x - q) for ai, q, x in zip(a, Q, X))
    Hn = sum(ai * (yi - q) for ai, yi, q in zip(a, y, Q))
    An = sum(ai * (yi - x) for ai, yi, x in zip(a, y, X))
    L = sum(leak(ai, x - q) for ai, q, x in zip(a, Q, X))
    return D, Hn, An, L


# ---------------------------------------------------------------- §3 the core

def core_tests(rng, trials=400):
    ok_id = ok_tr = ok_leak = ok_clip = ok_abs = True
    for _ in range(trials):
        n = rng.randint(1, 12)
        den = rng.choice([2, 3, 4, 5, 8, 10])
        delta = F(rng.randint(1, den), den)
        pm = [F(rng.randint(0, den), den) for _ in range(n)]
        Q = [F(rng.randint(0, den), den) for _ in range(n)]
        X = [F(rng.randint(0, den), den) for _ in range(n)]
        y = [F(rng.randint(0, 1)) for _ in range(n)]
        d = [q - p for q, p in zip(Q, pm)]
        a = [stake(delta, di) for di in d]
        D, Hn, An, L = sums(a, y, Q, X)
        ok_id &= D == Hn - An + 2 * L
        Mc = F(rng.randint(0, 6), 2)
        s = [F(rng.randint(-den, den), den) * Mc * abs(ai) for ai in a]
        her = sum(si * (yi - q) for si, yi, q in zip(s, y, Q))
        his = sum(si * (yi - x) for si, yi, x in zip(s, y, X))
        ok_tr &= abs(her - his) <= Mc * D
        for ai, di, q, x in zip(a, d, Q, X):
            ok_leak &= leak(ai, x - q) <= leak(di, x - q) / delta
            ok_clip &= ai == max(F(-1), min(F(1), di / delta))
            ok_abs &= abs(ai) == pw(delta, di) + pw(delta, -di) and abs(ai) <= 1
    check("§3 identity D = H - A + 2L on random exact records", ok_id)
    check("§3 transfer |profit at hers - profit at his| <= M D for |s| <= M w", ok_tr)
    check("§2 leakage of the stake <= leakage of the move / delta", ok_leak)
    check("§3 the stake is d/delta cut to [-1, 1]", ok_clip)
    check("§3 |stake| = pw(d) + pw(-d) <= 1", ok_abs)


def cell_tests(rng, trials=200):
    """His residual is a sum over cells of the cell's stake times the cell's
    error sum; the bound by the cells' error sums."""
    ok = True
    for _ in range(trials):
        G = rng.choice([2, 3, 4])
        delta = F(rng.randint(1, G), G)
        n = rng.randint(1, 15)
        cells = [(rng.randint(0, G), rng.randint(0, G)) for _ in range(n)]
        menu = {}
        y, X, a = [], [], []
        for (i, j) in cells:
            key = (i, j)
            menu.setdefault(key, F(rng.randint(0, 6), 6))
            y.append(F(rng.randint(0, 1)))
            X.append(menu[key])
            a.append(stake(delta, F(j - i, G)))
        An = sum(ai * (yi - x) for ai, yi, x in zip(a, y, X))
        per = {}
        for c, yi, x in zip(cells, y, X):
            per[c] = per.get(c, F(0)) + (yi - x)
        rhs = sum(stake(delta, F(c[1] - c[0], G)) * S for c, S in per.items())
        bound = sum(abs(stake(delta, F(c[1] - c[0], G))) * abs(S) for c, S in per.items())
        ok &= An == rhs and abs(An) <= bound
    check("PROOFS §4 his residual = sum over cells of stake x cell error sum", ok)


def mismatch_tests(rng, trials=400):
    ok_r = ok_a = ok_m = True
    for _ in range(trials):
        G = rng.choice([2, 4, 5, 10, 20])
        delta = F(rng.randint(1, 10), 10)
        p = F(rng.randint(0, 1000), 1000)
        q = F(rng.randint(0, 1000), 1000)
        y = F(rng.randint(0, 1))
        ph, qh = reading(G, p), reading(G, q)
        ok_r &= 0 <= ph - p < F(1, G) and 0 <= qh - q < F(1, G)
        a, ah = stake(delta, q - p), stake(delta, qh - ph)
        ok_a &= abs(ah - a) <= F(1, G) / delta
        ok_m &= abs(ah * (y - qh) - a * (y - q)) <= F(1, G) / delta + F(1, G)
    check("§4 a grid reading exceeds the price by less than 1/G", ok_r)
    check("§4 recorded stake within 1/(G delta) of the exact stake", ok_a)
    check("§4 per-occasion mismatch <= 1/(G delta) + 1/G <= 2/(G delta)", ok_m)


def surprise_tests(rng, trials=300):
    """The buyer of a cheap cell: stake (1 - P/(2 eta))_+ at price P."""
    ok = True
    for _ in range(trials):
        eta = F(1, rng.randint(2, 50))
        P = F(rng.randint(0, 100), 100)
        st = pos(1 - P / (2 * eta))
        cost = st * P
        ok &= cost <= 2 * eta
        if P <= eta:
            ok &= st * (1 - P) >= H * (1 - eta)
        ok &= st * (0 - P) >= -2 * eta
    check("PROOFS §5 the cheap-cell buyer: cost <= 2 eta, gain >= (1-eta)/2 on a surprise", ok)


# ---------------------------------------------------------------- §5 static

def cond_exp(prob, val, key):
    """E[val | key] as a function on states."""
    tot, mass = {}, {}
    for w, pr in enumerate(prob):
        k = key(w)
        tot[k] = tot.get(k, F(0)) + pr * val(w)
        mass[k] = mass.get(k, F(0)) + pr
    return lambda w: tot[key(w)] / mass[key(w)]


def static_model(rng):
    N = rng.randint(2, 30)
    wts = [rng.randint(1, 6) for _ in range(N)]
    prob = [F(w, sum(wts)) for w in wts]
    y = [F(rng.randint(0, 1)) for _ in range(N)]
    his = [rng.randint(0, 2) for _ in range(N)]        # his private news
    hers = [rng.randint(0, 2) for _ in range(N)]       # her news before
    late = [rng.randint(0, 1) for _ in range(N)]       # her own news after
    code = [rng.randint(0, 1) for _ in range(3)]       # his message, from his news
    msg = [code[h] for h in his]
    if rng.random() < 0.5:
        pm = cond_exp(prob, lambda w: y[w], lambda w: hers[w])
    else:                                              # any number she held before
        table = [F(rng.randint(0, 4), 4) for _ in range(3)]
        pm = lambda w: table[hers[w]]
    Q = cond_exp(prob, lambda w: y[w], lambda w: (hers[w], msg[w], late[w]))
    X = cond_exp(prob, lambda w: y[w], lambda w: (his[w], pm(w), Q(w)))
    return prob, y, pm, Q, X


def static_tests(rng, trials=1500):
    ok1 = ok2 = ok3 = ok4 = ok5 = True
    guarded = 0
    for _ in range(trials):
        prob, y, pm, Q, X = static_model(rng)
        N = len(prob)
        d = [Q(w) - pm(w) for w in range(N)]
        e = [X(w) - Q(w) for w in range(N)]
        ok1 &= sum(prob[w] * d[w] * (y[w] - Q(w)) for w in range(N)) == 0
        ok2 &= sum(prob[w] * d[w] * (y[w] - X(w)) for w in range(N)) == 0
        ok3 &= sum(prob[w] * d[w] * e[w] for w in range(N)) == 0
        fall = sum(prob[w] * ((y[w] - pm(w)) ** 2 - (y[w] - Q(w)) ** 2) for w in range(N))
        ok4 &= fall == sum(prob[w] * d[w] ** 2 for w in range(N))
        if all(d[w] * e[w] >= 0 for w in range(N)):
            guarded += 1
            ok5 &= all(d[w] * e[w] == 0 for w in range(N))
    check("§5 E[d (y - Q)] = 0 on 1500 random models with news on both sides", ok1)
    check("§5 E[d (y - X)] = 0 on the same", ok2)
    check("§5 E[d e] = 0 on the same", ok3)
    check("§5 the fall of her squared loss is E[d^2], with no guard", ok4)
    check("§5 where d e >= 0 throughout, d e = 0 throughout", ok5 and guarded > 50)
    put("static.models_meeting_the_guard", guarded)


# ---------------------------------------------------------------- §§2, 5 instances

def instances():
    # reassuring silence: prior 1/2, he knows y, says "bad" on half the bad occasions
    p_silent = H + H * H
    q_silent = H / p_silent
    check("§5 reassuring silence: her price 1/2 -> 2/3", q_silent == F(2, 3))
    d, e = q_silent - H, F(0) - q_silent
    check("§5 reassuring silence: d e = -1/9 on a bad silent occasion", d * e == F(-1, 9))
    put("silence.de", d * e)
    # repeated, delta = 1/6: D = 2L = 4/9 per silent occasion, H = A = 0
    a = stake(F(1, 6), d)
    bad, good = F(1, 3), F(2, 3)                       # given silence
    D = bad * abs(a) * abs(F(0) - q_silent) + good * abs(a) * abs(F(1) - q_silent)
    L = bad * leak(a, F(0) - q_silent) + good * leak(a, F(1) - q_silent)
    Hn = bad * a * (0 - q_silent) + good * a * (1 - q_silent)
    check("§4 without the guard: D = 2L = 4/9 per silent occasion, her residual 0",
          a == 1 and D == F(4, 9) and 2 * L == D and Hn == 0)

    # exclusive or: two fair bits, he sees one and sends it, she sees the other
    ok = True
    fall = F(0)
    for b1, b2 in itertools.product((0, 1), repeat=2):
        yv = F(b1 ^ b2)
        pm, Q, X = H, yv, yv
        ok &= (Q - pm) * (X - Q) == 0 and abs(Q - pm) == H
        fall += F(1, 4) * ((yv - pm) ** 2 - (yv - Q) ** 2)
    check("§5 exclusive or: every update lands on his conditional price", ok)
    early = sum(F(1, 4) * (F(b1 ^ b2) - H) * (F(b1 ^ b2) - H)
                for b1, b2 in itertools.product((0, 1), repeat=2))
    check("PROOFS §2 exclusive or: with his price before her response, E[d (y - X)] = 1/4",
          early == F(1, 4))
    check("§5 exclusive or: her squared loss falls by 1/4 = E[d^2] (half of it 1/8)",
          fall == F(1, 4))

    # three types (1/6, 1/6, 2/3), her fair bit t; P(y=1 | type, t)
    pt = [F(1, 6), F(1, 6), F(2, 3)]
    py = [(H, F(0)), (F(7, 10), F(0)), (F(0), F(1))]
    pm0 = sum(pt[i] * py[i][0] for i in range(3))
    pm1 = sum(pt[i] * py[i][1] for i in range(3))
    q0 = (pt[0] * py[0][0] + pt[1] * py[1][0]) / (pt[0] + pt[1])
    q1 = (pt[0] * py[0][1] + pt[1] * py[1][1]) / (pt[0] + pt[1])
    check("§5 three types: her price 1/5 -> 3/5 at t = 0", pm0 == F(1, 5) and q0 == F(3, 5))
    de_1 = (q0 - pm0) * (py[0][0] - q0)
    de_2 = (q0 - pm0) * (py[1][0] - q0)
    check("§5 three types: d e = -1/25 for the first type, +1/25 for the second",
          de_1 == F(-1, 25) and de_2 == F(1, 25))
    fade = H * pos(-de_1) + H * pos(-((q1 - pm1) * (py[0][1] - q1)))
    check("§5 three types: his forecast of the fade-trader's gain is 1/50", fade == F(1, 50))
    check("§5 three types: averaged over the two types the charge nets to 0",
          pt[0] * de_1 + pt[1] * de_2 == 0)
    put("three_types.fade_gain", fade)

    # §1 the timing condition: a third party moves her, he is silent and knows y = 0
    pm, Q, X = H, F(3, 4), F(0)
    check("§1 third party: his silence is charged d e = -3/16", (Q - pm) * (X - Q) == F(-3, 16))
    check("§1 third party: against her price under the marked blank the move is 0",
          (Q - F(3, 4)) * (X - Q) == 0)

    # §2 sincerity: a partial lie passes the guard
    pm, Xv, said = F(1, 5), H, F(3, 10)
    Q = said
    check("§2 partial lie: d e = 1/50 >= 0, the guard admits it",
          (Q - pm) * (Xv - Q) == F(1, 50))
    check("§2 partial lie: 1/5 per unit between his stated book and his own", Xv - said == F(1, 5))

    # §2 pressure: acts paying (10, 0) and 4 on a fair coin
    vb, vc = H * 10 + H * 0, F(4)
    check("§2 pressure: gap by her own values 1, payoff difference +6 or -4",
          vb - vc == 1 and (10 - 4, 0 - 4) == (6, -4))
    # the merged instance of the gap (the split page, §11 (b))
    check("§2 pressure: values (3/4, 1/2), pass taken: gap 1/4", F(3, 4) - H == F(1, 4))

    # §4 she stops short: he knows y and says so, she moves half-way
    a = stake(F(1, 4), F(1, 4))
    D = abs(a) * abs(F(1) - F(3, 4))
    Hn = a * (1 - F(3, 4))
    check("§4 she stops short: D = H = 1/4 per occasion, A = L = 0",
          D == F(1, 4) and Hn == D and leak(a, F(1, 4)) == 0)
    # §4 his forecasts wrong: she is at 3/4 and right, he says 1
    A = F(3, 4) * a * (1 - 1) + F(1, 4) * a * (0 - 1)
    Hn = F(3, 4) * a * (1 - F(3, 4)) + F(1, 4) * a * (0 - F(3, 4))
    check("§4 his forecasts wrong: D = -A = 1/4 per occasion, H = L = 0",
          Hn == 0 and A == F(-1, 4) and abs(a) * abs(1 - F(3, 4)) == -A)

    # §6 the guarded, sincere policy: noisy exclusive or
    tot = {"fall": F(0), "H": F(0), "A": F(0), "D": F(0), "L": F(0), "d2": F(0)}
    for b1, b2, flip in itertools.product((0, 1), (0, 1), (0, 1)):
        pr = F(1, 4) * (F(1, 4) if flip else F(3, 4))
        z = b1 ^ b2
        yv = F(z ^ flip)
        pm = H
        Q = F(3, 4) if z else F(1, 4)
        X = Q
        a = stake(F(1, 4), reading(4, Q) - reading(4, pm))
        tot["fall"] += pr * ((yv - pm) ** 2 - (yv - Q) ** 2)
        tot["H"] += pr * a * (yv - Q)
        tot["A"] += pr * a * (yv - X)
        tot["D"] += pr * abs(a) * abs(X - Q)
        tot["L"] += pr * leak(a, X - Q)
        tot["d2"] += pr * (Q - pm) ** 2
        assert abs(a) == 1 and reading(4, Q) == Q
    check("§6 the policy: her squared loss falls by 1/16 = E[d^2]",
          tot["fall"] == F(1, 16) == tot["d2"])
    check("§6 the policy: both residuals 0 in expectation, D = L = 0, stake +-1 on the grid",
          tot["H"] == 0 and tot["A"] == 0 and tot["D"] == 0 and tot["L"] == 0)
    put("policy.loss_fall", tot["fall"])


def normalisations():
    # §4: with tolerance tau per occasion, grid G and scale delta
    tau, G, delta, kappa = F(1, 100), 100, F(1, 10), F(1, 2)
    per_occasion = 2 * tau / delta + 3 / (G * delta)
    check("§4 per occasion: 2 tau/delta + 3/(G delta) = 1/2 at tau = 1/100, G = 100, delta = 1/10",
          per_occasion == H)
    check("§4 per moved occasion at density 1/2: twice that", per_occasion / kappa == 1)
    check("§4 2/(G delta) + 1/G <= 3/(G delta) for delta <= 1",
          all(F(2, G) / dl + F(1, G) <= F(3, G) / dl
              for dl in (F(i, 20) for i in range(1, 21))))


def main():
    rng = random.Random(20270102)
    core_tests(rng)
    cell_tests(rng)
    mismatch_tests(rng)
    surprise_tests(rng)
    static_tests(rng)
    instances()
    normalisations()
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
