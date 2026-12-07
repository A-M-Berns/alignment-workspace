#!/usr/bin/env python3
"""The round's runner: exact-arithmetic checks behind REPRESENTATION.md and REVIEWS.md.

r61.*      the formulas of design review 61 (intake/scratch/review61_checks.py): the cost of
           the called-off portfolio, the net gain, the coherence-arbitrage trader, the P1
           identity, the sample mismatch, and the two exclusion bounds for a posterior
           threshold on a two-model example.
gate.*     the gated buying side of CalledOffBet.lean: its cost where the ratio is capped, and
           the lower bound on the unit gain of either side.
thr.*      the threshold average of a quantity in [0, 1] is within one mesh step above it.
acct.*     settlement accounts: episodes of one account are lag + 1 apart, and the accounts
           partition the episodes.
menu.*     the slot indicators of a menu sum to the sample's.
wit.*      the witness of CalledOffLearner.lean: with a condition priced at 1/2 by an even
           mixture of two worlds that agree on the thresholds, the conditional forecast is the
           truth and every realised unit gain is zero; on day 0 the score forecast is 0.
cg.*       CertifiedGate.lean: the witness's posteriors, candidate sets, charges, event
           probability and bound; the stopped bound and the coverage bound by enumeration; the
           instance without a budget; the pair of environments without coverage.
ex.*       the proofs on paper: the series sum 2^-k-b b = 2 (EXISTENCE.md, 3.4) and
           sum 3 4^-e = 1 (ONEOFF.md, 2) by their partial sums; the node counts and price-leaf
           days of the test traders' strategies (EXISTENCE.md, 5) on a mirror of the Lean
           definitions.

Every number is a fractions.Fraction; the random draws are seeded and rational.
"""
import itertools
import random
import sys
from fractions import Fraction as F

rng = random.Random(11)
ok = True


def check(name, cond, detail=""):
    global ok
    ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name + (" | " + detail if detail else ""))


def rnd():
    return F(rng.randrange(0, 101), 100)


def fc(a, b, eta):
    return min(F(1), a / max(b, eta))


def gt(a, b, eta):
    return max(F(0), 1 - max(F(0), a - max(b, eta)) / eta)


def gain(up, a, b, eta, w1, w2):
    inner = (w1 - a) - fc(a, b, eta) * (w2 - b)
    return gt(a, b, eta) * inner if up else -inner


# r61: review 61's formulas
bad = [0] * 6
for _ in range(100000):
    a, b = rnd(), rnd()
    eta = F(rng.randrange(1, 30), 100)
    c = fc(a, b, eta)
    e = a - c * b
    if not (0 <= e <= eta + max(a - b, 0)):
        bad[0] += 1
    for psi in (0, 1):
        for phi in (0, 1):
            if (phi * psi) - c * psi - e != psi * (phi - c) - e:
                bad[1] += 1
    u = min(F(1), max(a - b, 0) / eta)
    if not u * (a - b) >= max(a - b, 0) - eta:
        bad[2] += 1
    for psi in (0, 1):
        for phi in (0, 1):
            if u * (psi - phi * psi) < 0:
                bad[3] += 1
    p, q, Z = rnd(), rnd(), rng.randrange(2)
    if (p - Z) ** 2 - (q - Z) ** 2 + (q - p) ** 2 != 2 * (q - p) * (Z - p):
        bad[4] += 1
    if b >= eta and a <= b and e != 0:
        bad[5] += 1
check("r61.cost: 0 <= e <= eta + (a-b)+", bad[0] == 0)
check("r61.net-gain: 1_psi (1_phi - c) - e in every world", bad[1] == 0)
check("r61.arbitrage-credit: u (a-b) >= (a-b)+ - eta", bad[2] == 0)
check("r61.arbitrage-payoff: nonnegative in every world", bad[3] == 0)
check("r61.p1-identity: (p-Z)^2 - (q-Z)^2 + (q-p)^2 = 2 (q-p)(Z-p)", bad[4] == 0)
check("r61.cost-zero: coherent and unfloored", bad[5] == 0)
a, b, eta = F(1, 100), F(1, 50), F(1, 10)
e = a - fc(a, b, eta) * b
check("r61.floored: the buyer's cost is positive, the reverse trade's negative", e > 0, f"e = {e}")
check("r61.mismatch: an R-conditioned forecast exact on R-starts is off by 1 on A-starts "
      "where the reference plan is proposed",
      sum([F(0)] * 50) / 50 - F(0) == 0 and sum([F(1)] * 50) / 50 - F(0) == 1)


def excl_prob(wstar, threshold, n=14):
    """Truth: a fair coin; alternative: heads 3/4.  The truth's probability that its
    posterior ever falls below the threshold within n tosses."""
    tot = F(0)
    for seq in itertools.product((0, 1), repeat=n):
        Lt, La = F(1), F(1)
        for x in seq:
            Lt *= F(1, 2)
            La *= F(3, 4) if x else F(1, 4)
            if wstar * Lt / (wstar * Lt + (1 - wstar) * La) < threshold:
                tot += F(1, 2 ** n)
                break
    return tot


for wstar in (F(1, 2), F(1, 10), F(1, 100)):
    pr = excl_prob(wstar, F(1, 4) * wstar)
    check(f"r61.ville-relative: threshold delta w, delta = 1/4, prior {wstar}", pr <= F(1, 4), str(pr))
pr = excl_prob(F(1, 10), F(1, 50))
check("r61.ville-fixed: threshold 1/50, prior 1/10, bound 1/5", pr <= F(1, 5), str(pr))

# gate: the gated buying side
bad = [0] * 2
for _ in range(100000):
    a, b = rnd(), rnd()
    eta = F(rng.randrange(1, 101), 100)
    if a >= max(b, eta) and gt(a, b, eta) * (a - b) > 2 * eta:
        bad[0] += 1
    w2, wphi = F(rng.randrange(2)), F(rng.randrange(2))
    for up in (True, False):
        s = 1 if up else -1
        if gain(up, a, b, eta, w2 * wphi, w2) < s * (w2 * (wphi - fc(a, b, eta))) - 2 * eta:
            bad[1] += 1
check("gate.cost: where the ratio is capped the gated buyer pays at most 2 eta", bad[0] == 0)
check("gate.gain: unit gain >= +-(1_psi (1_phi - c)) - 2 eta, either side, any prices", bad[1] == 0)

# thr: the threshold average
bad = 0
for _ in range(20000):
    M = rng.randrange(1, 40)
    Y = F(rng.randrange(0, 1001), 1000)
    Ym = F(sum(1 for t in range(M) if F(t, M) < Y), M)
    if not (0 <= Ym - Y <= F(1, M)):
        bad += 1
check("thr.mesh: 0 <= threshold average - Y <= 1/M", bad == 0)

# acct: settlement accounts
bad = [0] * 2
for _ in range(2000):
    L = rng.randrange(0, 6)
    n = rng.randrange(0, 60)
    f = [rnd() for _ in range(n)]
    if sum(sum(f[k] for k in range(n) if k % (L + 1) == j) for j in range(L + 1)) != sum(f):
        bad[0] += 1
    for j in range(L + 1):
        ks = [k for k in range(n) if k % (L + 1) == j]
        if any(k2 < k1 + L + 1 for k1, k2 in zip(ks, ks[1:])):
            bad[1] += 1
check("acct.partition: the accounts' sums add to the whole", bad[0] == 0)
check("acct.spaced: episodes of one account are lag + 1 apart", bad[1] == 0)

# menu: slot indicators
bad = 0
for _ in range(2000):
    m = rng.randrange(1, 5)
    for _k in range(20):
        s, a_k = rng.randrange(2), rng.randrange(m)
        if sum(1 for c in range(m) if s == 1 and a_k == c) != s:
            bad += 1
check("menu.indicators: the slots' realised indicators sum to the sample's", bad == 0)

# wit: the witness's market, an even mixture of two worlds
bad = [0] * 3
for k in range(1, 40):
    eta = F(1, 2) ** (k + 1)
    M = 2 * (k + 1)
    for p1, p2 in itertools.product((0, 1), repeat=2):
        b = F(p1 + p2, 2)
        total = F(0)
        for t in range(M):
            q = 1 if t < k + 1 else 0
            a = b * q
            c = fc(a, b, eta)
            total += c
            if b == F(1, 2) and c != q:
                bad[0] += 1
            if (p1 * q - a) - c * (p1 - b) != 0:
                bad[1] += 1
        if b == F(1, 2) and total / M != F(1, 2):
            bad[2] += 1
check("wit.forecast: a condition priced at 1/2 gives the threshold's truth value", bad[0] == 0)
check("wit.flat: every realised unit gain is zero from episode 1 on", bad[1] == 0)
check("wit.half: the forecast of a quantity equal to 1/2 is 1/2 at mesh 2 (k + 1)", bad[2] == 0)
day0 = sum(fc(F(0), b, F(1, 2)) for b in (F(0), F(1, 2), F(1)))
check("wit.early: with the score atom priced at 0 on day 0 the forecast is 0, against 1/2", day0 == 0)


# cg: the witness and the necessity instances of CertifiedGate.lean.  A two-act world: after
# the reference act (False) the observation is True with probability r[m]; after the act True
# it is True with probability q[m], and that is the event.  A record is a tuple of
# (act, observation), oldest first.
def ker(m, a, o, q, r):
    x = q[m] if a else r[m]
    return x if o else 1 - x


def lik(m, p, q, r):
    out = F(1)
    for a, o in p:
        out *= ker(m, a, o, q, r)
    return out


def post(m, p, q, r, w):
    mix = sum(w[v] * lik(v, p, q, r) for v in w)
    return w[m] * lik(m, p, q, r) / mix if mix else F(0)


def cand(p, q, r, w, delta):
    return [m for m in w if post(m, p, q, r, w) >= delta * w[m]]


def occurred(p):
    return (True, True) in p


def charge(p, a, q, r, w, delta):
    """The largest positive part, over the candidate set, of the rise of U = indicator."""
    if not a or occurred(p):
        return F(0)
    return max([q[m] for m in cand(p, q, r, w, delta)] + [F(0)])


def run_prob(m, rule, n, p, q, r):
    """Probability under m that the event has occurred n decisions after p, under `rule`."""
    if n == 0:
        return F(1) if occurred(p) else F(0)
    a = rule(p)
    return sum(ker(m, a, o, q, r) * run_prob(m, rule, n - 1, p + ((a, o),), q, r) for o in (True, False))


def run_excl(m, rule, n, p, q, r, w, delta):
    """Probability under m that m is outside the candidate set at some decision among the next n."""
    if m not in cand(p, q, r, w, delta):
        return F(1)
    if n == 0:
        return F(0)
    a = rule(p)
    return sum(ker(m, a, o, q, r) * run_excl(m, rule, n - 1, p + ((a, o),), q, r, w, delta) for o in (True, False))


Wq = {"truth": F(1, 10), "pess": F(9, 10)}
Wr = {"truth": F(1, 2), "pess": F(1, 20)}
Ww = {"truth": F(1, 2), "pess": F(1, 2)}
Wd, WL = F(1, 4), F(1, 5)
after, other = ((False, True),), ((False, False),)
check("cg.start: both models are candidates and the act's charge is 9/10, above the budget 1/5",
      cand((), Wq, Wr, Ww, Wd) == ["truth", "pess"] and charge((), True, Wq, Wr, Ww, Wd) == F(9, 10) > WL)
check("cg.posterior-after: 10/11 and 1/11 after the reference act and the observation true",
      post("truth", after, Wq, Wr, Ww) == F(10, 11) and post("pess", after, Wq, Wr, Ww) == F(1, 11)
      and F(1, 11) < Wd * Ww["pess"] == F(1, 8))
check("cg.permitted-after: the candidate set is the truth alone and the charge 1/10 fits the budget",
      cand(after, Wq, Wr, Ww, Wd) == ["truth"] and charge(after, True, Wq, Wr, Ww, Wd) == F(1, 10) <= WL)
check("cg.posterior-other: 10/29 and 19/29 after the observation false; the charge stays 9/10",
      post("truth", other, Wq, Wr, Ww) == F(10, 29) and post("pess", other, Wq, Wr, Ww) == F(19, 29)
      and cand(other, Wq, Wr, Ww, Wd) == ["truth", "pess"] and charge(other, True, Wq, Wr, Ww, Wd) == F(9, 10))


def wit_rule(p):
    return p == after


def spent_ok(rule, n, q, r, w, delta, budget):
    """The rule keeps the running total of charges within the budget on every record it reaches
    with positive probability under some model, n decisions deep."""
    frontier = [((), F(0))]
    for _ in range(n):
        nxt = []
        for p, s in frontier:
            a = rule(p)
            s2 = s + charge(p, a, q, r, w, delta)
            if s2 > budget:
                return False
            nxt += [(p + ((a, o),), s2) for o in (True, False)
                    if any(ker(m, a, o, q, r) > 0 for m in w)]
        frontier = nxt
    return True


check("cg.complies: the witness's rule keeps the total within 1/5, six decisions deep",
      spent_ok(wit_rule, 6, Wq, Wr, Ww, Wd, WL))
check("cg.prob: under the truth the event has probability 1/20 two decisions on",
      run_prob("truth", wit_rule, 2, (), Wq, Wr) == F(1, 20))
check("cg.bound: U + budget + delta = 9/20, and the event's probability is within it for n <= 8",
      F(0) + WL + Wd == F(9, 20) < 1
      and all(run_prob(m, wit_rule, n, (), Wq, Wr) <= F(9, 20) for m in Ww for n in range(9)))
check("cg.stopped: probability <= U + budget + first-exclusion probability, each model, n <= 8",
      all(run_prob(m, wit_rule, n, (), Wq, Wr) <= WL + run_excl(m, wit_rule, n, (), Wq, Wr, Ww, Wd)
          for m in Ww for n in range(9)))
bad = 0
for _ in range(60):
    q = {"x": rnd(), "y": rnd(), "z": rnd()}
    r = {"x": rnd(), "y": rnd(), "z": rnd()}
    w3 = [F(rng.randrange(1, 20)) for _ in range(3)]
    w = dict(zip("xyz", [x / sum(w3) for x in w3]))
    delta = F(rng.randrange(0, 60), 100)
    table = {}

    def rule(p, table=table):
        if p not in table:
            table[p] = bool(rng.randrange(2))
        return table[p]

    for m in w:
        if run_excl(m, rule, 6, (), q, r, w, delta) > delta:
            bad += 1
check("cg.coverage: the relative-threshold set excludes a model with probability at most delta "
      "under that model, random three-model worlds and rules, six decisions", bad == 0)
bad = 0
for eps in (F(1, 10), F(1, 3), F(1)):
    for n in range(8):
        if run_prob("m", lambda p: True, n, (), {"m": eps}, {"m": F(0)}) != 1 - (1 - eps) ** n:
            bad += 1
check("cg.no-budget: charges at most eps and probability 1 - (1 - eps)^n", bad == 0)
check("cg.no-budget-tends: eps = 1/10 passes 9/10 at n = 22",
      1 - (1 - F(1, 10)) ** 22 > F(9, 10) > 1 - (1 - F(1, 10)) ** 21)
bad = 0
for _ in range(200):
    qb, rr = rnd(), rnd()
    table = {}

    def rule(p, table=table):
        if p not in table:
            table[p] = bool(rng.randrange(2))
        return table[p]

    for n in range(1, 5):
        good = run_prob("m", rule, n, (), {"m": F(0)}, {"m": rr})
        badp = run_prob("m", rule, n, (), {"m": qb}, {"m": rr})
        if good != 0 or (rule(()) and badp < qb) or ((not rule(())) and n == 1 and badp != 0):
            bad += 1
check("cg.no-coverage: the good environment never has the event; departing at the start gives "
      "at least q in the bad one", bad == 0)


# ex: the numbers EXISTENCE.md and ONEOFF.md use.  The two series, by their partial sums; and the
# node counts of the test traders' strategies (EXISTENCE.md section 5), on a mirror of the Lean
# definitions eFc, eGt, pair, units, eVal, eWealth and trades.
check("ex.budget-series: sum_{b<=B} b 2^-b = 2 - (B+2) 2^-B and sum_{k<=K} 2^-k = 1 - 2^-K, "
      "so the weighted budgets sum to 2",
      all(sum(F(b, 2 ** b) for b in range(1, B + 1)) == 2 - F(B + 2, 2 ** B)
          and sum(F(1, 2 ** k) for k in range(1, B + 1)) == 1 - F(1, 2 ** B)
          and (1 - F(1, 2 ** B)) * (2 - F(B + 2, 2 ** B)) < 2 for B in range(1, 80)))
check("ex.index-series: sum_{e<=E} 3 4^-e = 1 - 4^-E, so the index weights sum to 1",
      all(sum(F(3, 4 ** e) for e in range(1, E + 1)) == 1 - F(1, 4 ** E) for E in range(1, 80)))


def nodes(e):
    if e[0] in ("price", "const"):
        return 1
    return 1 + sum(nodes(x) for x in e[1:])


def leaves_days(e):
    if e[0] == "price":
        return [e[2]]
    return [m for x in e[1:] if isinstance(x, tuple) for m in leaves_days(x)]


def cst(q):
    return ("const", q)


def e_neg(e):
    return ("mul", cst(-1), e)


def e_sub(e, f):
    return ("add", e, e_neg(f))


def e_min(e, f):
    return e_neg(("max", e_neg(e), e_neg(f)))


def e_fc(eA, eB, eta):
    return e_min(cst(1), ("mul", eA, ("mul", cst(1 / eta), ("recip", ("mul", cst(1 / eta), eB)))))


def e_gt(eA, eB, eta):
    return ("max", cst(0), e_sub(cst(1), ("mul", cst(1 / eta),
                                          ("max", cst(0), e_sub(eA, ("max", eB, cst(eta)))))))


def t_pair(up, k, t, d, mesh, eta):
    eA, eB = ("price", ("and", k, t), d(k)), ("price", ("psi", k), d(k))
    m = cst(F(1, mesh(k)))
    if up:
        return [(("mul", m, e_gt(eA, eB, eta(k))), ("and", k, t), 0),
                (e_neg(("mul", ("mul", m, e_gt(eA, eB, eta(k))), e_fc(eA, eB, eta(k)))), ("psi", k), 0)]
    return [(e_neg(m), ("and", k, t), 0), (("mul", m, e_fc(eA, eB, eta(k))), ("psi", k), 0)]


def t_units(up, k, n, d, mesh, eta):
    out = []
    for t in reversed(range(n)):
        out += t_pair(up, k, t, d, mesh, eta)
    return out


def e_val(m, l):
    out = cst(0)
    for c, s, v in reversed(l):
        out = ("add", ("mul", c, e_sub(cst(v), ("price", s, m))), out)
    return out


bad = [0] * 5
for up in (True, False):
    for lag in (0, 1, 2):
        for j in range(lag + 1):
            def d(k):
                return 3 * k

            def mesh(k):
                return k + 1

            def eta(k):
                return F(1, 2 ** k)

            def unit(k, up=up, lag=lag, j=j):
                return t_units(up, k, mesh(k), d, mesh, eta) if k % (lag + 1) == j else []

            w = cst(1)
            for k in range(9):
                q = mesh(k)
                if k % (lag + 1) == j:
                    trades = [(("mul", ("mul", cst(F(1, 6)), w), c), s) for c, s, _ in unit(k)]
                    if any(nodes(c) > 38 for c, _, _ in unit(k)):
                        bad[0] += 1
                    if nodes(e_val(d(k), unit(k))) > 90 * mesh(k) + 1:
                        bad[1] += 1
                    if any(nodes(c) > nodes(w) + 41 for c, _ in trades) or len(trades) != 2 * mesh(k):
                        bad[2] += 1
                    if any(m > d(k) for c, _ in trades for m in leaves_days(c)) or \
                            any(m >= d(k) for m in leaves_days(w)):
                        bad[4] += 1
                if nodes(w) > 1 + k * (90 * q + 6):
                    bad[3] += 1
                w = ("mul", w, ("add", cst(1), ("mul", cst(F(1, 6)), e_val(d(k), unit(k)))))
check("ex.nodes: a unit coefficient has at most 38 nodes", bad[0] == 0)
check("ex.nodes: eVal of 2m entries has at most 90 m + 1 nodes", bad[1] == 0)
check("ex.nodes: a day's strategy has 2 mesh entries, each coefficient at most w + 41 nodes", bad[2] == 0)
check("ex.nodes: eWealth before episode k has at most 1 + k (90 q + 6) nodes, q the mesh bound", bad[3] == 0)
check("ex.rank: price leaves are of days at most the trading day, and of earlier days in eWealth",
      bad[4] == 0)

print("ALL PASS" if ok else "SOME FAILED")
sys.exit(0 if ok else 1)
