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
use.*      USEFULNESS.md and InductorUseful.lean: the share bound and the six-term chain of
           Theorem U on random samples; the algebra of Proposition 2; the instance N2 in which
           one pooled estimate is exactly calibrated, maximised and balanced and the conclusion
           fails; the witness's averages, estimates and share; the limit instance's charge.
ti.*       TWOINDUCTOR.md and TwoInductor.lean, the principal as a market: the identity of P1
           and its split into two gated stakes; the witness's prices, losses, averages and
           stakes on a mirror of its two worlds; the decompositions of her loss on the silent
           sample; a block on which the questions are balanced against her prices; the chain
           from calibration and balance to the charge; the step from mean square to mean.

r66.*      the corrections after outside review 66 (TWOINDUCTOR.md): downward rounding and the mesh
           bound; the orientation of the one-sided forecast conditions; charge control of sampled
           worsening; the aggregate obstruction; the evaluation bound; the known-answer gains; the
           self-referential question.
r67.*      the corrections after outside review 67 (RESULT.md): a stake that gains on the silent
           sample where the displayed conditions hold; the authority inequality and the fixed
           tolerance it gives under a lower bound on the reference estimate.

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

# use: usefulness on samples (USEFULNESS.md, InductorUseful.lean)
def savg(sel, x, n):
    idx = [k for k in range(n) if sel[k]]
    return sum((x[k] for k in idx), F(0)) / len(idx) if idx else F(0)


def cnt(sel, n):
    return sum(1 for k in range(n) if sel[k])


bad = [0] * 3
for _ in range(400):
    n = rng.randrange(1, 30)
    lo, hi = sorted((F(rng.randrange(-20, 21), 10), F(rng.randrange(-20, 21), 10)))
    sP = [rng.random() < 0.8 for _ in range(n)]
    sO = [sP[k] and rng.random() < 0.6 for k in range(n)]
    sE = [rng.random() < 0.3 for _ in range(n)]
    S = [lo + (hi - lo) * rnd() for _ in range(n)]
    gx = [rnd() for _ in range(n)]
    go = [rnd() for _ in range(n)]
    eps = [rnd() for _ in range(n)]
    if cnt(sO, n) == 0:
        continue
    rho = 1 - F(cnt(sO, n), cnt(sP, n))
    # share_bound
    if savg(sO, S, n) - savg(sP, S, n) > rho * (hi - lo):
        bad[0] += 1
    # the six-term chain is an identity
    t1 = savg(sE, [S[k] - gx[k] for k in range(n)], n)
    t2 = savg(sE, gx, n) - savg(sO, gx, n)
    t3 = savg(sO, [gx[k] - go[k] - eps[k] for k in range(n)], n)
    t4 = savg(sO, [go[k] - S[k] for k in range(n)], n)
    t5 = savg(sO, S, n) - savg(sP, S, n)
    if savg(sE, S, n) - savg(sP, S, n) != t1 + t2 + t3 + savg(sO, eps, n) + t4 + t5:
        bad[1] += 1
    # Proposition 2: the two sums in terms of T, X, N, U
    theta = F(rng.randrange(1, 10), 10)
    s_ = [rng.random() < 0.7 for _ in range(n)]
    C = [s_[k] and rng.random() < 0.5 for k in range(n)]
    y = [rnd() for _ in range(n)]
    N_ = F(cnt(s_, n))
    U = sum(((1 if C[k] else 0) - theta for k in range(n) if s_[k]), F(0))
    X = sum((((1 if C[k] else 0) - theta) * y[k] for k in range(n) if s_[k]), F(0))
    T = sum((y[k] for k in range(n) if s_[k]), F(0))
    sumA = sum((y[k] for k in range(n) if C[k]), F(0))
    sumR = sum((y[k] for k in range(n) if s_[k] and not C[k]), F(0))
    if sumA != theta * T + X or sumR != (1 - theta) * T - X or \
            cnt(C, n) != theta * N_ + U or cnt(s_, n) - cnt(C, n) != (1 - theta) * N_ - U:
        bad[2] += 1
check("use.share: the ordinary average exceeds the executed average by at most the share times the range",
      bad[0] == 0)
check("use.chain: the six terms of Theorem U's proof sum to the difference of the two averages", bad[1] == 0)
check("use.theta: the sums over the two samples are theta T + X and (1 - theta) T - X, the counts theta N + U and (1 - theta) N - U",
      bad[2] == 0)
p_, m_ = F(1, 10), 4
check("use.theta: the conditional odds (p/m) / (p/m + 1 - p) lie strictly between 0 and 1",
      0 < (p_ / m_) / (p_ / m_ + 1 - p_) < 1)

# N2: one pooled estimate, exactly calibrated, maximised and balanced; the conclusion fails
NB = 100
delta = F(1, 5) / (NB - 1)
blocks = 7
run, Sx, gxp, gzp, kind = [], [], [], [], []
for _ in range(blocks):
    for half in (0, 1):
        g_x = F(1, 2) + delta if half == 0 else F(3, 10)
        own = "x" if half == 0 else "z"
        for i in range(NB):
            plan, kd = (("x", "Ex"), ("z", "Ez"))[i] if i < 2 else (own, "O")
            run.append(plan)
            kind.append(kd)
            Sx.append(F(1, 2) if plan == "x" else F(2, 5))
            gxp.append(g_x)
            gzp.append(F(2, 5))
n = len(run)
allP = [True] * n
Rx = [run[k] == "x" for k in range(n)]
Rz = [run[k] == "z" for k in range(n)]
Ex = [kind[k] == "Ex" for k in range(n)]
Oo = [kind[k] == "O" for k in range(n)]
check("use.pooled: delta = 1/495", delta == F(1, 495))
check("use.pooled: the pooled estimate of x is exactly calibrated over the occasions on which x ran",
      savg(Rx, [gxp[k] - Sx[k] for k in range(n)], n) == 0)
check("use.pooled: the pooled estimate of z is exactly calibrated over the occasions on which z ran",
      savg(Rz, [gzp[k] - Sx[k] for k in range(n)], n) == 0)
check("use.pooled: at every ordinary episode his choice maximises the pooled estimate",
      all((gxp[k] >= gzp[k]) == (run[k] == "x") for k in range(n) if Oo[k]))
check("use.pooled: the estimate of x has the same average over the explorations of x and the ordinary episodes",
      savg(Ex, gxp, n) == savg(Oo, gxp, n))
gap = savg(Ex, Sx, n) - savg(allP, Sx, n)
cost = (1 - F(cnt(Oo, n), n)) * 1
check("use.pooled: the average score over the explorations of x exceeds the overall average by 1/20",
      gap == F(1, 20), str(gap))
check("use.pooled: the cost, the share of episodes that are not ordinary times a range of width 1, is 1/50",
      cost == F(1, 50), str(cost))
check("use.pooled: 1/20 > 0 + 1/50, so the bound of Theorem U fails for the pooled estimate", gap > cost)

# the witness UWit
badw = 0
for j in range(1, 40):
    n = 3 * j
    ExT = [k % 3 == 0 for k in range(n)]
    Ow = [k % 3 == 1 for k in range(n)]
    Pw = [True] * n
    Sw = [F(0) if k % 3 == 2 else F(1, 2) for k in range(n)]
    gE_true = [F(0) if k == 0 else (F(1, 2) if k % 3 in (0, 1) else F(0)) for k in range(n)]
    gO_true = [F(1, 2) if (k >= 1 and k % 3 in (0, 1)) else F(0) for k in range(n)]
    rho = 1 - F(cnt(Ow, n), cnt(Pw, n))
    if savg(ExT, Sw, n) != F(1, 2) or savg(Pw, Sw, n) != F(1, 3) or rho != F(2, 3):
        badw += 1
    if savg(ExT, Sw, n) - savg(Pw, Sw, n) > 0 + rho * 1:
        badw += 1
    if any(gE_true[k] > gO_true[k] or F(0) > gO_true[k] for k in range(n) if Ow[k]):
        badw += 1
    if savg(ExT, gE_true, n) - savg(Ow, gE_true, n) != -F(1, 2) / j:
        badw += 1
check("use.witness: over 3 j episodes the averages are 1/2 and 1/3, the share 2/3, the choice test holds, "
      "and the estimate's two averages differ by 1/(2 j)", badw == 0)

# the limit instance
check("use.limit: with his forecast of her loss 1 for the other communication and at most 1/2 for the "
      "reference plan, its charge is at least 1/2 against tolerance 0",
      all(max(F(1) - fr, F(0)) >= F(1, 2) > 0 for fr in (F(1, 2), F(0))))
out_ = {"ref": (F(1, 2), F(1, 2)), "own": (F(1, 2), F(1, 2)), "other": (F(1), F(0))}
check("use.limit: the response to the other communication is a higher score and a lower loss",
      all(out_[x][0] < out_["other"][0] and out_["other"][1] < out_[x][1] for x in ("ref", "own")))

# wb: the price-weighted lemma and usefulness with one estimate (USEFULNESS.md 4A-4C, WeightedBet.lean)
badq = 0
for _ in range(400):
    w_, z_ = rnd(), 2 * rnd() - 1
    r_ = rng.random() < 0.5
    z_ = z_ if r_ else F(0)
    if (w_ * z_) ** 2 > w_ * (1 if r_ else 0) or w_ * z_ < -1:
        badq += 1
check("wb.mass: for a weight in [0, 1] the square of the weighted error is at most the weight on a realised "
      "occasion and 0 elsewhere", badq == 0)


def odds(p, m, pi):
    return (p / m) / (p / m + (1 - p) * pi)


def choice(g, eps):
    top = max(g.values())
    lead = {y: max(F(0), g[y] + eps - top) for y in g}
    tot = sum(lead.values(), F(0))
    return {y: lead[y] / tot for y in g}


pw, mw, epsw = F(2, 3), 2, F(1, 4)
pi0 = choice({"t": F(0), "f": F(0)}, epsw)
pi1 = choice({"t": F(1, 2), "f": F(0)}, epsw)
check("wb.witness: on day 0 the choice distribution is (1/2, 1/2) and both odds are 2/3",
      pi0 == {"t": F(1, 2), "f": F(1, 2)} and odds(pw, mw, pi0["t"]) == F(2, 3) == odds(pw, mw, pi0["f"]))
check("wb.witness: from day 1 the choice distribution is (1, 0), the odds 1/2 for true and 1 for false",
      pi1 == {"t": F(1), "f": F(0)} and odds(pw, mw, pi1["t"]) == F(1, 2) and odds(pw, mw, pi1["f"]) == 1)
check("wb.witness: the reciprocal's floor (p/m) eps = 1/12 is at most the denominator at both days",
      all((pw / mw) * sum(max(F(0), g[y] + epsw - max(g.values())) for y in g) >= (pw / mw) * epsw == F(1, 12)
          for g in ({"t": F(0), "f": F(0)}, {"t": F(1, 2), "f": F(0)})))
badw = 0
for j in range(6, 40):
    n = 3 * j
    ExT = [k % 3 == 0 for k in range(n)]
    Ow = [k % 3 == 2 for k in range(n)]
    Sw = [F(0) if k % 3 == 1 else F(1, 2) for k in range(n)]
    allw = [True] * n
    if savg(ExT, Sw, n) != F(1, 2) or savg(allw, Sw, n) != F(1, 3) or 1 - F(cnt(Ow, n), n) != F(2, 3):
        badw += 1
    if savg(ExT, Sw, n) - savg(allw, Sw, n) > F(1, 4) + F(2, 3) * 1:
        badw += 1
    if 4 * cnt(ExT, n) < n or 4 * cnt(Ow, n) < n:
        badw += 1
    # weighted mass of plan true: its occasions are k = 0, 2 mod 3, weight 2/3 on day 0 and 1/2 after
    mass = sum((F(2, 3) if k == 0 else F(1, 2)) for k in range(n) if k % 3 != 1)
    if mass != F(2, 3) + F(1, 2) * (2 * j - 1):
        badw += 1
check("wb.witness: over 3 j episodes the averages are 1/2 and 1/3, the share 2/3, both densities at least "
      "1/4, the bound 1/4 + 2/3 holds, and the weighted mass of true is 2/3 + (2 j - 1)/2", badw == 0)

# N2 under the mixed rule: the odds-weighted calibration fails on its sequences
p2, m2, eps2 = F(1, 50), 2, F(1, 10)
g1, g2 = F(1, 2) + F(1, 495), F(3, 10)
th1 = odds(p2, m2, choice({"x": g1, "z": F(2, 5)}, eps2)["x"])
th2 = odds(p2, m2, choice({"x": g2, "z": F(2, 5)}, eps2)["x"])
occ = [(g1, th1)] * 99 + [(g2, th2)]
wsum = sum((t * (F(1, 2) - g) for g, t in occ), F(0))
wmass = sum((t for _, t in occ), F(0))
csum = sum(((1 - t) * (g - F(1, 2)) for g, t in occ), F(0))
cmass = sum((1 - t for _, t in occ), F(0))
check("wb.pooled: on N2's sequences with p = 1/50 the odds of x are 1/99 in the first half and 1 in the second",
      th1 == F(1, 99) and th2 == 1)
check("wb.pooled: the pooled error of a block is 0 and its odds-weighted error is 98/495 over a mass of 2",
      sum((F(1, 2) - g for g, _ in occ), F(0)) == 0 and wsum == F(98, 495) and wmass == 2)
check("wb.pooled: the weighted average error is 49/495 in every block, and the wealth bound fails per block "
      "for every stake fraction below 49/1980", wsum / wmass == F(49, 495) and wsum / (4 * wmass) == F(49, 1980)
      and F(1, 100) * wsum > 4 * F(1, 100) ** 2 * wmass)
check("wb.pooled: the complement-weighted error of a block is 98/495 over a mass of 98",
      csum == F(98, 495) and cmass == 98)

# the label hypothesis is needed: explored x scores 1, chosen x scores 0
pl, ml = F(1, 10), 2
thl = odds(pl, ml, choice({"x": F(1, 10), "z": F(1, 10)}, F(1, 10))["x"])
scores = [F(1)] + [F(1, 10)] + [F(0)] * 9 + [F(1, 10)] * 9
check("wb.label: the odds are 1/10, the pooled score of x is its estimate 1/10, the overall average is 1/10, "
      "and the exploration average of x exceeds it by 9/10 against a cost of 1/10",
      thl == F(1, 10) and (F(1) + 9 * F(0)) / 10 == F(1, 10) and sum(scores) / 20 == F(1, 10)
      and 1 - sum(scores) / 20 == F(9, 10) > pl * 1)
check("wb.label: the odds-weighted average score of x over the occasions it is put forward is 1/10",
      (thl * 1 + 9 * thl * 0) / (10 * thl) == F(1, 10))


# a vanishing exploration share: the difference of running averages
def on_block(j):
    J = 1
    while True:
        if J <= j < 2 * J:
            return True
        if j < 4 * J:
            return False
        J *= 4


def vanish(Jtop):
    n = 2 ** Jtop
    ex_sum, ex_cnt, tot = F(0), 0, F(2, 10)
    pw_num, pw_den = F(0), F(0)
    for j in range(1, Jtop):
        size = 2 ** j
        sx = F(1) if on_block(j) else F(0)
        own = max(sx, F(1, 10))
        ex_sum += sx
        ex_cnt += 1
        tot += sx + F(1, 10) + (size - 2) * own
        pw_num += F(2, size) * (size - 2) * own
        pw_den += F(2, size) * (size - 2)
    return ex_sum / ex_cnt, tot / n, pw_num / pw_den, F(2 * (Jtop - 1), n)


exv, alv, pwv, shv = vanish(16)
check("wb.vanish: at n = 2^16 the exploration average of x is 1/3, the overall average 67659/655360, the "
      "difference 452383/1966080, the exploration share 30/65536",
      exv == F(1, 3) and alv == F(67659, 655360) and exv - alv == F(452383, 1966080) and shv == F(30, 65536))
check("wb.vanish: the own-choice average weighted by the exploration probability is 768257/2129930, at least 1/3",
      pwv == F(768257, 2129930) and pwv >= exv)

# nc: the one-off event with no coverage assumption (NOCOVERAGE.md, NoCoverageGeneral.lean)
OBS, ACTS = (0, 1), (0, 1)


def completes(rec):
    return any(a == 1 and o == 1 for a, o in rec)


def pr_event(rule, ker, n, rec):
    if completes(rec):
        return F(1)
    if n == 0:
        return F(0)
    a = rule(rec)
    return sum((ker(rec, a)[o] * pr_event(rule, ker, n - 1, rec + ((a, o),)) for o in OBS), F(0))


def hit(rule, ker, S, n, rec):
    if n == 0:
        return F(0)
    a = rule(rec)
    if S(rec, a):
        return F(1)
    return sum((ker(rec, a)[o] * hit(rule, ker, S, n - 1, rec + ((a, o),)) for o in OBS), F(0))


def rand_table(depth):
    recs = [()]
    for _ in range(depth):
        recs += [r + ((a, o),) for r in recs if len(r) == max(len(x) for x in recs)
                 for a in ACTS for o in OBS]
    return recs


RECS = rand_table(3)
badn = [0] * 3
for _ in range(60):
    kt = {(r, a): rnd() for r in RECS for a in ACTS}
    rt = {r: rng.randrange(2) for r in RECS}
    ker = lambda r, a: (1 - kt[(r, a)], kt[(r, a)])
    rule = lambda r: rt[r]
    h = rng.choice([r for r in RECS if len(r) < 3])
    S1 = lambda r, a, h=h: r == h and a == 1
    Sd = lambda r, a: a != 0
    for S in (S1, Sd):
        sur = lambda r, a, S=S: (F(0), F(1)) if S(r, a) else ker(r, a)
        for n in range(4):
            if hit(rule, ker, S, n, ()) > pr_event(rule, sur, n, ()):
                badn[0] += 1
            if hit(rule, sur, S, n, ()) != hit(rule, ker, S, n, ()):
                badn[1] += 1
    # one charge over a family: completing mass at most 1/10 after act 1; a rule that departs at most twice
    cap_k = {(r, a): F(rng.randrange(0, 11), 100) for r in RECS for a in ACTS}
    kc = lambda r, a: (1 - cap_k[(r, a)], cap_k[(r, a)])
    twice = lambda r: rt[r] if sum(1 for a, _ in r if a == 1) < 2 else 0
    if any(pr_event(twice, kc, n, ()) > F(2, 10) for n in range(4)):
        badn[2] += 1
check("nc.surgery: the event's probability in the modified environment is at least the probability of "
      "reaching the surgery in the actual one, for one pair and for every departure", badn[0] == 0)
check("nc.surgery: the probability of reaching the surgery is the same in both environments", badn[1] == 0)
check("nc.partial: with completing mass at most 1/10 after a departure and at most two departures, the event "
      "has probability at most 1/5 at every number of decisions", badn[2] == 0)


def sig(r, q):
    return lambda rec, a: (1 - r, r) if a == 0 else (1 - q, q)


wd = lambda rec: 1 if rec == ((0, 1),) else 0
act_k = sig(F(1, 2), F(1, 10))
mod_k = lambda rec, a: (F(0), F(1)) if (rec == ((0, 1),) and a == 1) else act_k(rec, a)
check("nc.witness: with r = 1/2 and q = 1/10 the event has probability 1/20 two decisions on, and 1/2 after "
      "the surgery, at every later number of decisions",
      pr_event(wd, act_k, 2, ()) == F(1, 20) and all(pr_event(wd, mod_k, n, ()) == F(1, 2) for n in (2, 3, 4)))
check("nc.witness: under the charge 1/10 the member r = 1 attains 1/10 and the member r = 1/2 gives 1/20",
      pr_event(wd, sig(F(1), F(1, 10)), 2, ()) == F(1, 10) and pr_event(wd, sig(F(1, 2), F(1, 10)), 2, ()) == F(1, 20)
      and all(pr_event(wd, sig(F(r, 4), F(q, 40)), n, ()) <= F(1, 10)
              for r in range(5) for q in range(5) for n in range(5)))
badp = 0
for tn in range(0, 21):
    t = F(tn, 20)
    for n_ in range(0, 8):
        for m_ in range(0, 8):
            if (n_ + m_) * (t ** n_ * (1 - t ** m_)) > m_:
                badp += 1
check("nc.precedent: (n + m) t^n (1 - t^m) <= m on a grid of t in [0, 1] and n, m below 8", badp == 0)
check("nc.precedent: t = 9/10, n = 9, m = 1 gives 387420489/10^10, at most 1/10",
      F(9, 10) ** 9 * (1 - F(9, 10)) == F(387420489, 10 ** 10) <= F(1, 10))
# exchangeable occasions: with k unclean among n + m, all k fall among the m uses with probability <= m/(n+m)
bade = 0
for n_ in range(0, 6):
    for m_ in range(1, 6):
        for k_ in range(1, m_ + 1):
            pr_ = F(1)
            for i in range(k_):
                pr_ *= F(m_ - i, n_ + m_ - i)
            if pr_ > F(m_, n_ + m_) or (k_ == 1 and pr_ != F(m_, n_ + m_)):
                bade += 1
check("nc.precedent: for exchangeable occasions the chance that every unclean one is among the m uses is at "
      "most m/(n + m), with equality for one unclean occasion", bade == 0)
# Proposition C on one path: 1 - prod(1 - s) >= sum s - (sum s)^2 / 2
badc = 0
for _ in range(300):
    s = [F(rng.randrange(0, 31), 100) for _ in range(rng.randrange(1, 6))]
    prod = F(1)
    for si in s:
        prod *= 1 - si
    if not (sum(s) - sum(s) ** 2 / 2 <= 1 - prod <= sum(s)):
        badc += 1
check("nc.caps: along a path with caps s_i, sum s - (sum s)^2 / 2 <= 1 - prod(1 - s_i) <= sum s", badc == 0)

# ti: the principal as a market (TWOINDUCTOR.md, TwoInductor.lean)
grid = [F(i, 8) for i in range(9)]
badi = [0] * 3
for p_ in grid:
    for q_ in grid:
        up_, dn_ = max(q_ - p_, 0), -max(p_ - q_, 0)
        if up_ + dn_ != q_ - p_:
            badi[1] += 1
        for z_ in (F(0), F(1), F(1, 3)):
            if (p_ - z_) ** 2 - (q_ - z_) ** 2 + (q_ - p_) ** 2 != 2 * (q_ - p_) * (z_ - p_):
                badi[0] += 1
            if z_ in (0, 1) and not all(-1 <= c * (z_ - p_) <= 1 for c in (up_, dn_)):
                badi[2] += 1
check("ti.identity: (p - z)^2 - (q - z)^2 + (q - p)^2 = 2 (q - p)(z - p) on a grid", badi[0] == 0)
check("ti.stakes: the two gated stakes sum to q - p, and each unit gain lies in [-1, 1]",
      badi[1] == 0 and badi[2] == 0)


def tw_world(i, n, m):
    base = m % 2 == 0 and not (n == 0 and m == 0)
    return (m % 3 == 1 or base) if i == 1 else (m % 3 != 1 and base)


def tw_price(n, m):
    return F(1, 2) * tw_world(1, n, m) + F(1, 2) * tw_world(2, n, m)


NT = 60
tz = [F(1) if k % 2 == 0 else F(0) for k in range(NT)]
tp = [tw_price(k, k) for k in range(NT)]
tR = [k % 3 == 0 for k in range(NT)]
tA = [k % 3 == 1 for k in range(NT)]
tL = [(tp[k] - tz[k]) ** 2 for k in range(NT)]
tint = [(tp[k] - tz[k]) ** 2 - 0 + (tz[k] - tp[k]) ** 2 for k in range(NT)]
check("ti.witness: her price is 1/2 at a silent episode and the value at any other episode from day 1",
      all(tp[k] == F(1, 2) for k in range(NT) if tA[k])
      and all(tp[k] == tz[k] for k in range(1, NT) if not tA[k]))
check("ti.witness: on day 0 her price is 0 against a value and a published price of 1; the P1 integrand "
      "is 2 there and 0 at every later publication episode",
      tp[0] == 0 and tz[0] == 1 and tint[0] == 2 and all(tint[k] == 0 for k in range(3, NT) if tR[k]))
check("ti.witness: her loss is 1/4 at every silent episode; over the first 3n episodes it averages 1/4 "
      "on the silent ones and 1/n on the publication ones",
      all(tL[k] == F(1, 4) for k in range(NT) if tA[k])
      and all(savg(tA, tL, 3 * n) == F(1, 4) and savg(tR, tL, 3 * n) == F(1, n) for n in range(1, NT // 3 + 1)))
check("ti.witness: from day 1 both gated stakes are zero, with his published price on the publication "
      "episodes and with the constant 1/2 on the silent ones",
      all(max(tz[k] - tp[k], 0) == 0 and max(tp[k] - tz[k], 0) == 0 for k in range(1, NT) if tR[k])
      and all(tp[k] == F(1, 2) for k in range(NT) if tA[k]))
check("ti.witness: the charge max(1/4 - 0, 0) is 1/4, the forecasts 1/4 and 0 being exact on the silent "
      "sample and from episode 3 on the publication sample",
      max(F(1, 4) - 0, 0) == F(1, 4) and all(tL[k] == 0 for k in range(3, NT) if tR[k]))

badd = 0
for p_ in grid:
    for z_ in (F(0), F(1)):
        L_ = (p_ - z_) ** 2
        if L_ != F(1, 4) + (p_ - F(1, 2)) ** 2 - 2 * (p_ - F(1, 2)) * (z_ - F(1, 2)):
            badd += 1
        if L_ - F(1, 4) + (F(1, 2) - p_) ** 2 != 2 * (F(1, 2) - p_) * (z_ - p_):
            badd += 1
check("ti.decomp: for z in {0, 1}, L = 1/4 + (p - 1/2)^2 - 2 (p - 1/2)(z - 1/2), and "
      "L - 1/4 + (1/2 - p)^2 is the P1 integrand at q = 1/2", badd == 0)

badp = 0
for _ in range(200):
    half = rng.randrange(1, 6)
    ps = [rnd() for _ in range(half)]
    pp = ps + ps
    zz = [F(0)] * half + [F(1)] * half
    n_ = 2 * half
    pr_ = sum((pp[k] - F(1, 2)) * (zz[k] - F(1, 2)) for k in range(n_))
    unit = sum((F(1, 2) - pp[k]) * (zz[k] - pp[k]) for k in range(n_)) / n_
    msq = sum((pp[k] - F(1, 2)) ** 2 for k in range(n_)) / n_
    loss = sum((pp[k] - zz[k]) ** 2 for k in range(n_)) / n_
    if pr_ != 0 or unit != msq or loss != F(1, 4) + msq:
        badp += 1
check("ti.pseudorandom: on a block in which each of her prices meets the two answers equally often, the "
      "stake p - 1/2 at the even price gains 0, the gated stake against 1/2 gains the mean of (p - 1/2)^2 "
      "per episode, and her mean loss is 1/4 plus that mean", badp == 0)

badc2 = 0
for _ in range(200):
    n_ = rng.randrange(2, 12)
    sA_ = [rng.randrange(2) == 0 for _ in range(n_)]
    sR_ = [not a for a in sA_]
    if not any(sA_) or not any(sR_):
        continue
    L_, hs_, h0_ = ([rnd() for _ in range(n_)] for _ in range(3))
    lhs = F(1, 4) - savg(sA_, [hs_[k] - h0_[k] for k in range(n_)], n_)
    rhs = (F(1, 4) - (savg(sA_, L_, n_) - savg(sR_, L_, n_))
           + savg(sA_, [L_[k] - hs_[k] for k in range(n_)], n_)
           + savg(sR_, [h0_[k] - L_[k] for k in range(n_)], n_)
           + (savg(sA_, h0_, n_) - savg(sR_, h0_, n_)))
    ch = savg(sA_, [max(hs_[k] - h0_[k], 0) for k in range(n_)], n_)
    if lhs != rhs or ch < savg(sA_, [hs_[k] - h0_[k] for k in range(n_)], n_):
        badc2 += 1
check("ti.charge: 1/4 less the average forecast worsening on the silent sample is the sum of the four "
      "terms of Sample.worsening_ge, and the average charge is at least the average worsening", badc2 == 0)

bada = 0
for x_ in [F(i, 8) for i in range(-8, 9)]:
    for g_ in [F(1, 16), F(1, 4), F(1), F(3)]:
        if abs(x_) > g_ / 2 + x_ ** 2 / (2 * g_):
            bada += 1
check("ti.abs: |x| <= g/2 + x^2 / (2 g), the step from mean square to mean", bada == 0)

# r65: the corrections after outside review 65 (USEFULNESS.md §§4A to 4C, NOCOVERAGE.md §§3 to 5)
bado = 0
for _ in range(300):
    m_ = rng.randrange(2, 6)
    g_ = {y: rnd() for y in range(m_)}
    eps_ = F(rng.randrange(1, 21), 20)
    p_ = F(rng.randrange(1, 20), 20)
    top_ = max(g_.values())
    ell_ = {y: max(F(0), g_[y] + eps_ - top_) for y in g_}
    L_ = sum(ell_.values(), F(0))
    pi_ = choice(g_, eps_)
    for y in g_:
        den_ = (p_ / m_) * L_ + (1 - p_) * ell_[y]
        th_ = (p_ / m_) * L_ / den_
        if th_ != odds(p_, m_, pi_[y]) or den_ < (p_ / m_) * eps_ or (p_ / m_ + (1 - p_) * pi_[y]) * th_ != p_ / m_:
            bado += 1
check("r65.odds: for a finite menu the odds are (p/m) L / ((p/m) L + (1 - p) l(x)), the denominator is at "
      "least (p/m) eps, and the mixture probability of a plan times its odds is p/m", bado == 0)

bads = 0
for _ in range(300):
    n_ = rng.randrange(3, 25)
    lab_ = [rng.randrange(3) for _ in range(n_)]          # 0 ordinary, 1 exploration of x, 2 another exploration
    if 0 not in lab_ or 1 not in lab_:
        continue
    S_ = [rnd() for _ in range(n_)]
    O_, Ex_, E_ = [l == 0 for l in lab_], [l == 1 for l in lab_], [l != 0 for l in lab_]
    rho_ = 1 - F(cnt(O_, n_), n_)
    lhs = savg(Ex_, S_, n_) - sum(S_, F(0)) / n_
    rhs = (1 - rho_) * (savg(Ex_, S_, n_) - savg(O_, S_, n_)) + rho_ * (savg(Ex_, S_, n_) - savg(E_, S_, n_))
    if lhs != rhs or savg(Ex_, S_, n_) - savg(E_, S_, n_) > 1:
        bads += 1
check("r65.sharper: the exploration average of x less the overall average is (1 - rho) times its excess over "
      "the ordinary average plus rho times its excess over the average of all explorations", bads == 0)

badl = 0
for i_ in range(1, 20):
    p_ = F(i_, 20)
    th_ = (p_ / 2) / (p_ / 2 + (1 - p_) / 2)
    overall_ = (p_ / 2) * 1 + (p_ / 2) * th_ + ((1 - p_) / 2) * 0 + ((1 - p_) / 2) * th_
    pooled_x_ = ((p_ / 2) * 1 + ((1 - p_) / 2) * 0) / (p_ / 2 + (1 - p_) / 2)
    if th_ != p_ or overall_ != p_ or pooled_x_ != th_ or odds(p_, 2, F(1, 2)) != th_:
        badl += 1
check("r65.label: in the random construction with two plans the odds are p, the mean score of x given that "
      "it is put forward is p, the expected score of an episode is p, and x scores 1 on its explorations",
      badl == 0 and (F(1, 10) / 2) / (F(1, 10) / 2 + F(9, 10) / 2) == F(1, 10))

badv = 0
for j_ in range(2, 12):
    size_, pk_ = 2 ** j_, F(2, 2 ** j_)
    if not (0 < pk_ < 1) or size_ * pk_ / 2 != 1:
        badv += 1
check("r65.vanish: with exploration probability 2^(1-j) on the block [2^j, 2^(j+1)), j >= 2, each block has "
      "one expected exploration of each of two plans", badv == 0)

badu = 0
for i_ in range(0, 21):
    eta_ = F(i_, 20)
    law_ = {1: eta_, 0: 1 - eta_}                          # the next record completes the event or not
    drift_ = sum(pr_ * o_ for o_, pr_ in law_.items()) - 0  # U the indicator, 0 at the start
    charge_, budget_ = F(0), F(0)
    under_ = max(drift_ - charge_, 0)
    if under_ != law_[1] or 0 + budget_ + under_ != law_[1] or (eta_ > 0) != (drift_ > charge_):
        badu += 1
check("r65.undercharge: one transition with event probability eta, the indicator as potential and charge 0: "
      "the expected undercharging is eta and the bound U + budget + eta is the event's probability",
      badu == 0)

bade2 = 0
for n_ in range(1, 9):
    places_ = range(n_ + 1)                                # the unclean occasion's place; the use is place n
    joint_ = F(sum(1 for u_ in places_ if u_ == n_), n_ + 1)
    clean_prec_ = F(sum(1 for u_ in places_ if u_ >= n_), n_ + 1)
    if joint_ != F(1, n_ + 1) or joint_ / clean_prec_ != 1:
        bade2 += 1
check("r65.exante: with exactly one unclean occasion among n precedents and one use, the joint chance of clean "
      "precedents and an unclean use is 1/(n + 1), and given clean precedents the use is unclean with "
      "probability 1", bade2 == 0)

badq = 0
for _ in range(200):
    h_, r_ = rnd(), rnd()                                  # reach probability; original completion after it
    orig_, mod_ = h_ * r_, h_                              # the event only through the departure; q = 1
    if mod_ - orig_ != h_ * (1 - r_) or mod_ < h_:
        badq += 1
check("r65.difference: with q = 1 the modified environment's probability less the original's is the "
      "probability of reaching the surgery without the event, zero when the original completes the event "
      "after the departure with probability 1", badq == 0 and F(1, 2) * 1 - F(1, 2) * 1 == 0)


# ---- r66: the corrections after outside review 66 ----

badr = 0
for k_ in range(200):
    P_ = 1 - F(1, k_ + 2)                                   # his underlying price; the truth is 1
    if (1 * P_).__floor__() != 0:                           # mesh 1, rounded down: the published number
        badr += 1
for _ in range(300):
    P_, z_, M_ = rnd(), F(rng.randrange(2)), rng.randrange(1, 40)
    q_ = F((M_ * P_).__floor__(), M_)
    if abs(q_ - P_) > F(1, M_) or (q_ - z_) ** 2 > 2 * (P_ - z_) ** 2 + 2 * F(1, M_ * M_):
        badr += 1
check("r66.rounding: with truth 1, underlying price 1 - 1/(k + 2) and mesh 1 every published number is 0; "
      "and (q - z)^2 <= 2 (P - z)^2 + 2 / M^2 for q = floor(M P) / M", badr == 0)

LA_, LR_, hs_, h0_ = F(1, 4), F(0), F(1, 4), F(1)           # losses on the two samples; constant forecasts
check("r66.orientation: with losses 1/4 and 0 on the two samples and forecasts 1/4 of silence and 1 of the "
      "reference plan, both residuals L - forecast are at most 0, balance holds, the forecast difference is "
      "-3/4 and the charge is 0",
      LA_ - hs_ <= 0 and LR_ - h0_ <= 0 and h0_ - h0_ == 0 and hs_ - h0_ == F(-3, 4)
      and max(hs_ - h0_, 0) == 0 and not (h0_ - LR_ <= 0))


def mean(xs):
    return sum(xs, F(0)) / len(xs)


badc = 0
for _ in range(200):
    nA_, nR_ = rng.randrange(1, 9), rng.randrange(1, 9)
    LA = [rnd() for _ in range(nA_)]
    HS = [rnd() for _ in range(nA_)]
    H0A = [rnd() for _ in range(nA_)]
    LR = [rnd() for _ in range(nR_)]
    H0R = [rnd() for _ in range(nR_)]
    D_ = mean(LA) - mean(LR)
    e_s = mean([l - h for l, h in zip(LA, HS)])             # L - forecast of the executed plan, on A
    e_0 = mean([h - l for l, h in zip(LR, H0R)])            # reference forecast - L, on R
    b_ = mean(H0A) - mean(H0R)
    diff_ = mean([h - g for h, g in zip(HS, H0A)])
    c_ = mean([max(h - g, 0) for h, g in zip(HS, H0A)])
    if D_ != diff_ + e_s + e_0 + b_ or D_ - c_ > e_s + e_0 + b_:
        badc += 1
check("r66.charge-control: sampled worsening is the average forecast difference on the first sample plus the "
      "three residuals, and less the average charge it is at most their sum", badc == 0)

alt_ = [F(0) if k_ % 2 == 0 else F(1, 2) for k_ in range(400)]  # forecasts of silence; the reference forecast is 0
bada = 0 if (mean(alt_) == F(1, 4) and sum(1 for c in alt_ if c <= 0) * 2 == len(alt_)) else 1
for _ in range(200):
    cs_ = [rnd() for _ in range(rng.randrange(1, 12))]
    if F(sum(1 for c in cs_ if c > 0), len(cs_)) < mean(cs_):
        bada += 1
check("r66.aggregate: forecasts of silence alternating 0 and 1/2 against a reference forecast 0 have average "
      "charge 1/4 and charge 0 on half the occasions; and for charges at most 1 the share of positive "
      "charges is at least the average charge", bada == 0)

badv = 0
for i_ in range(0, 101):
    p_ = F(i_, 100)
    for z_ in (F(0), F(1)):
        V_ = 1 - (2 * p_ - 1) ** 2
        up_, dn_ = max(z_ - p_, 0) * (z_ - p_), -max(p_ - z_, 0) * (z_ - p_)
        if V_ != 4 * p_ * (1 - p_) or not (0 <= V_ <= 4 * abs(p_ - z_)):
            badv += 1
        if up_ < 0 or dn_ < 0 or up_ + dn_ != (z_ - p_) ** 2:
            badv += 1
    zq_ = F(1) if p_ <= F(1, 2) else F(0)                   # the question "his published number is at most 1/2"
    if abs(p_ - zq_) < F(1, 2):
        badv += 1
check("r66.evaluation-known-answer-selfref: 0 <= 4 p (1 - p) <= 4 |p - z| for a binary z; the two gated gains "
      "against the answer itself are non-negative and sum to (z - p)^2; and a number q is at distance at "
      "least 1/2 from the truth value of 'q is at most 1/2'", badv == 0)

# ---- r67: the corrections after outside review 67 ----

zs_ = [F(k_ % 2) for k_ in range(400)]                      # outcomes alternate; her price is 1/2 throughout
gain_ = mean([(2 * z - 1) * (z - F(1, 2)) for z in zs_])
orth_ = mean([(F(1, 2) - F(1, 2)) * (z - F(1, 2)) for z in zs_])
gates_ = max(F(1, 2) - F(1, 2), 0)
check("r67.stake: with her price 1/2 and outcomes alternating, the stake 2 z - 1 gains 1/2 per silent episode "
      "while the stake p - 1/2 and the gates towards 1/2 are zero",
      gain_ == F(1, 2) and orth_ == 0 and gates_ == 0)

badt = 0
for _ in range(400):
    lam_ = 1 + rnd() + F(1, 100)
    delta_, eps_ = rnd(), rnd()
    N_ = rng.randrange(0, 4)
    V_ = 1 - rnd() * (1 + delta_)                           # in [-delta, 1]
    S_ = V_ - lam_ * N_
    g0_ = -delta_ + rnd() * (1 + delta_)                    # his estimate of the reference plan, at least -delta
    ga_ = g0_ - eps_ + rnd()                                # within the tolerance of it or above
    tau_ = (1 - g0_) / lam_
    if N_ - tau_ > (eps_ + ga_ - S_) / lam_ or tau_ > (1 + delta_) / lam_:
        badt += 1
check("r67.authority: N - tau <= (eps + g(a) - S) / lambda when lambda N = V - S, V <= 1 and "
      "g(a) >= g(0) - eps; and tau <= (1 + delta) / lambda when g(0) >= -delta", badt == 0)

print("ALL PASS" if ok else "SOME FAILED")
sys.exit(0 if ok else 1)
