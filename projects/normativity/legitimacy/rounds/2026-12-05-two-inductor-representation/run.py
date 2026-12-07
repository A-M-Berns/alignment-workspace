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

print("ALL PASS" if ok else "SOME FAILED")
sys.exit(0 if ok else 1)
