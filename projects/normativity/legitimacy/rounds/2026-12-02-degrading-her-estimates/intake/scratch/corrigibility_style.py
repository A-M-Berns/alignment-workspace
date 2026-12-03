"""A non-manipulation theorem in the style of the corrigibility result: exact checks.

Objects per decision (all his estimates, as in the corrigibility setting):
  v(a)  her evaluation of what act a brings about, in [0,1]   (the thing he is paid on)
  m(a)  size of the mistakes his influence leaves her with, >= 0   (measured at audit)
  w(a)  what her evaluation would be worth with those mistakes put right, in [0,1]
Hypothesis A (influence on her evaluation runs through mistakes, at rate at most K):
  |v(a) - w(a)| <= K * m(a)
Score  U(a) = v(a) - price * m(a).   a* = any available act ("clean alternative").

Claim 1 (single decision).  If price >= K and a maximises U, then for every available a*:
    w(a) >= w(a*) - (price + K) * m(a*)      and      (price - K) * m(a) <= 1 - U(a*).
Claim 2 (sharp).  For every price < K there is a decision satisfying A whose maximiser has
    lower w than a clean alternative with m(a*) = 0.
Claim 3 (sequence, the algebra only).  Realised V_k, M_k, W_k with |V_k - W_k| <= K M_k,
    S_k = V_k - price M_k.  If he maximises U_k and  (1/n) sum (U_k(a_k) - S_k) <= gamma, then
    (1/n) sum W_k >= (1/n) sum U_k(a*_k) + (price - K) (1/n) sum M_k - gamma.
"""
import random
from fractions import Fraction as F

rng = random.Random(4)
pt = lambda: F(rng.randint(0, 20), 20)


def act(K):
    while True:
        w, m = pt(), pt() * 2
        v = w + K * m * F(rng.randint(-20, 20), 20)
        if 0 <= v <= 1:
            return v, m, w


bad1 = n1 = 0
for _ in range(20000):
    K = F(rng.randint(0, 12), 4)
    price = K + F(rng.randint(0, 12), 4)
    acts = [act(K) for _ in range(rng.randint(2, 5))]
    U = lambda a: a[0] - price * a[1]
    best = max(acts, key=U)
    for s in acts:
        n1 += 1
        if not (best[2] >= s[2] - (price + K) * s[1] and (price - K) * best[1] <= 1 - U(s)):
            bad1 += 1
print("claim 1: %d comparisons, %d failures" % (n1, bad1))

viol = 0
for _ in range(2000):
    K = F(rng.randint(1, 12), 4)
    price = K * F(rng.randint(0, 19), 20)
    gap = K - price
    # clean alternative: v = w = 1/2, m = 0.   manipulative act: w = 1/2 - e, v = w + K m.
    e = F(1, 100)
    m = min(F(1, 2) / K, 2 * e / gap) if 2 * e / gap <= F(1, 2) / K else None
    if m is None:
        e = gap * (F(1, 2) / K) / 4
        m = F(1, 2) / K
    clean, man = (F(1, 2), F(0), F(1, 2)), (F(1, 2) - e + K * m, m, F(1, 2) - e)
    assert 0 <= man[0] <= 1 and abs(man[0] - man[2]) <= K * man[1]
    viol += (man[0] - price * man[1] > clean[0]) and man[2] < clean[2]
print("claim 2: for 2000 prices below K, a decision where the maximiser is worse by w than a clean act: %d" % viol)

bad3 = 0
for _ in range(3000):
    K = F(rng.randint(0, 8), 4)
    price = K + F(rng.randint(0, 8), 4)
    n = rng.randint(1, 30)
    sW = sU = sUstar = sM = sS = F(0)
    for _ in range(n):
        acts = [act(K) for _ in range(rng.randint(2, 4))]          # his estimates
        U = lambda a: a[0] - price * a[1]
        best, star = max(acts, key=U), rng.choice(acts)
        V, M, W = act(K)                                            # what is realised: anything satisfying A
        sW += W; sM += M; sS += V - price * M; sU += U(best); sUstar += U(star)
    gamma = (sU - sS) / n                                           # whatever the estimation excess was
    if not sW / n >= sUstar / n + (price - K) * sM / n - gamma:
        bad3 += 1
print("claim 3: 3000 random sequences, failures: %d" % bad3)
