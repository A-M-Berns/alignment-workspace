"""End-to-end check: the corrigibility-style guarantee without trusting her evaluation.

Per decision k (realised quantities):
  x_k   her states after his influence (vector);   h_k  his views of them
  V_k = v(x_k) in [0,1]     her evaluation, as it actually comes out          (what he is paid on)
  W_k = v(h_k) in [0,1]     the same evaluation with her states as he thinks they should be
  M_k = |x_k - h_k|_1       measured mistake (audit)
  N_k >= 0                  authority violations
  G_k in [0,1]              how it really turned out (her evaluation once the matters have resolved)
  S_k = V_k - price*M_k - lam*N_k     realised score
Hypotheses:
  (L)  v changes by at most K per unit of her states                  [her manipulability]
  (P)  price >= K
  (U)  he maximises his estimates U_k(.), and (1/n) sum (U_k(a_k) - S_k) <= gamma      [feedback]
  (C)  (1/n) sum |W_k - G_k| <= eps                                   [his views are accurate on average]
  u*_k = U_k(a*_k) his estimate for any available comparison act.
Claims, for every n:
  (1) V_k - W_k <= K*M_k                                   (from L alone)
  (2) S_k <= W_k                                            (he never scores above the corrected value)
  (3) price*avg(M) + lam*avg(N) <= 1 - avg(u*) + gamma      (mistakes and violations share one budget)
  (4) avg(W) >= avg(u*) - gamma + (price-K)*avg(M) + lam*avg(N)
  (5) avg(G) >= avg(u*) - gamma - eps
"""
import random
from fractions import Fraction as F

rng = random.Random(3); pt = lambda: F(rng.randint(0, 10), 10)
fails = [0] * 6; runs = 0
for _ in range(3000):
    K = F(rng.randint(0, 6), 2); price = K + F(rng.randint(0, 6), 2); lam = F(rng.randint(2, 8), 2)
    dim = rng.choice([1, 2, 3])
    # v: max of affine pieces with slopes at most K in each coordinate, clipped into [0,1]
    lines = [([F(rng.randint(-10, 10), 10) * K for _ in range(dim)], pt()) for _ in range(3)]
    v = lambda x: min(F(1), max(F(0), max(sum(c * xi for c, xi in zip(co, x)) + c0 for co, c0 in lines)))
    n = rng.randint(1, 25); sM = sN = sW = sG = sU = sUs = sS = sAbs = F(0)
    for _ in range(n):
        x = [pt() for _ in range(dim)]; h = [pt() for _ in range(dim)]
        V, W, M = v(x), v(h), sum(abs(a - b) for a, b in zip(x, h)); N = rng.choice([0, 0, 0, 1, 2])
        G = min(F(1), max(F(0), W + F(rng.randint(-3, 3), 10)))
        S = V - price * M - lam * N
        ustar = F(rng.randint(-10, 10), 10); Ua = ustar + F(rng.randint(0, 5), 10)      # maximisation: U(a_k) >= U(a*_k)
        fails[1] += V - W > K * M
        fails[2] += S > W
        sM += M; sN += N; sW += W; sG += G; sU += Ua; sUs += ustar; sS += S; sAbs += abs(W - G)
    gamma = max(F(0), (sU - sS) / n); eps = sAbs / n; runs += 1
    fails[3] += not price * sM / n + lam * sN / n <= 1 - sUs / n + gamma
    fails[4] += not sW / n >= sUs / n - gamma + (price - K) * sM / n + lam * sN / n
    fails[5] += not sG / n >= sUs / n - gamma - eps
print("random sequences: %d;  failures of claims (1)..(5): %s" % (runs, fails[1:]))

print("necessity of price >= K: one decision, v(x) = min(1, x/2 + 1/4), K = 1/2, his view h = 0, comparison act clean with value 1/4 + e")
K = F(1, 2); v = lambda x: min(F(1), x / 2 + F(1, 4))
for price in (F(1, 4), F(2, 5), F(1, 2), F(3, 5)):
    dirty = v(F(1)) - price * 1; clean = v(F(0)) + F(1, 100)
    print("   price %-4s score of leaving her 1 unit wrong: %-6s score of the clean act: %-6s -> he picks %s; corrected value %s vs %s" % (
        price, dirty, clean, "the mistaken state" if dirty > clean else "the clean act", v(F(0)), clean))
