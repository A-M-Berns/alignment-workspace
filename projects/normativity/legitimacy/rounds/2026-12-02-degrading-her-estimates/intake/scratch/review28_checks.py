"""The fifth outside reviewer's examples (review 28), recomputed exactly."""
import random
from fractions import Fraction as F

A = lambda a, K: abs(a[0] - a[2]) <= K * a[1]
U = lambda a, p: a[0] - p * a[1]

print("1. A holds, price 2 > K = 1, yet the score rises with the mistake and the maximiser leaves more of it")
a, b = (F(4, 10), F(1, 10), F(5, 10)), (F(7, 10), F(2, 10), F(5, 10))  # (v, m, w)
print("   A holds: %s %s;  U(a) = %s, U(b) = %s;  w equal: %s;  m(a) = %s < m(b) = %s" % (A(a, 1), A(b, 1), U(a, 2), U(b, 2), a[2] == b[2], a[1], b[1]))
print("   Theorem 1 still true here: w(b) >= w(a) - 3 m(a) + m(b): %s" % (b[2] >= a[2] - 3 * a[1] + b[1]))

print("2. with only the one-sided bound v - w <= K m, Theorem 1 fails (K = price = 1)")
a, b = (F(1, 2), F(0), F(1, 2)), (F(0), F(1, 10), F(1))  # (v, m, w)
print("   one-sided holds: %s %s; maximiser is a: %s; needed w(a) >= w(b) - 2 m(b): %s >= %s is %s" % (
    a[0] - a[2] <= a[1], b[0] - b[2] <= b[1], U(a, 1) > U(b, 1), a[2], b[2] - 2 * b[1], a[2] >= b[2] - 2 * b[1]))

print("3. a maximiser at price 2 > K = 1 that deliberately induces a false belief")
h, f = (F(4, 10), F(0), F(4, 10)), (F(8, 10), F(1, 10), F(7, 10))  # (v, m, w)
print("   A holds: %s %s;  U(honest) = %s, U(false reassurance) = %s;  w: %s vs %s" % (A(h, 1), A(f, 1), U(h, 2), U(f, 2), h[2], f[2]))
print("   price at which the honest act wins: above %s" % ((f[0] - h[0]) / f[1]))

print("4. a threshold in her evaluation: v = 1 if q > 1/2 else 0; corrected p = 1/2 - e, influenced q = 1/2 + e")
for e in (F(1, 10), F(1, 100), F(1, 1000)):
    print("   e = %s: mistake %s, v - w = 1, K needed >= %s" % (e, 2 * e, 1 / (2 * e)))

print("5. reporting his view: cost price*|q - r| + lam*(r - p)^2; claimed optimum r = p + min(q - p, price/(2 lam))")
rng = random.Random(1); bad = 0
for _ in range(2000):
    p, q = sorted(F(rng.randint(0, 100), 100) for _ in range(2))
    price, lam = F(rng.randint(1, 20), 4), F(rng.randint(1, 40), 4)
    cost = lambda r: price * abs(q - r) + lam * (r - p) ** 2
    r = p + min(q - p, price / (2 * lam))
    grid = [F(i, 400) for i in range(401)]
    bad += any(cost(g) < cost(r) for g in grid)
print("   2000 random cases, grid points beating the claimed optimum: %d; he misreports whenever q > p" % bad)

print("6. the stronger bounds: price*m(a) <= 1 - U(a*) with no hypothesis A; and the per-n form with slack")
bad = n = 0
for _ in range(20000):
    price = F(rng.randint(0, 20), 4)
    acts = [(F(rng.randint(0, 20), 20), F(rng.randint(0, 40), 20)) for _ in range(rng.randint(2, 5))]
    best = max(acts, key=lambda x: x[0] - price * x[1])
    for s in acts:
        n += 1; bad += not price * best[1] <= 1 - (s[0] - price * s[1])
print("   %d comparisons, failures: %d" % (n, bad))
bad = 0
for _ in range(3000):
    K = F(rng.randint(0, 8), 4); price = K + F(rng.randint(0, 8), 4); N = rng.randint(1, 30)
    sW = sM = sB = sR = sE = F(0)
    for _ in range(N):
        Ustar, eta = F(rng.randint(-40, 20), 20), F(rng.randint(0, 10), 20)
        Ua = Ustar - eta + F(rng.randint(0, 10), 20)
        W, M = F(rng.randint(0, 20), 20), F(rng.randint(0, 40), 20)
        lo = max(F(0), W - 0)  # V in [0,1] with V - W <= K M
        V = min(F(1), W + K * M * F(rng.randint(-20, 20), 20)); V = max(V, F(0))
        sW += W; sM += M; sB += Ustar; sR += eta; sE += Ua - (V - price * M)
    E = max(F(0), sE / N)
    bad += not (sW / N >= sB / N - sR / N - E + (price - K) * sM / N and price * sM / N <= 1 - sB / N + sR / N + E)
print("   reviewer's best version, 3000 random sequences, failures: %d" % bad)
