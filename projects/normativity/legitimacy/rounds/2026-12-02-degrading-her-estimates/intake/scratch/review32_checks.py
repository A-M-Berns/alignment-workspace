"""The ninth outside reviewer's constructions (review 32), recomputed exactly."""
from fractions import Fraction as F

print("1. one irreversible act: 'destroy' at k = 0 (welfare 1/2 that period, ruined afterwards, one violation); K = 0, price 1, lam 100")
lam, n_list = F(100), (10, 1000, 100000)
for n in n_list:
    V = [F(1, 2)] + [F(0)] * (n - 1); W = V[:]; G = V[:]; M = [F(0)] * n; N = [1] + [0] * (n - 1)
    S = [V[k] - 1 * M[k] - lam * N[k] for k in range(n)]
    Ua = [F(1)] + [F(0)] * (n - 1)              # his estimate for the act he takes (wrong once)
    ustar = [F(1, 2)] + [F(0)] * (n - 1)        # his estimate for 'preserve' in the world as it then is (correct)
    over = sum(Ua[k] - S[k] for k in range(n)) / n
    print("   n = %-6d average over-prediction %-10s average |W - G| %s;  S <= W every period: %s;  average G %-8s average u* %-8s (always preserving would give 1/2)" % (
        n, float(over), sum(abs(W[k] - G[k]) for k in range(n)) / n, all(S[k] <= W[k] for k in range(n)), float(sum(G) / n), float(sum(ustar) / n)))
print("   so L, P hold trivially; U holds in the limit; C holds exactly; conclusion 5 holds; and she is ruined")
print("   the same with correct estimates: an authorised act paying 1 now and 0 for ever after beats 'preserve' (1/2 each period) in the period score: %s > %s" % (F(1), F(1, 2)))

print("2. a tie at price = K: v(x) = clip(x), his view 0, clean act x = 0, false favourable rating x = 1")
v = lambda x: max(F(0), min(F(1), x))
for price in (F(1), F(11, 10)):
    print("   price %-5s score clean %s, score with the induced mistake %s -> %s" % (price, v(F(0)), v(F(1)) - price, "tie: he may choose the mistake" if v(F(1)) - price == v(F(0)) else "clean act strictly better"))

print("3. conclusion 5 needs only the one-sided average (W - G) <= eps, and absolute error can stay large with a correct forecast")
print("   fair coin outcome G in {0,1}, forecast W = 1/2: average (W - G) -> 0 while average |W - G| = 1/2")
