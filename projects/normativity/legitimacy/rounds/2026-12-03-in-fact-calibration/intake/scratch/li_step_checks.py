from fractions import Fraction as F
import random

ok = True
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("ok   " if cond else "FAIL ") + name)

# 1. Loss-change form equals the distance-to-his-estimate form when her beliefs are not
#    random: E[(x-X)^2 - (p-X)^2] = (x-h)^2 - (p-h)^2 with h = E X, X in {0,1}.
random.seed(1)
good = True
for _ in range(2000):
    h, x, p = (F(random.randint(0, 20), 20) for _ in range(3))
    lhs = h * ((x - 1) ** 2 - (p - 1) ** 2) + (1 - h) * (x ** 2 - p ** 2)
    good = good and lhs == (x - h) ** 2 - (p - h) ** 2
check("1 loss-change form = estimate-distance form for non-random beliefs", good)

# 2. They differ when her after-belief tracks the outcome beyond his estimate:
#    the act lets her learn X; h = 1/2; reference belief 1/2.
h = F(1, 2)
dist_form = (h * (1 - h) ** 2 + (1 - h) * (0 - h) ** 2) - (F(1, 2) - h) ** 2      # E(x-h)^2 - (p-h)^2, x = X
loss_form = 0 - (h * (F(1, 2) - 1) ** 2 + (1 - h) * F(1, 2) ** 2)                 # E(x-X)^2 - E(p-X)^2
check("2 she learns the outcome: distance form charges +1/4, loss form credits -1/4",
      dist_form == F(1, 4) and loss_form == F(-1, 4))

# 3. Rating terms in difference form: (r_a-U)^2-(r_d-U)^2 = (r_a-r_d)(r_a+r_d-2U): linear in U,
#    so its expectation does not depend on the spread of U (review 35's third attack).
good = True
for _ in range(2000):
    ra, rd, u = (F(random.randint(-20, 40), 10) for _ in range(3))
    s = F(random.randint(0, 30), 10)
    e_spread = F(1, 2) * (((ra - (u + s)) ** 2 - (rd - (u + s)) ** 2) + ((ra - (u - s)) ** 2 - (rd - (u - s)) ** 2))
    good = good and e_spread == (ra - u) ** 2 - (rd - u) ** 2
check("3 expected rating-loss change is independent of the spread of realised worth", good)

# 4. Soft selection s(e) = clamp(e/delta, 0, 1): 0 <= e_+ - s(e) e <= delta/4 and (1 - s(e)) e <= delta/4.
good = True
for _ in range(4000):
    d = F(random.randint(1, 50), 100)
    e = F(random.randint(-200, 200), 100)
    s = min(F(1), max(F(0), e / d))
    good = good and 0 <= max(e, 0) - s * e <= d / 4 and (1 - s) * e <= d / 4
check("4 soft-selection bounds", good)

# 5. A sharp threshold on his own price can fail for a forecaster that passes every
#    continuous test: outcomes D_k alternate +c, -c with prices e_k = +eps, -eps (eps -> 0 slowly
#    is the limiting case; here the residual is exact at fixed eps).
#    Weighted by 1[e>0]: average of D is c/2, average of e_+ is eps/2: gap (c - eps)/2.
#    Weighted by a Lipschitz function g of the price with constant L: |avg g(e)(e-D)| over a
#    period = |g(eps)(eps-c) + g(-eps)(-eps+c)|/2 = |g(eps)-g(-eps)| (c-eps)/2 <= L eps (c-eps).
c, eps = F(1), F(1, 1000)
sharp_gap = (c - eps) / 2
lip = lambda g: abs(g(eps) * (eps - c) + g(-eps) * (-eps + c)) / 2
soft = lambda dl: (lambda e: min(F(1), max(F(0), e / dl)))
check("5 sharp threshold leaves a gap near c/2; a soft one with delta = 1/10 leaves < 1/100",
      sharp_gap > F(49, 100) and lip(soft(F(1, 10))) < F(1, 100))

# 6. The main inequality is pure algebra given unbiasedness with weight u:
#    avg u D = avg u e + err  =>  avg u D <= avg u e_+ + err.  And pointwise W_k <= Vhat_k / rho.
good = True
for _ in range(500):
    n = 40
    u = [F(random.randint(0, 10), 10) for _ in range(n)]
    e = [F(random.randint(-10, 10), 10) for _ in range(n)]
    D = [ek + F(random.randint(-10, 10), 10) for ek in e]
    err = sum(uk * (Dk - ek) for uk, Dk, ek in zip(u, D, e)) / n
    good = good and sum(uk * Dk for uk, Dk in zip(u, D)) / n <= sum(uk * max(ek, 0) for uk, ek in zip(u, e)) / n + err
check("6 class-weighted realised change <= class-weighted charge + calibration error", good)

# 7. A limit of the statement: a mean-zero gamble on her belief has e = 0 and is never charged.
#    Reference belief 1/2, truth probability 1/2; act sends her to 1 or 0 with equal chance,
#    independently of the outcome: expected loss rises from 1/4 to 1/2, so e = +1/4: charged.
#    If instead the act sends her to the truth half the time and to the falsehood half the time
#    the same computation holds; a gamble with e = 0 needs her expected loss unchanged, e.g.
#    to 1 w.p. 1/4 and stay otherwise against h = 0 versus ... (review 37's cancellation).
e_gamble = F(1, 2) * F(1, 2) * ((1 - 1) ** 2 + (1 - 0) ** 2) + F(1, 2) * F(1, 2) * ((0 - 1) ** 2 + 0) - F(1, 4)
check("7 an independent coin-flip of her belief is charged 1/4 under the loss form", e_gamble == F(1, 4))

print("ALL OK" if ok else "SOME FAILED")
