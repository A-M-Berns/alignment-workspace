from fractions import Fraction as F
ok = True
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("ok   " if cond else "FAIL ") + name)

# Q2: selection bias. Two equally frequent states, two acts, equal pay.
states = [dict(e=dict(a=F(-1, 10), b=F(1, 10)), D=dict(a=F(1), b=F(-1))),
          dict(e=dict(a=F(1, 10), b=F(-1, 10)), D=dict(a=F(-1), b=F(1)))]
for act in "ab":
    check(f"Q2 act {act}: unconditional mean forecast error is 0",
          sum(s["e"][act] - s["D"][act] for s in states) == 0)
rho_w = F(1)
chosen = [max("ab", key=lambda x: 1 - rho_w * max(s["e"][x], 0)) for s in states]
check("Q2 the maximiser takes the act forecast at -1/10 in each state and her loss rises by 1 each time",
      all(s["e"][c] == F(-1, 10) and s["D"][c] == 1 for s, c in zip(states, chosen)))

# Q3: the sharp selection. Per decision: (e, D) = (0, 1) or (eps, -1), equal chance.
for eps in (F(1, 10), F(1, 1000)):
    mean_resid = (F(1, 2) * (0 - 1) + F(1, 2) * (eps + 1))
    sharp = F(1, 2) * 1 + F(1, 2) * 0
    check(f"Q3 eps={eps}: mean of e-D is eps/2 and the sharply selected mean of D is 1/2",
          mean_resid == eps / 2 and sharp == F(1, 2))
# a test Lipschitz in the forecast with constant L changes its weight by at most L*eps between the branches:
L, eps = F(10), F(1, 1000)
g0, g1 = F(1, 2), F(1, 2) + L * eps
check("Q3 a Lipschitz test's weighted mean residual is O(L eps)",
      abs(F(1, 2) * g0 * (0 - 1) + F(1, 2) * g1 * (eps + 1)) <= L * eps + eps)

# Q4: rating formula when her after-rating tracks worth. U fair 0/1, r0 = 1/2, r = U.
true_change = sum(F(1, 2) * ((U - U) ** 2 - (F(1, 2) - U) ** 2) for U in (0, 1))
u = F(1, 2)
displayed = sum(F(1, 2) * ((U - F(1, 2)) * (U + F(1, 2) - 2 * u)) for U in (0, 1))
check("Q4 true forecast change -1/4; the displayed expression with u = 1/2 gives +1/4",
      true_change == F(-1, 4) and displayed == F(1, 4))
# covariance identity for a fact with random after-belief x = X, h = 1/2, p0 = 1/2
h = F(1, 2)
E_dist = sum(F(1, 2) * (X - h) ** 2 for X in (0, 1)); cov = sum(F(1, 2) * (X - h) * (X - h) for X in (0, 1))
check("Q4 E[D] = E(x-h)^2 - (p0-h)^2 - 2 Cov(x, X)", E_dist - 0 - 2 * cov == F(-1, 4))

# Q4: cancellation inside one quantity. X = 1, p0 = 1/2, x = 1 w.p. 3/4, 0 w.p. 1/4.
Ds = [(F(3, 4), (1 - 1) ** 2 - F(1, 4)), (F(1, 4), (0 - 1) ** 2 - F(1, 4))]
check("Q4 D = -1/4 or 3/4, E[D] = 0, E[D_+] = 3/16",
      [d for _, d in Ds] == [F(-1, 4), F(3, 4)] and sum(p * d for p, d in Ds) == 0
      and sum(p * max(d, 0) for p, d in Ds) == F(3, 16))

# Q5: harm bought with pay. w = 1/(2 rho), D = e = 1, V = 1.
for rho in (F(1, 2), F(1), F(100)):
    w = 1 / (2 * rho)
    check(f"Q5 rho={rho}: score of the harmful act is 1/2 > 0; Claim 3's bound 1/(rho w) = 2 >= 1 holds",
          1 - rho * w * 1 == F(1, 2) and 1 / (rho * w) == 2)

# Q6: the 'did not worsen' sentence. delta = 1, e = D = 1/2.
delta, e, D = F(1), F(1, 2), F(1, 2)
s = min(F(1), max(F(0), e / delta))
check("Q6 soft-weighted contribution 1/4 = delta/4; average within the soft selection 1/2",
      (1 - s) * D == delta / 4 and (1 - s) * D / (1 - s) == F(1, 2))
print("ALL OK" if ok else "SOME FAILED")
