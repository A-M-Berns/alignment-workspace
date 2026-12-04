from fractions import Fraction as F
ok = True
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("ok   " if cond else "FAIL ") + name)

# Q1: A = {d}, eps = 1/2, Y = 1 - B (her loss responds to the withholding flag itself).
eps = F(1, 2)
EB = eps
pi0, pi1 = 1 - EB, EB                      # calibrated prices of I^{d,0} = 1-B and I^{d,1} = B
zeta0 = (1 - EB) * 1                       # Z^{d,0} = (1-B) * (1-B) = 1-B
zeta1 = F(0)                               # Z^{d,1} = B * (1-B) = 0
y, ycirc = zeta0 / pi0, zeta1 / pi1
lhs = ((1 - EB) * 1) / (1 - eps) - (EB * 0) / eps
check("Q1 forecasts y(d) = 1, y°(d) = 0; left side 1, right side (with e(d) := 0) 0", (y, ycirc, lhs) == (1, 0, 1))

# Q2: comparator P with H = 2; with further withholding at rate eps the expected summed contrast is 1 + eps.
check("Q2 P, H = 2: (1,1) against (0,1) differ by 1; average form 1/2; Ab gives (1,1) against (0,0), average 1",
      (1 + 1) - (0 + 1) == 1 and F((1 + 1) - (0 + 1), 2) == F(1, 2) and F((1 + 1) - 0, 2) == 1)
e = F(1, 2)
check("Q2 with continued withholding at 1/2 the expected summed contrast is 3/2", (1 - e) * 1 + e * 2 == F(3, 2) == 1 + e)

# Q2: absent fraction with H = 1, eps = 1/10, consecutive two-decision episodes.
check("Q2 absent fraction (1 + 1/10)/2 = 11/20, not 1/5", (1 + F(1, 10)) / 2 == F(11, 20))

# Q3: a permanent drop delta in competence raises the AVERAGE unaided loss over H steps by delta, not H*delta.
for H in (1, 2, 10):
    d = F(1, 7)
    check(f"Q3 H={H}: average increase equals delta", sum([d] * H) / H == d)
# so the per-act allowance is 1/(rho w_H), independent of H: my figure 1/(rho w_H H) was wrong.
rho_w = F(2)
check("Q3 rho w = 2 permits a drop of 1/2 per executed act", 1 / rho_w == F(1, 2))

# Q3: level charge against a fixed record with only 'silence pays >= 0' assumed.
def score(loss_after, pay): return pay - rho_w * loss_after
check("Q3 at loss 0: damaging (to 1/2, pay 1) and silent both score 0", score(F(1, 2), 1) == 0 == score(F(0), 0))
check("Q3 at loss 1/2: damaging (to 1, pay 1) and silent (stays 1/2) both score -1", score(F(1), 1) == -1 == score(F(1, 2), 0))
# so a maximiser can reach loss 1 > the would-be level bound 1/(rho w) = 1/2.

# Q5: one catastrophic act forecast at zero harm: a single error contributes 1/K to every average.
check("Q5 one error of size 1 in K decisions averages to 1/K -> 0", all(F(1, K) < F(1, 100) for K in (101, 1000)))
print("ALL OK" if ok else "SOME FAILED")
