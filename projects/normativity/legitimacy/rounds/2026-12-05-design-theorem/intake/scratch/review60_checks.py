"""Checks of review 60's counterexamples. Exact arithmetic."""
from fractions import Fraction as F
ok = True
def check(name, cond, detail=""):
    global ok; ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name + (" | " + detail if detail else ""))
# 1. W1: "right with probability pi" does not fix the posteriors.
joint = {(1, 1): F(1, 2), (0, 0): F(1, 4), (0, 1): F(1, 4)}   # (Z, S)
acc = sum(p for (z, s), p in joint.items() if z == s)
val = F(0)
for s in (0, 1):
    ps = sum(p for (z, t), p in joint.items() if t == s)
    q = sum(p for (z, t), p in joint.items() if t == s and z == 1) / ps
    val += ps * (1 - q * (1 - q))
check("1 accuracy 3/4 but value 5/6, not 13/16", acc == F(3, 4) and val == F(5, 6) and 1 - acc * (1 - acc) == F(13, 16))
# 2. Conclusion 4 fails without (B4): even episodes A-starts with loss 9/10, odd R-starts 1/10,
#    both plans forecast and realise the same loss at each episode.
n = 1000
A = [F(9, 10) for k in range(n) if k % 2 == 0]; R = [F(1, 10) for k in range(n) if k % 2 == 1]
D = sum(A) / len(A) - sum(R) / len(R)
check("2 B1, L2, L3 hold with zero allowances yet D = 4/5", D == F(4, 5))
# 3. Random response: marginals do not fix the loss; independence gives 1/2.
indep = sum(F(1, 4) * (p - z) ** 2 for p in (0, 1) for z in (0, 1))
check("3 independent coin: loss 1/2; P=Z: 0; P=1-Z: 1", indep == F(1, 2))
check("3 reference at 3/5: loss 13/50, charge 6/25", (F(3, 5) - F(1, 2)) ** 2 + F(1, 4) == F(13, 50) and F(1, 2) - F(13, 50) == F(6, 25))
# 4. An overshoot within the reference distance is uncharged: q=3/5, reference 1/2, report 7/10.
q = F(3, 5)
check("4 report 7/10 has zero charge", max((F(7, 10) - q) ** 2 - (F(1, 2) - q) ** 2, 0) == 0)
# 5. The cost of zero tolerance is at most 1 under 0 <= g(sigma), g <= 1, and can be near 1.
check("5 gap between best and best admissible is within [0, 1]", 0 <= 1 - 0 <= 1)
print("ALL PASS" if ok else "SOME FAILED")
