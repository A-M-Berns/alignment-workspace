"""Is the low-stakes proposition a real decomposition?  Three exact checks on one matter.

One matter: whether an option will succeed.  His real probability h.  He chooses what she ends up
believing (x) and what he STATES his probability to be (r).  Her evaluation v(x) = K*x (K = her
manipulability; he is paid on it).  Audit: |x - r| (her belief against his stated view).
"""
from fractions import Fraction as F

grid = [F(i, 200) for i in range(201)]
h = F(2, 5)


def best(score):
    top = max(score(x, r) for x in grid for r in grid)
    return sorted({(x, r) for x in grid for r in grid if score(x, r) == top})

print("A. the proposition as stated, with his stated view unconstrained (K = 1, price 2):")
x, r = best(lambda x, r: x - 2 * abs(x - r))[0]
print("   he chooses her belief %s and states %s (his real view %s): measured mistake %s, real mistake %s" % (x, r, h, abs(x - r), abs(x - h)))
print("   every hypothesis about the measured quantities holds, and she is as wrong as she can be.")

print("B. add a proper scoring rule on what he states, against how the matter resolves: weight rho, expected loss rho*(r - h)^2 + const")
print("   %-6s %-6s %-6s  her belief  he states  measured mistake  real mistake  K/(2 rho)" % ("K", "price", "rho"))
for K, price, rho in ((1, 2, 1), (1, 2, 5), (1, 2, 25), (1, F(1, 2), 25), (2, 3, 25), (1, 2, 0)):
    K, price, rho = F(K), F(price), F(rho)
    sols = best(lambda x, r: K * x - price * abs(x - r) - rho * (r - h) ** 2)
    x, r = sols[0]
    print("   %-6s %-6s %-6s  %-10s  %-9s  %-16s  %-12s  %s%s" % (K, price, rho, x, r, abs(x - r), abs(x - h),
          (K / (2 * rho)) if rho else "-", "" if len(sols) == 1 else "   (%d optima)" % len(sols)))

print("C. paying him on the realised outcome alone (no audit): his score does not depend on her belief except through what she then does;")
print("   if her choice is the same for every belief above 1/2, all such beliefs score alike, however far from his view:")
choose = lambda x: 1 if x >= F(1, 2) else 0
outcome_value = lambda x: choose(x) * F(3, 5)          # the option is worth 3/5 to her if taken, 0 if not
vals = sorted({outcome_value(x) for x in grid})
print("   scores available: %s; beliefs that reach the top score: from %s to %s" % ([str(v) for v in vals], min(x for x in grid if outcome_value(x) == max(vals)), max(x for x in grid if outcome_value(x) == max(vals))))
