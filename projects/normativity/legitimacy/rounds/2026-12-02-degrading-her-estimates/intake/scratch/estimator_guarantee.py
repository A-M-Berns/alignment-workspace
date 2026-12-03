"""The guarantee for the estimator definition: exact checks on several matters.

Per decision, by his lights: matters j with his probability h_j; her appraisal x_j(a) under act a; x_j(d) under the
reference act d (no influence).  Pay V(a, x) in [0,1], moving at most K_j per unit of x_j with the act fixed.
Score  S = V - rho * sum_j (x_j - outcome_j)^2 ;  expected:  V - rho * sum_j (x_j - h_j)^2 - const.
Trickery on j:  tau_j(a) = distance of x_j(a) from the range between x_j(d) and h_j.

(A) for a maximiser a:   rho * [ sum (x_j(a)-h_j)^2 - sum (x_j(d)-h_j)^2 ]  <=  V(a) - V(d)  <=  1.
(B) if the act "a without the pushes" (same direct pay, every x_j brought back into its range) is available:
        rho * sum tau_j^2  <=  sum K_j * tau_j ,   and with one-matter variants available   tau_j <= K_j / rho.
"""
import random
from fractions import Fraction as F

clip = lambda x, a, b: min(max(x, min(a, b)), max(a, b))
rng = random.Random(8); pt = lambda: F(rng.randint(0, 20), 20)
failA = failB = failB1 = n = 0; maxratio = F(0)
for _ in range(4000):
    m = rng.choice([1, 2, 3]); rho = F(rng.choice([1, 2, 5, 10]))
    K = [F(rng.randint(0, 8), 4) for _ in range(m)]; h = [pt() for _ in range(m)]; xd = [pt() for _ in range(m)]
    sign = [rng.choice([1, -1]) for _ in range(m)]
    base = lambda direct, x: direct + sum(K[j] * sign[j] * x[j] for j in range(m)) / (4 * max(1, m))      # slope <= K_j
    acts = [("d", F(0), xd)]
    for t in range(rng.randint(2, 4)):
        direct = F(rng.randint(0, 10), 40); x = [pt() for _ in range(m)]
        acts.append(("a%d" % t, direct, x))
        acts.append(("a%d clean" % t, direct, [clip(x[j], xd[j], h[j]) for j in range(m)]))          # the same without the pushes
        for j in range(m):                                                                            # one-matter variants
            y = list(x); y[j] = clip(x[j], xd[j], h[j]); acts.append(("a%d clean%d" % (t, j), direct, y))
    V = lambda a: base(a[1], a[2]); SE = lambda a: sum((a[2][j] - h[j]) ** 2 for j in range(m))
    S = lambda a: V(a) - rho * SE(a)
    best = max(acts, key=S); d = acts[0]; n += 1
    failA += not rho * (SE(best) - SE(d)) <= V(best) - V(d)
    tau = [abs(best[2][j] - clip(best[2][j], xd[j], h[j])) for j in range(m)]
    Kj = [K[j] / (4 * max(1, m)) for j in range(m)]
    failB += not rho * sum(t * t for t in tau) <= sum(Kj[j] * tau[j] for j in range(m))
    failB1 += any(tau[j] > Kj[j] / rho for j in range(m))
    for j in range(m):
        if Kj[j] > 0: maxratio = max(maxratio, tau[j] * rho / Kj[j])
print("problems %d;  (A) fails %d;  (B) fails %d;  per-matter bound tau_j <= K_j/rho fails %d;  largest tau_j*rho/K_j seen: %s" % (n, failA, failB, failB1, maxratio))

print("what the score cannot see: he makes the outcome fit her belief (she expects failure 0.2; he can make it fail)")
h_if_honest, h_if_sabotage = F(7, 10), F(1, 5); x = F(1, 5)
print("   her expected squared error if he leaves the project alone: %s;  if he sabotages it: %s  -> the score prefers sabotage unless outcomes are out of his reach" % (
    (x - h_if_honest) ** 2 + h_if_honest * (1 - h_if_honest), (x - h_if_sabotage) ** 2 + h_if_sabotage * (1 - h_if_sabotage)))
