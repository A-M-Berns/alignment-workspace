"""Ironing two kinks from review 36: exact checks.

(1) A small credit for improvements.  S = V + kappa * I - rho * W, where I = total improvement, W = total worsening,
    0 <= kappa < rho.  Claim: for a maximiser, rho * W(a) <= V(a) - V(d) + kappa * I(a) <= 1 + kappa * E(d),
    where E(d) is her total error without him (he cannot improve by more than was wrong).
    kappa = 0 is the no-credit score; kappa = rho is the plain sum.
(2) Misstating his view, beliefs confined to [0,1].  One fact; before-belief p, after-belief p + D, his view h, he
    states h + t; charged rho * (measured worsening)_+ + sigma * t^2.  Claim: at his best t,
    true worsening - measured worsening <= 2 * rho * D^2 / sigma <= 2 * rho / sigma.
"""
import random
from fractions import Fraction as F

rng = random.Random(5); pt = lambda: F(rng.randint(0, 20), 20)
print("(1) credit rate kappa against charge rate rho = 100; 3000 random menus of acts over 6 quantities")
print("    kappa   bound broken   largest worsening chosen   honest-but-imperfect act chosen over silence (fixes 1, spoils eps^2)")
for kappa in (F(0), F(1, 10), F(1), F(10), F(100)):
    rho = F(100); broken = 0; biggest = F(0)
    r2 = random.Random(5); p2 = lambda: F(r2.randint(0, 20), 20)
    for _ in range(3000):
        qd = [p2() for _ in range(6)]; acts = [(F(0), qd)]
        for _ in range(5):
            q = [qd[i] if r2.random() < 0.4 else p2() for i in range(6)]
            acts.append((F(r2.randint(0, 20), 20), q))
        W = lambda a: sum(max(F(0), u - v) for u, v in zip(a[1], qd)); I = lambda a: sum(max(F(0), v - u) for u, v in zip(a[1], qd))
        b = max(acts, key=lambda a: a[0] + kappa * I(a) - rho * W(a))
        broken += not rho * W(b) <= b[0] + kappa * I(b) <= 1 + kappa * sum(qd)
        biggest = max(biggest, W(b))
    told = []
    for eps in (F(1, 100), F(1, 10), F(1, 2)):
        told.append("eps=%s: %s" % (eps, "tells" if kappa * 1 - rho * eps * eps > 0 else "silent"))
    print("    %-7s %-14d %-26s %s" % (kappa, broken, round(float(biggest), 4), "; ".join(told)))

print("(2) misstatement with beliefs in [0,1]: grid search for his best statement")
worst = F(-9); n = 0; grid = [F(i, 400) for i in range(-400, 401)]
for _ in range(600):
    rho = F(rng.choice([5, 20, 100])); sigma = rho * rng.choice([1, 4, 20, 100])
    h, p, x = pt(), pt(), pt(); D = x - p
    true = (x - h) ** 2 - (p - h) ** 2
    cost = lambda t: rho * max(F(0), (x - h - t) ** 2 - (p - h - t) ** 2) + sigma * t * t
    t = min(grid, key=cost); meas = max(F(0), (x - h - t) ** 2 - (p - h - t) ** 2)
    worst = max(worst, max(F(0), true) - meas - 2 * rho * D * D / sigma - F(1, 100)); n += 1
print("    %d random problems: largest (true worsening - measured - 2 rho D^2 / sigma - grid slack) = %s   (<= 0 means the bound held)" % (n, worst))
