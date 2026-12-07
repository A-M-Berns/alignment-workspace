"""Checks of review 61's formulas. Exact arithmetic."""
from fractions import Fraction as F
import random
rng = random.Random(11); ok = True
def check(name, cond, detail=""):
    global ok; ok &= bool(cond)
    print(("PASS " if cond else "FAIL ") + name + (" | " + detail if detail else ""))
def rnd(): return F(rng.randrange(0, 101), 100)
bad = [0] * 6
for _ in range(100000):
    a, b = rnd(), rnd()                      # prices of (phi and psi), psi; possibly incoherent
    eta = F(rng.randrange(1, 30), 100)
    c = min(F(1), a / max(b, eta))
    e = a - c * b                            # purchase cost of one unit of the called-off portfolio
    if not (0 <= e <= eta + max(a - b, 0)): bad[0] += 1
    for psi in (0, 1):
        for phi in (0, 1):
            net = (phi * psi) - c * psi - e  # payoff minus cost
            if net != psi * (phi - c) - e: bad[1] += 1
    u = min(F(1), max(a - b, 0) / eta)       # coherence arbitrage: buy u psi, sell u (phi and psi)
    credit = u * (a - b)
    if not credit >= max(a - b, 0) - eta: bad[2] += 1
    for psi in (0, 1):
        for phi in (0, 1):
            if u * (psi - phi * psi) < 0: bad[3] += 1
    p, q, Z = rnd(), rnd(), rng.randrange(2)
    if (p - Z) ** 2 - (q - Z) ** 2 + (q - p) ** 2 != 2 * (q - p) * (Z - p): bad[4] += 1
    if b >= eta and a <= b and e != 0: bad[5] += 1
check("cost of the called-off portfolio: 0 <= e <= eta + (a-b)+", bad[0] == 0)
check("net gain = 1_psi(1_phi - c) - e in every world", bad[1] == 0)
check("arbitrage credit >= (a-b)+ - eta", bad[2] == 0)
check("arbitrage payoff nonnegative in every world", bad[3] == 0)
check("P1 identity: (p-Z)^2-(q-Z)^2+(q-p)^2 = 2(q-p)(Z-p)", bad[4] == 0)
check("coherent and unfloored: cost exactly zero", bad[5] == 0)
# floored case: the buyer pays, the seller receives (so 'both directions favourable' is false)
a, b, eta = F(1, 100), F(1, 50), F(1, 10)
c = min(F(1), a / max(b, eta)); e = a - c * b
check("floored example: buyer's cost positive, reverse trade's cost negative", e > 0 and -e < 0, f"e = {e}")
# sample mismatch: forecasts calibrated on R-starts say nothing about A-starts where he proposes the reference
R_losses, A_ref_losses, forecast = [F(0)] * 50, [F(1)] * 50, F(0)
check("mismatch: R-conditioned forecast exact on R-starts, off by 1 on A-starts with the reference proposed",
      sum(R_losses) / 50 - forecast == 0 and sum(A_ref_losses) / 50 - forecast == 1)
# Ville with a relative threshold: excluding mu when posterior < delta * prior has probability <= delta
import itertools
def excl_prob(wstar, delta, n=14, thr_relative=True, beta=None):
    """truth: fair coin; alternative: heads 3/4. P_truth(posterior of truth ever below threshold)."""
    tot = F(0)
    for seq in itertools.product((0, 1), repeat=n):
        Lt, La, hit = F(1), F(1), False
        for x in seq:
            Lt *= F(1, 2); La *= F(3, 4) if x else F(1, 4)
            post = wstar * Lt / (wstar * Lt + (1 - wstar) * La)
            if post < (delta * wstar if thr_relative else beta): hit = True; break
        if hit: tot += F(1, 2 ** n)
    return tot
for wstar in (F(1, 2), F(1, 10), F(1, 100)):
    pr = excl_prob(wstar, F(1, 4))
    check(f"relative threshold delta*w: exclusion probability <= delta=1/4 at prior {wstar}", pr <= F(1, 4), f"{float(pr):.4f}")
pr = excl_prob(F(1, 10), None, thr_relative=False, beta=F(1, 50))
check("fixed threshold beta=1/50, prior 1/10: exclusion probability <= beta/w = 1/5", pr <= F(1, 5), f"{float(pr):.4f}")
print("ALL PASS" if ok else "SOME FAILED")
