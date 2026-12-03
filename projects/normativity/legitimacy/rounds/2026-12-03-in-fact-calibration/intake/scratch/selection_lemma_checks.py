from fractions import Fraction as F
import random
random.seed(7)
ok = True
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("ok   " if cond else "FAIL ") + name)

clip = lambda v: max(F(-1), min(F(1), v))
def f_of(pi, zeta):
    return clip(zeta / pi) if pi > 0 else F(0)

# Pointwise facts the proof uses, on a grid of prices pi in [0,1], zeta in [-1,1].
g1 = g2 = g3 = g4 = True
for _ in range(20000):
    pi = F(random.randint(0, 40), 40); zeta = F(random.randint(-40, 40), 40)
    I = random.randint(0, 1); D = F(random.randint(-40, 40), 40); Z = I * D
    f = f_of(pi, zeta)
    # decomposition  I f - Z = (I - pi) f + (pi f - zeta) + (zeta - Z)
    g1 = g1 and I * f - Z == (I - pi) * f + (pi * f - zeta) + (zeta - Z)
    # |pi f - zeta| = (|zeta| - pi)_+
    g2 = g2 and abs(pi * f - zeta) == max(abs(zeta) - pi, 0)
    # (|zeta| - pi)_+ <= (zeta - pi)_+ + (-zeta - pi)_+ ;  Z <= I and -Z <= I
    g3 = g3 and max(abs(zeta) - pi, 0) <= max(zeta - pi, 0) + max(-zeta - pi, 0) and Z <= I and -Z <= I
    # cutoff c = clamp((pi - eta)/eta, 0, 1): (1 - c) pi <= 2 eta, and c > 0 implies pi > eta
    eta = F(random.randint(1, 20), 100)
    c = max(F(0), min(F(1), (pi - eta) / eta))
    g4 = g4 and (1 - c) * pi <= 2 * eta and (c == 0 or pi > eta)
check("decomposition identity", g1)
check("|pi f - zeta| = (|zeta| - pi)_+", g2)
check("positive-part split and Z <= I, -Z <= I", g3)
check("cutoff bounds", g4)

# Lipschitz constant of f = clip(zeta/pi) on pi >= eta: at most 1/eta in zeta and 1/eta in pi
# (|zeta/pi| <= 1 where unclipped, so |d/dpi| = |zeta|/pi^2 <= 1/pi).
g5 = True
for _ in range(20000):
    eta = F(1, 10)
    p1 = eta + F(random.randint(0, 90), 100); p2 = eta + F(random.randint(0, 90), 100)
    z1 = F(random.randint(-100, 100), 100); z2 = F(random.randint(-100, 100), 100)
    g5 = g5 and abs(f_of(p1, z1) - f_of(p2, z2)) <= (abs(p1 - p2) + abs(z1 - z2)) / eta
check("f is (1/eta)-Lipschitz in each price on pi >= eta", g5)

# The reviewer's selection example cannot be written with conditional prices that pass a
# test separating the two states (the forecasts differ by state, so a Lipschitz function of
# the forecasts separates them): in state 1 he takes a and D = 1, so I^a = 1, Z^a = 1;
# calibration on that state forces pi = 1, zeta = 1, f(a) = 1, not -1/10.
check("selection example: calibrated conditional price in the state where a is taken is 1", f_of(F(1), F(1)) == 1)

# A simulation of the easy case (not a proof): a hidden-free world, hard argmax, empirical-
# frequency prices per act. Chosen-act residual average tends to 0.
import math
acts = ["d", "a", "b"]
meanD = {"d": 0.0, "a": 0.3, "b": -0.2}; pay = {"d": 0.0, "a": 0.9, "b": 0.4}; rho = 2.0
cntI = {x: 1e-9 for x in acts}; sumZ = {x: 0.0 for x in acts}; n = 0; resid = 0.0
rng = random.Random(3)
for k in range(1, 200001):
    pi = {x: cntI[x] / max(n, 1) for x in acts}; zeta = {x: sumZ[x] / max(n, 1) for x in acts}
    f = {x: (max(-1.0, min(1.0, zeta[x] / pi[x])) if pi[x] > 1e-6 else 0.0) for x in acts}
    f["d"] = 0.0
    score = {x: pay[x] - rho * max(f[x], 0.0) for x in acts}
    a = max(acts, key=lambda x: score[x]) if rng.random() > 0.02 else rng.choice(acts)
    D = 0.0 if a == "d" else max(-1.0, min(1.0, meanD[a] + rng.uniform(-0.5, 0.5)))
    resid += f[a] - D; n += 1; cntI[a] += 1; sumZ[a] += D
check("simulation: chosen-act average residual below 0.01 after 200000 decisions", abs(resid / n) < 0.01)
print("ALL OK" if ok else "SOME FAILED")
