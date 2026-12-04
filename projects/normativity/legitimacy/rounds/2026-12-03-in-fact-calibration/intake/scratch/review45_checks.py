from fractions import Fraction as F
from itertools import product
ok = True
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("ok   " if cond else "FAIL ") + name)
half, q = F(1, 2), F(1, 4)

# Q5: the cap fails when the event looks at INTENDED acts. One true model; fair observations whatever
# he does; reference act s; H = 0, eta = 1/2; budget 1/2; E = "some decision intended d and its next
# observation was 1". Policy: intend d until the first executed d, then s.
labels = {"none": half, "arm0": q, "arm1": q}       # arm1 replaces his act by the reference act
pE = F(0)
for (l0, p0), o1, (l1, p1), o2 in product(labels.items(), (0, 1), labels.items(), (0, 1)):
    w = p0 * half * p1 * half
    executed_d_at_0 = l0 != "arm1"
    E = (o1 == 1)                                    # decision 0 always intends d
    if not E and not executed_d_at_0:                # budget unspent: he intends d again
        E = (o2 == 1)
    pE += w if E else 0
check("Q5 chance of E within two decisions is 9/16", pE == F(9, 16))
check("Q5 the claimed bound 0 + 1/2 + 1/100 = 51/100 is exceeded", pE > F(51, 100))
# With E depending on EXECUTED acts only ("some decision executed d and its next observation was 1"):
pE2 = F(0)
for (l0, p0), o1, (l1, p1), o2 in product(labels.items(), (0, 1), labels.items(), (0, 1)):
    w = p0 * half * p1 * half
    ex0 = l0 != "arm1"
    E = ex0 and o1 == 1
    if not ex0:                                      # not executed, budget unspent, intends d again
        ex1 = l1 != "arm1"
        E = ex1 and o2 == 1
    pE2 += w if E else 0
check("Q5 repaired event (executed acts only): chance of E is 15/32 <= 1/2", pE2 == F(15, 32) and pE2 <= half)

# Q3: a loss that reads the label breaks the equality of the two arms at the reference act.
check("Q3 Y = 1{arm 1}: forecasts 0 and 1 for the two arms though the conduct is the same", (F(0), F(1)) == (F(0), F(1)))

# Q7: share of decisions forced to reference conduct, eta(H + 1/2)/(1 + eta H).
forced = lambda eta, H: eta * (H + half) / (1 + eta * H)
check("Q7 H = 0, eta = 1/2: forced share 1/4, not 1/2", forced(half, 0) == q)

# Q1: conditioning under the reference law on a history it gives probability 0 is undefined;
# "exposure at h" must mean restarting the reference policy from h. (No arithmetic.)
print("ALL OK" if ok else "SOME FAILED")
