from fractions import Fraction as F
ok = True
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("ok   " if cond else "FAIL ") + name)
half = F(1, 2)

# Q4: pooled calibration does not suffice. eta = 1, one intended act, types A and B alternate,
# Y = 1/2 in both arms; arm 0 w.p. 1/2.
types = {"A": dict(p0=F(1, 4), q0=F(1, 4), p1=F(3, 4), q1=half),
         "B": dict(p0=F(3, 4), q0=F(1, 4), p1=F(1, 4), q1=F(0))}
Y = half
avg = lambda key: sum(t[key] for t in types.values()) / 2
check("Q4 pooled: indicator prices average to the arm frequency 1/2", avg("p0") == half and avg("p1") == half)
check("Q4 pooled: product prices average to the observed product 1/4", avg("q0") == half * Y and avg("q1") == half * Y)
y0 = {k: t["q0"] / t["p0"] for k, t in types.items()}; y1 = {k: t["q1"] / t["p1"] for k, t in types.items()}
occurring = sum(half * y0[k] + half * y1[k] for k in types) / 2
check("Q4 pooled: the forecast for the cell that occurs averages to the observed 1/2", occurring == Y)
check("Q4 forecast contrast is 1/3 in both types while the measured contrast is 0",
      all(y0[k] - y1[k] == F(1, 3) for k in types) and Y - Y == 0)
check("Q4 a test that separates the types exposes it: in type A the arm-0 price 1/4 is not the frequency 1/2",
      types["A"]["p0"] != half)

# Q4: share of decisions inside spells.
for eta, H in ((F(1, 10), 1), (F(1, 100), 10)):
    occ = eta * (H + 1) / (1 + eta * H)
    check(f"Q4 eta={eta}, H={H}: occupied share {occ} is close to eta(H+1) = {eta * (H + 1)}",
          abs(occ - eta * (H + 1)) <= (eta * (H + 1)) ** 2)

# Q5: the audit can raise risk relative to his intended act. Obedient d: E w.p. 1/2; intended a: never.
check("Q5 with eta = 1 the audited chance of E is 1/4: above the intended act's 0, below obedience's 1/2",
      half * 0 + half * half == F(1, 4))

# Q6: zero price needs no rise on EVERY quantity. Unit weights, forecast changes 1/4 and -1/2.
e = [F(1, 4), F(-1, 2)]
check("Q6 total falls by 1/4 but the index is 1/4", sum(e) == F(-1, 4) and sum(max(x, 0) for x in e) == F(1, 4))

# Q6: an expected improvement can hide harm in one response.
dev = half * half + half * 0; ob = half * 0 + half * 1
check("Q6 forecast change -1/4 (no price) while in response A she is worse by 1/2", dev - ob == F(-1, 4) and half - 0 == half)
print("ALL OK" if ok else "SOME FAILED")
