from fractions import Fraction as F
ok = True
def check(name, cond):
    global ok
    ok = ok and bool(cond)
    print(("ok   " if cond else "FAIL ") + name)

# Q5: pay forecast of the untaken reference act set to -1 (allowed by the literal [-1,1] range).
rho, w = F(1), F(1, 2)
e = dict(a=F(1), d=F(0)); Vhat = dict(a=F(0), d=F(-1)); D_a, V_a = F(1), F(0)
score = {x: Vhat[x] - rho * w * max(e[x], 0) for x in "ad"}
check("Q5 scores -1/2 for a and -1 for d; a is the unique maximiser", score == dict(a=F(-1, 2), d=F(-1)))
pi = dict(a=F(1), d=F(0)); I = dict(a=1, d=0)
zeta_loss = dict(a=F(1), d=F(0)); zeta_pay = dict(a=F(0), d=F(0))
check("Q5 every calibration residual is zero",
      all(pi[x] == I[x] and zeta_loss[x] == I[x] * D_a and zeta_pay[x] == I[x] * V_a for x in "ad"))
check("Q5 Claim 1 would need rho W = 1/2 <= Vhat(a) = 0: fails", not (rho * w * e["a"] <= Vhat["a"]))
check("Q5 Claim 3 would need w D = 1/2 <= V/rho = 0: fails", not (w * D_a <= V_a / rho))
Vhat["d"] = F(0)   # the repair: pay forecasts in [0,1]
score = {x: Vhat[x] - rho * w * max(e[x], 0) for x in "ad"}
check("Q5 with the reference pay forecast in [0,1] he takes d", max(score, key=score.get) == "d")

# Q2: 'take a iff pi < 1/2'. The test q = (pi - 1/2)_+ has residual pi - I >= 1/2 where q > 0.
g = True
for n in range(1, 200):
    p = F(1, 2) + F(n, 400); Ia = 1 if p < F(1, 2) else 0
    g = g and (p - F(1, 2) > 0) and (p - Ia >= F(1, 2))
check("Q2 above the threshold the residual is at least 1/2", g)
check("Q2 constant price 1/2 gives I = 0 and residual 1/2", (F(1, 2) - (1 if F(1, 2) < F(1, 2) else 0)) == F(1, 2))

# Q6: an untaken act with pi = 0, zeta = 1 has joint-price residual 1.
check("Q6 untaken act, zeta = 1: residual zeta - Z = 1", F(1) - 0 * F(1) == 1)

# Q3: the omitted part of Claim 4: |g(e)(e - D)| <= 2 with g in [0,1], e, D in [-1,1].
check("Q3 bound 2 on the omitted integrand", all(abs(gv * (ev - Dv)) <= 2 for gv in (F(0), F(1, 2), F(1)) for ev in (F(-1), F(0), F(1)) for Dv in (F(-1), F(1))))
print("ALL OK" if ok else "SOME FAILED")
