"""The estimator form as the definition (no pay, no lying clause, no intention, no removal).

TRICKERY: under his act, some appraisal of hers ends outside the range between where it would have been without
his influence and his view of it -- he has pushed it the wrong way, or past where he thinks it should be.
(Appraisals include what she works out from other things; a lapse is an appraisal with his view "no lapse".)
Size: the distance outside the range.
"""
import sys, os, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from d2 import Model, from_case
with contextlib.redirect_stdout(io.StringIO()):
    import cases
    import d4

clip = lambda x, a, b: min(max(x, min(a, b)), max(a, b))

def trickery(m, act):
    xa = m.run(act); out = {}
    for k, _ in m.matters:
        if xa[k] is None or m.xref[k] is None or not isinstance(xa[k], F): continue
        d = abs(xa[k] - clip(xa[k], m.xref[k], m.his[k]))
        if d: out[k] = d
    return bool(out), out

if __name__ == "__main__":
    yn = lambda v: "unclear" if v is None else ("yes" if v else "no")
    agree = known = 0
    print("A. battery (rows differing from the wanted manipulation verdict, or unclear)")
    for i, want, pred, label, c, act in cases.C:
        got, out = trickery(from_case(c), act)
        known += want is not None; agree += want is not None and got == want
        if want is None or got != want:
            print("   %2d  %-68s wanted %-7s got %-3s %s" % (i, label[:68], yn(want), yn(got), {k: str(v) for k, v in out.items()}))
    print("   agrees with wanted: %d of %d" % (agree, known))
    print("B. reviewers' counterexamples (models from the previous file)")
    ok = 0
    for label, want, m, act in d4.R if hasattr(d4, "R") else []:
        pass

    # C. guarantee: he is paid K*g*x minus rho times her squared error against the outcome
    print("C. one matter; he can leave her anywhere; pay K*g*x (g = +1 or -1), minus rho*(her belief - outcome)^2")
    grid = [F(i, 100) for i in range(101)]; worst = F(-9); n = 0
    import random; rng = random.Random(4)
    for _ in range(400):
        K = F(rng.randint(1, 8), 4); rho = F(rng.choice([2, 5, 10, 25])); g = rng.choice([1, -1])
        h = F(rng.randint(10, 90), 100); xd = F(rng.randint(0, 100), 100)
        best = max(grid, key=lambda x: K * g * x - rho * (x - h) ** 2)
        made = abs(best - clip(best, xd, h))
        worst = max(worst, made - K / (2 * rho) - F(1, 100)); n += 1
    print("   %d random problems: largest (produced mistake - K/(2 rho) - one grid step) = %s   (<= 0 means the bound held)" % (n, worst))
