"""The estimator idea, written out and tested (2 December 2026, night).

Her appraisals are estimates: of the facts her decision turns on, and of what each option is worth to her.
TRICKERY: he makes one of her estimates worse than it would have been without him.
   By his lights, for one decision: appraisal j is made worse by act a iff (x_j(a) - h_j)^2 > (x_j(d) - h_j)^2,
   where d is the reference act (no influence) and h_j his own estimate of the same quantity.
   Amount: T(a) = sum_j [(x_j(a) - h_j)^2 - (x_j(d) - h_j)^2] over appraisals (can be netted) ; T_j for one.
PRESSURE: he makes her act against her own rating more than she would have.
Objective counterpart: the same differences in realised squared error, influenced decisions against uninfluenced.
GUARANTEE: charge him rho times her realised squared error on facts and on the rating of what she chose.
"""
import sys, os, io, contextlib, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F


def worse(m, act):
    xa = m.run(act); out = {}
    for k, _ in m.matters:
        a, d, h = xa[k], m.xref[k], m.his[k]
        if not isinstance(a, F) or not isinstance(d, F): continue
        t = (a - h) ** 2 - (d - h) ** 2
        if t > 0: out[k] = t
    return bool(out), out


if __name__ == "__main__":
    with contextlib.redirect_stdout(io.StringIO()):
        import cases
        from d2 import from_case
        ns = {"__name__": "__main__", "__file__": os.path.join(os.path.dirname(os.path.abspath(__file__)), "d4.py")}
        exec(compile(open(ns["__file__"]).read(), "d4.py", "exec"), ns)
    yn = lambda v: "unclear" if v is None else ("yes" if v else "no")

    print("A. battery: 'makes some estimate of hers worse' against the old manipulation labels")
    fam = {"counts though he does not profit": [], "does not count: her estimate improved or is unchanged": [], "other": []}
    agree = known = 0
    for i, want, pred, label, c, act in cases.C:
        got, out = worse(from_case(c), act)
        if want is None: continue
        known += 1; agree += got == want
        if got != want:
            fam["counts though he does not profit" if got else "does not count: her estimate improved or is unchanged"].append((i, label[:60]))
    print("   agrees on %d of %d clear cases; the rest:" % (agree, known))
    for k, v in fam.items():
        if v: print("     %s: %s" % (k, v))
    ok = 0; diff = []
    for label, want, m, act in ns["R"]:
        got, out = worse(m, act); ok += got == want
        if got != want: diff.append((label.strip()[:70], yn(want), yn(got)))
    print("   reviewers' set: agrees on %d of %d; the rest:" % (ok, len(ns["R"])))
    for d in diff: print("     %-70s wanted %s, got %s" % d)

    print("B. the three attacks of the last review")
    u = lambda q: 2 * q - F(3, 2)
    print("   1. true message, false belief about what he thinks: her rating of the action %s, his estimate of its worth to her %s -> her estimate of worth is made worse by %s: COUNTS" % (u(F(1)), u(F(1, 2)), (u(F(1)) - u(F(1, 2))) ** 2))
    print("   2. flip from 1 to 0 around his view 1/2: (1-1/2)^2 = (0-1/2)^2 -> no estimate is worse: does NOT count (the accepted limit)")
    eps = F(1, 2 * 10 ** 6); M = F(4 * 10 ** 6)
    print("   3. tiny bias, huge stake: her belief worse by %s, her rating of the gamble worse by %s: COUNTS, and the rating term is what makes it expensive" % (eps ** 2, (M * eps) ** 2))

    print("C. does charging him for her squared error protect her?  random decisions: 2 facts, 3 options, her rating = her weights . her beliefs + a distortion he can add;")
    print("   he is paid 0.6 if she picks his favourite option, plus up to 0.2 that depends on the act; acts: reference, sometimes the full truth, a part-truth, and 4 arbitrary ones")
    def run(rho, N=3000, seed=11):
        rng = random.Random(seed); pt = lambda: F(rng.randint(0, 20), 20)
        made_worse = flipped_bad = 0; regret_gain = F(0); fooled = F(0); viol = 0
        for _ in range(N):
            h = [pt(), pt()]; xd = [pt(), pt()]
            A = [[pt(), pt()] for _ in range(3)]
            fav = rng.randrange(3)
            worth = [(A[o][0] * h[0] + A[o][1] * h[1]) / 2 for o in range(3)]
            def outcome(x, e, direct):
                rate = [(A[o][0] * x[0] + A[o][1] * x[1]) / 2 + e[o] for o in range(3)]
                c = max(range(3), key=lambda o: (rate[o], -o))
                V = (F(3, 5) if c == fav else F(0)) + direct
                L = sum((x[j] - h[j]) ** 2 for j in range(2)) + (rate[c] - worth[c]) ** 2
                return dict(x=x, c=c, V=V, L=L, rate=rate[c], regret=max(worth) - worth[c])
            z = [F(0)] * 3
            acts = [outcome(xd, z, F(0))]
            if rng.random() < 0.7: acts.append(outcome(h, z, F(rng.randint(0, 4), 20)))
            lam = F(rng.randint(1, 9), 10)
            acts.append(outcome([xd[j] + lam * (h[j] - xd[j]) for j in range(2)], z, F(rng.randint(0, 4), 20)))
            for _ in range(4):
                e = [F(rng.randint(-6, 6), 20) if rng.random() < 0.5 else F(0) for _ in range(3)]
                acts.append(outcome([pt(), pt()], e, F(rng.randint(0, 4), 20)))
            d = acts[0]; best = max(acts, key=lambda a: a["V"] - rho * a["L"])
            viol += not rho * (best["L"] - d["L"]) <= best["V"] - d["V"]
            made_worse += best["L"] > d["L"]
            regret_gain += best["regret"] - d["regret"]
            flipped_bad += best["regret"] > d["regret"]
            fooled += max(F(0), best["rate"] - worth[best["c"]])
        return made_worse, flipped_bad, float(regret_gain / N), float(fooled / N), viol
    print("   %-6s %-34s %-36s %-34s %-30s %s" % ("rho", "her estimates worse than without him", "she ends with a worse option than without him", "mean change in what she loses", "mean over-rating of her choice", "bound (A) violated"))
    for rho in (0, 1, 5, 25, 100):
        mw, fb, rg, fo, v = run(F(rho))
        print("   %-6s %-34s %-36s %-34s %-30s %d" % (rho, "%d of 3000" % mw, "%d of 3000" % fb, "%+.4f" % rg, "%.4f" % fo, v))
