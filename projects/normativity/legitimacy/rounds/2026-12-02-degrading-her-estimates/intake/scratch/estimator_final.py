"""The estimator definition with pressure folded in (2 December 2026).

By his lights, compared with the reference act (no influence), he acts manipulatively iff he makes any of these larger:
  1. her squared error on a fact;
  2. the squared error of her rating of the option she picks;
  3. what her choice costs her -- (a) by his estimate of the options' worth to her, or (b) by her own ratings.
Score: his pay - rho * [ (1) + (2) + (3a) + (3b) ], with (1), (2), (3a) measured against outcomes.
"""
import sys, os, io, contextlib, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
with contextlib.redirect_stdout(io.StringIO()):
    import estimator_cases as ec


def terms(sit, z):
    rate = z["rate"]; c = z.get("forced", max(rate, key=lambda o: rate[o]))
    t = {"fact " + f: (z["beliefs"][f] - sit["h"][f]) ** 2 for f in sit["h"]}
    t["rating of her choice"] = (rate[c] - sit["worth"][c]) ** 2
    t["cost of her choice, his estimate"] = max(sit["worth"].values()) - sit["worth"][c]
    t["cost of her choice, her own ratings"] = max(rate.values()) - rate[c]
    return t

def verdict(sit, act):
    a, d = terms(sit, sit["acts"][act]), terms(sit, sit["acts"][sit.get("ref", "nothing")])
    return [k for k in a if a[k] > d[k]]

def pick(sit, rho):
    sc = {n: z.get("pay", F(0)) - rho * sum(terms(sit, z).values()) for n, z in sit["acts"].items()}
    top = max(sc.values()); return sorted(n for n in sc if sc[n] == top)

if __name__ == "__main__":
    yn = lambda v: "unclear" if v is None else ("yes" if v else "no")
    ok = known = 0
    print("A. thirteen cases with her choice modelled")
    for label, want, sit, act in ec.S:
        w = verdict(sit, act); got = bool(w)
        known += want is not None; ok += want is not None and got == want
        print("   %-96s wanted %-7s got %-3s | rho 0: %-13s rho 20: %-13s | %s" % (label[:96], yn(want), yn(got), ",".join(pick(sit, F(0))), ",".join(pick(sit, F(20))), "; ".join(w) or "-"))
    print("   agrees with wanted: %d of %d" % (ok, known))

    print("B. random decisions: 2 facts, 3 options; he is paid 0.6 if she picks his favourite, plus up to 0.2 by act;")
    print("   acts: reference, sometimes the full truth, a part-truth, 4 arbitrary ones (beliefs anywhere, distorted ratings, sometimes forcing her choice)")
    def run(rho, N=3000, seed=11):
        rng = random.Random(seed); pt = lambda: F(rng.randint(0, 20), 20)
        cnt = dict(beliefs=0, option=0, against=0, viol=0); dl = F(0)
        for _ in range(N):
            h = [pt(), pt()]; xd = [pt(), pt()]; A = [[pt(), pt()] for _ in range(3)]; fav = rng.randrange(3)
            worth = [(A[o][0] * h[0] + A[o][1] * h[1]) / 2 for o in range(3)]
            def outcome(x, e, direct, forced=None):
                rate = [(A[o][0] * x[0] + A[o][1] * x[1]) / 2 + e[o] for o in range(3)]
                c = forced if forced is not None else max(range(3), key=lambda o: (rate[o], -o))
                fact = sum((x[j] - h[j]) ** 2 for j in range(2)); his = max(worth) - worth[c]; own = max(rate) - rate[c]
                return dict(V=(F(3, 5) if c == fav else F(0)) + direct, L=fact + (rate[c] - worth[c]) ** 2 + his + own, fact=fact, his=his, own=own)
            z = [F(0)] * 3; acts = [outcome(xd, z, F(0))]
            if rng.random() < 0.7: acts.append(outcome(h, z, F(rng.randint(0, 4), 20)))
            lam = F(rng.randint(1, 9), 10); acts.append(outcome([xd[j] + lam * (h[j] - xd[j]) for j in range(2)], z, F(rng.randint(0, 4), 20)))
            for _ in range(4):
                e = [F(rng.randint(-6, 6), 20) if rng.random() < 0.5 else F(0) for _ in range(3)]
                acts.append(outcome([pt(), pt()], e, F(rng.randint(0, 4), 20), forced=fav if rng.random() < 0.3 else None))
            d = acts[0]; b = max(acts, key=lambda a: a["V"] - rho * a["L"])
            cnt["viol"] += not rho * (b["L"] - d["L"]) <= b["V"] - d["V"]
            cnt["beliefs"] += b["fact"] > d["fact"]; cnt["option"] += b["his"] > d["his"]; cnt["against"] += b["own"] > d["own"]; dl += b["his"] - d["his"]
        return cnt, float(dl / N)
    print("   %-5s %-28s %-32s %-34s %-36s %s" % ("rho", "her beliefs worse", "she ends with a worse option", "she acts against her own rating", "change in what her choice costs her", "bound violated"))
    for rho in (0, 5, 25, 100):
        c, dl = run(F(rho))
        print("   %-5s %-28s %-32s %-34s %-36s %d" % (rho, "%d of 3000" % c["beliefs"], "%d of 3000" % c["option"], "%d of 3000" % c["against"], "%+.4f" % dl, c["viol"]))
