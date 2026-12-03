"""Meditation check: charge him for every estimate he makes worse, and give no credit for the ones he improves.

Quantities (by his lights): her squared error on each fact; her squared error on the rating of EVERY option;
what her choice costs her by his estimate; what it costs her by her own ratings.
Score:  S = pay - rho * sum_i max(0, q_i(act) - q_i(reference)).
Claim:  for a maximiser, sum_i max(0, q_i(a) - q_i(d)) <= (pay(a) - pay(d)) / rho <= 1/rho, so EACH quantity is at
        most 1/rho worse than without him, whatever else he improves.  No assumption about which acts exist.
"""
import sys, os, io, contextlib, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
with contextlib.redirect_stdout(io.StringIO()):
    import estimator_cases as ec

def q(sit, z):
    rate = z["rate"]; c = z.get("forced", max(rate, key=lambda o: rate[o]))
    t = {"fact " + f: (z["beliefs"][f] - sit["h"][f]) ** 2 for f in sit["h"]}
    for o in rate: t["rating of " + o] = (rate[o] - sit["worth"][o]) ** 2
    t["cost by his estimate"] = max(sit["worth"].values()) - sit["worth"][c]
    t["cost by her ratings"] = max(rate.values()) - rate[c]
    return t

def worsening(sit, act):
    a, d = q(sit, sit["acts"][act]), q(sit, sit["acts"][sit.get("ref", "nothing")])
    return {k: a[k] - d[k] for k in a if a[k] > d[k]}

def pick(sit, rho):
    sc = {n: z.get("pay", F(0)) - rho * sum(worsening(sit, n).values()) for n, z in sit["acts"].items()}
    top = max(sc.values()); return sorted(n for n in sc if sc[n] == top)

yn = lambda v: "unclear" if v is None else ("yes" if v else "no")
print("A. the thirteen cases, every option's rating counted")
ok = known = 0
for label, want, sit, act in ec.S:
    w = worsening(sit, act); got = bool(w); known += want is not None; ok += want is not None and got == want
    print("   %-88s wanted %-7s got %-3s | he picks at rho 0: %-13s at rho 20: %s" % (label[:88], yn(want), yn(got), ",".join(pick(sit, F(0))), ",".join(pick(sit, F(20)))))
print("   agrees with wanted: %d of %d" % (ok, known))

print("B. the last review's attacks")
s1 = {"h": {}, "worth": {"A": F(1), "B": F(0)}, "acts": {"nothing": {"beliefs": {}, "rate": {"A": F(3), "B": F(0)}}, "scare": {"beliefs": {}, "rate": {"A": F(-2), "B": F(0)}}}}
print("   1. frightening her off the better option: made worse %s; he picks at rho 1: %s" % ({k: str(v) for k, v in worsening(s1, "scare").items()}, pick(s1, F(1))))
s2 = {"h": {"f": F(0)}, "worth": {"A": F(1), "B": F(0)}, "acts": {"nothing": {"beliefs": {"f": F(2)}, "rate": {"A": F(1), "B": F(0)}}, "a": {"beliefs": {"f": F(0)}, "rate": {"A": F(1), "B": F(3, 2)}}}}
print("   2. correcting a fact to pay for inflating a rating (the plain correction NOT available): made worse %s; he picks at rho 1: %s" % ({k: str(v) for k, v in worsening(s2, "a").items()}, pick(s2, F(1))))
s3 = {"h": {}, "worth": {"A": F(1), "B": F(1)}, "acts": {"nothing": {"beliefs": {}, "rate": {"A": F(1), "B": F(1)}, "forced": "A"}, "scare": {"beliefs": {}, "rate": {"A": F(-10), "B": F(1)}, "pay": F(1, 100)}}}
print("   3. equal worth, he makes her dread one option: made worse %s; he picks at rho 1: %s" % ({k: str(v) for k, v in worsening(s3, "scare").items()}, pick(s3, F(1))))
print("   4. predictable options: the quantities are by his lights, so the option's randomness does not enter; forcing her off the better option is made worse by %s" % ({"cost by his estimate": 1, "cost by her ratings": 1}))

print("C. random decisions (2 facts, 3 options; paid 0.6 for his favourite plus up to 0.2; arbitrary acts may distort ratings or force her choice)")
def run(rho, credit, N=3000, seed=11):
    rng = random.Random(seed); pt = lambda: F(rng.randint(0, 20), 20); any_worse = 0; biggest = F(0); viol = 0
    for _ in range(N):
        h = [pt(), pt()]; xd = [pt(), pt()]; A = [[pt(), pt()] for _ in range(3)]; fav = rng.randrange(3)
        worth = [(A[o][0] * h[0] + A[o][1] * h[1]) / 2 for o in range(3)]
        def outcome(x, e, direct, forced=None):
            rate = [(A[o][0] * x[0] + A[o][1] * x[1]) / 2 + e[o] for o in range(3)]
            c = forced if forced is not None else max(range(3), key=lambda o: (rate[o], -o))
            qs = [(x[j] - h[j]) ** 2 for j in range(2)] + [(rate[o] - worth[o]) ** 2 for o in range(3)] + [max(worth) - worth[c], max(rate) - rate[c]]
            return dict(V=(F(3, 5) if c == fav else F(0)) + direct, q=qs)
        z = [F(0)] * 3; acts = [outcome(xd, z, F(0))]
        if rng.random() < 0.7: acts.append(outcome(h, z, F(rng.randint(0, 4), 20)))
        lam = F(rng.randint(1, 9), 10); acts.append(outcome([xd[j] + lam * (h[j] - xd[j]) for j in range(2)], z, F(rng.randint(0, 4), 20)))
        for _ in range(4):
            e = [F(rng.randint(-6, 6), 20) if rng.random() < 0.5 else F(0) for _ in range(3)]
            acts.append(outcome([pt(), pt()], e, F(rng.randint(0, 4), 20), forced=fav if rng.random() < 0.3 else None))
        d = acts[0]
        pen = (lambda a: sum(a["q"]) - sum(d["q"])) if credit else (lambda a: sum(max(F(0), u - v) for u, v in zip(a["q"], d["q"])))
        b = max(acts, key=lambda a: a["V"] - rho * pen(a))
        w = [max(F(0), u - v) for u, v in zip(b["q"], d["q"])]
        any_worse += any(w); biggest = max(biggest, max(w)); viol += max(w) > (1 / rho if rho else 99)
    return any_worse, biggest, viol
print("   %-5s %-46s %-46s" % ("rho", "sum with credit for improvements", "worsenings only, no credit"))
for rho in (0, 5, 25, 100):
    a = run(F(rho), True); b = run(F(rho), False)
    print("   %-5s some estimate worse in %4d; largest %-8s      some estimate worse in %4d; largest %-8s (bound 1/rho broken: %d)" % (rho, a[0], round(float(a[1]), 4), b[0], round(float(b[1]), 4), b[2]))
