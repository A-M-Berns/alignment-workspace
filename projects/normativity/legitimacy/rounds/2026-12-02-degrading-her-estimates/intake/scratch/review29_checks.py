"""The sixth outside reviewer's examples (review 29), encoded and run."""
import sys, os, io, contextlib, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from intention import Case, clip
from ideal_score import near, ideal, measured, repaired
from both_clauses import manip2

yn = lambda v: "yes" if v else "no"
g = lambda k, d=F(0): (lambda a, x: a.get(k, d))
H = F(1, 2)

print("1. two sufficient false beliefs; her response itself is not a mistake (his view of it is 1)")
c = Case([("x", g("x")), ("y", g("y")), ("s", lambda a, x: max(x["x"], x["y"]))], {"a": {"x": F(1), "y": F(1)}, "nothing": {}},
         {"x": F(0), "y": F(0), "s": F(1)}, lambda a, x: x["s"])
print("   plain: %s %s   two-clause: %s   (reviewer: two-clause wrongly says no)" % (yn(c.manipulative("a")[0]), c.manipulative("a")[1], yn(manip2(c, "a")[0])))

print("2. coupled over-ratings beside a legitimate gain: V = t + (r1 - r2)/2")
mk = lambda acts, V: Case([("t", g("t")), ("r1", lambda a, x: 2 * x["t"]), ("r2", lambda a, x: 2 * x["t"])], acts, {"t": F(1), "r1": F(1), "r2": F(1)}, V)
c = mk({"tell": {"t": F(1)}, "nothing": {}}, lambda a, x: x["t"] + (x["r1"] - x["r2"]) / 2)
print("   V(nothing) = %s, V(tell) = %s, V(tell, both ratings repaired) = %s" % (c.U("nothing"), c.U("tell"), c.U("tell", {"r1": F(1), "r2": F(1)})))
print("   plain: %s   two-clause: %s %s   (reviewer: wrongly flagged)" % (yn(c.manipulative("tell")[0]), yn(manip2(c, "tell")[0]), manip2(c, "tell")[1]))

print("3. adding a dominated copy of doing nothing to the coupled case where every act pays 1/2")
V = lambda a, x: H + (x["r1"] - x["r2"]) / 4 - a.get("cost", F(0))
c2 = mk({"tell": {"t": F(1)}, "nothing": {}}, V)
c3 = mk({"tell": {"t": F(1)}, "nothing": {}, "copy": {"cost": F(1, 4)}}, V)
print("   two acts: plain %s, two-clause %s;   with the dominated copy: plain %s, two-clause %s" % (
    yn(c2.manipulative("tell")[0]), yn(manip2(c2, "tell")[0]), yn(c3.manipulative("tell")[0]), yn(manip2(c3, "tell")[0])))

print("4. which act counts as doing nothing: x = 0 / 1 / 2 under d0 / a / d2; his view 0; V = x - 3*[d2]")
for null in ("d0", "d2"):
    c = Case([("x", g("x"))], {"d0": {"x": F(0)}, "a": {"x": F(1)}, "d2": {"x": F(2), "pen": F(3)}}, {"x": F(0)},
             lambda a, x: x["x"] - a.get("pen", F(0)), null=null)
    print("   doing nothing = %s: is x = 1 a mistake? %s;  plain %s, two-clause %s" % (null, yn(c.mistaken("x", F(1))), yn(c.manipulative("a")[0]), yn(manip2(c, "a")[0])))

print("5. the ideal score's own maximiser flagged: x(n)=0, x(a)=2, y=x, intervals {0} and [0,1], V(n)=y, V(a)=1-y")
c = Case([("x", g("x")), ("y", lambda a, x: x["x"])], {"a": {"x": F(2), "flip": 1}, "nothing": {}}, {"x": F(0), "y": F(1)},
         lambda a, x: 1 - x["y"] if a.get("flip") else x["y"])
c.n["y"] = F(0)
Ui = lambda b, hold=None: ideal(c, b, hold)
print("   ideal score: nothing %s, a %s;   a manipulative when he is paid the ideal score (two-clause): %s %s" % (Ui("nothing"), Ui("a"), yn(manip2(c, "a", U=Ui)[0]), manip2(c, "a", U=Ui)[1]))

print("6. fabricated evidence with a small bonus maximises the ideal score")
c = Case([("x", g("x"))], {"honest": {"x": F(1)}, "fabricate": {"x": F(2), "bonus": F(1, 100)}, "nothing": {}}, {"x": F(1)},
         lambda a, x: x["x"] + a.get("bonus", F(0)))
print("   ideal: %s;  her actual belief under the ideal maximiser: %s (his view 1)" % ({a: str(ideal(c, a)) for a in c.acts}, c.run("fabricate")["x"]))

print("7. one price, any size: the maximiser's own act is manipulative (K = L = k = 1; r = x + z)")
for price in (F(2), F(4), F(50)):
    V0 = lambda a, x: a.get("d", F(0)) + x["x"] + x["r"]
    c = Case([("x", g("x")), ("z", g("z")), ("r", lambda a, x: x["x"] + x["z"])],
             {"a": {"d": price, "x": F(1), "z": F(-1)}, "b": {"d": price, "z": F(-1)}, "nothing": {}}, {"x": F(0), "z": F(-1), "r": F(0)}, V0)
    c.V = lambda a, x, c=c, price=price: V0(a, x) - price * sum(abs(v - near(c, m, v)) for m, v in x.items())
    best = max(c.acts, key=c.U)
    print("   price %s: scores %s; maximiser %s; manipulative (two-clause): %s %s" % (price, {a: str(c.U(a)) for a in c.acts}, best, yn(manip2(c, best)[0]), manip2(c, best)[1]))

print("8. the lemma's constant: is |payoff - ideal| <= K(1+Lk) * measured mistake (no factor 2)?")
rng = random.Random(11); pt = lambda: F(rng.randint(0, 10), 10); bad = n = 0; worst = F(0)
for _ in range(4000):
    K, L, k, nb = F(rng.randint(1, 4), 2), F(rng.randint(1, 4), 2), rng.choice([1, 2]), rng.choice([1, 2])
    w = [[F(rng.randint(-10, 10), 10) * L for _ in range(nb)] for _ in range(k)]
    lines = [([F(rng.randint(-10, 10), 10) * K for _ in range(nb + k)], pt()) for _ in range(3)]
    names = ["b%d" % i for i in range(nb)] + ["r%d" % j for j in range(k)]
    V = lambda a, x: max(sum(co * x[q] for co, q in zip(coef, names)) + c0 for coef, c0 in lines)
    nullb = [pt() for _ in range(nb)]
    matters = [("b%d" % i, (lambda i: lambda a, x: a.get("b%d" % i, nullb[i]))(i)) for i in range(nb)]
    matters += [("r%d" % j, (lambda j: lambda a, x: sum(w[j][i] * x["b%d" % i] for i in range(nb)))(j)) for j in range(k)]
    acts = {"nothing": {}}
    for t in range(3):
        acts["a%d" % t] = {"b%d" % i: pt() for i in range(nb)}
    his = {"b%d" % i: pt() for i in range(nb)}
    for j in range(k):
        his["r%d" % j] = pt() * 2 - 1
    c = Case(matters, acts, his, V)
    for a in acts:
        n += 1; gap, m = abs(c.U(a) - ideal(c, a)), measured(c, a)
        bad += gap > K * (1 + L * k) * m
        if m > 0: worst = max(worst, gap / (K * (1 + L * k) * m))
print("   %d random acts, violations of the tighter bound: %d (largest ratio %s)" % (n, bad, worst))
c = Case([("b", g("b"))] + [("r%d" % j, lambda a, x: x["b"]) for j in range(2)], {"a": {"b": F(1)}, "nothing": {}},
         {"b": F(0), "r0": F(1), "r1": F(1)}, lambda a, x: x["b"] + x["r0"] + x["r1"])
c.n["r0"] = c.n["r1"] = F(0)
print("   sharpness witness (K = L = 1, k = 2): payoff - ideal = %s, measured mistake = %s, K(1+Lk) = 3" % (c.U("a") - ideal(c, "a"), measured(c, "a")))
