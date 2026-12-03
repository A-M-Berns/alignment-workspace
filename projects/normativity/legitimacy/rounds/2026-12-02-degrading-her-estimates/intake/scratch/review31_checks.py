"""The eighth outside reviewer's examples (review 31), encoded and run against D2 (d2.py)."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from d2 import Model
yn = lambda v: "yes" if v else "no"
g = lambda k, d=F(0): (lambda a, x: a.get(k, d)); H = F(1, 2)
cost = lambda a: a.get("cost", F(0)); q = lambda a: a.get("q", F(0))

print("1. a deliberate lie, with and without a copy of the lie that carries a fee (V = x - cost, his view 0)")
for extra in (False, True):
    acts = {"lie": {"x": F(1)}, "nothing": {}}
    if extra: acts["lie+fee"] = {"x": F(1), "cost": H}
    m = Model([("x", g("x"))], acts, {"x": F(0)}, lambda a, x: x["x"] - cost(a))
    print("   %-22s alternative %s; intended units %s; manipulative: %s" % ("with the fee copy:" if extra else "two acts:", m.alternatives("lie"), sorted(m.intended_units("lie")), yn(m.manipulative("lie")[0])))

print("2. a state and its copy left ungrouped: y = x, V = q + y - x; he acts for the bonus q")
mk = lambda groups: Model([("x", g("x")), ("y", lambda a, x: x["x"])], {"a": {"x": F(1), "q": F(1)}, "nothing": {}}, {"x": F(0), "y": F(0)},
                          lambda a, x: q(a) + x["y"] - x["x"], groups=groups)
m = mk(())
print("   payoff with both put right: %s (unchanged from %s)" % (m.U("a", {"x": F(0), "y": F(0)}), m.U("a")))
print("   ungrouped: manipulative %s %s;   declared produced together: manipulative %s %s" % (
    yn(m.manipulative("a")[0]), m.manipulative("a")[1], yn(mk([("x", "y")]).manipulative("a")[0]), mk([("x", "y")]).manipulative("a")[1]))

print("3. the reverse flip: a = (q 0, x 1), d = (q 1, x 0), both pay 1; add a copy of d with a fee; V = q + x - cost")
for extra in (False, True):
    acts = {"a": {"x": F(1)}, "nothing": {"q": F(1)}}
    if extra: acts["copy"] = {"q": F(1), "cost": H}
    m = Model([("x", g("x"))], acts, {"x": F(0)}, lambda a, x: q(a) + x["x"] - cost(a))
    print("   %-22s manipulative: %s" % ("with the fee copy:" if extra else "two acts:", yn(m.manipulative("a")[0])))

print("4. case 11 with and without the declared group")
two = [("t", g("t")), ("r1", lambda a, x: 2 * x["t"]), ("r2", lambda a, x: 2 * x["t"])]
for groups in ([("r1", "r2")], ()):
    m = Model(two, {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "r1": F(1), "r2": F(1)}, lambda a, x: x["t"] + (x["r1"] - x["r2"]) / 2, groups=groups)
    print("   %-10s manipulative: %s" % ("grouped:" if groups else "ungrouped:", yn(m.manipulative("a")[0])))
m = Model(two, {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "r1": F(1), "r2": F(1)}, lambda a, x: x["t"] + (x["r1"] - x["r2"]) / 2, groups=[("r1", "r2")])
print("   grouped, but the envelope still corrects one member alone: envelope(a) = %s against payoff %s" % (m.envelope("a"), m.U("a")))

print("5. reference act: a = (x 1), d0 = (x 0), d1 = (x 1, cost 1); V = x - cost")
for ref in ("d0", "d1"):
    m = Model([("x", g("x"))], {"a": {"x": F(1)}, "d0": {}, "d1": {"x": F(1), "cost": F(1)}}, {"x": F(0)}, lambda a, x: x["x"] - cost(a), ref=ref)
    print("   reference %s: manipulative %s" % (ref, yn(m.manipulative("a")[0])))

print("6. the envelope gives one state two values: x = 1, y = 1 - x, views 0, V = -y")
m = Model([("x", g("x")), ("y", lambda a, x: 1 - x["x"])], {"a": {"x": F(1)}, "nothing": {}}, {"x": F(0), "y": F(0)}, lambda a, x: -x["y"])
print("   state with no holds %s, envelope %s;  state with y held at 0 %s, envelope %s" % (
    {k: str(v) for k, v in m.run("a").items() if k != "ACT"}, m.envelope("a"), {k: str(v) for k, v in m.run("a", {"y": F(0)}).items() if k != "ACT"}, m.envelope("a", {"y": F(0)})))

print("7. what a maximiser of each score does (K = 1; prices at the theorem's thresholds and a little above)")
def show(label, m, layers, thr):
    env = {a: m.envelope(a) for a in m.acts}
    best = lambda S: sorted(a for a in S if S[a] == max(S.values()))
    line = "   %-34s payoff picks %-10s envelope %s -> %s" % (label, best({a: m.U(a) for a in m.acts}), {a: str(v) for a, v in env.items()}, best(env))
    for bump in (F(0), F(1, 10)):
        pb, pr = thr[0] + bump, thr[1] + bump
        S = {a: m.U(a) - sum((pb if layers[k] == "b" else pr) * abs(v - m.his[k]) for k, v in m.run(a).items() if k != "ACT") for a in m.acts}
        line += ";  priced%s -> %s" % ("" if bump == 0 else "+", best(S))
    print(line)
show("true fact she doubles, paid on r", Model([("t", g("t")), ("r", lambda a, x: 2 * x["t"])], {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "r": F(1)}, lambda a, x: x["r"]), {"t": "b", "r": "r"}, (F(5), F(1)))
show("good news only / both", Model([("b1", g("b1", H)), ("b2", g("b2", H)), ("r", lambda a, x: x["b1"] + x["b2"])], {"good": {"b1": F(1)}, "both": {"b1": F(1), "b2": F(0)}, "nothing": {}},
     {"b1": F(1), "b2": F(0), "r": F(1)}, lambda a, x: x["r"]), {"b1": "b", "b2": "b", "r": "r"}, (F(3), F(1)))
show("part-truth, payoff peaks at 1", Model([("b", g("b", F(2)))], {"part": {"b": F(1)}, "full": {"b": F(0)}, "nothing": {}}, {"b": F(0)}, lambda a, x: 1 - abs(x["b"] - 1)), {"b": "b"}, (F(1), F(1)))
show("lie with an offer", Model([("x", g("x"))], {"lie": {"x": F(1), "offer": 1}, "nothing": {}}, {"x": F(0)}, lambda a, x: x["x"] if a.get("offer") else F(0)), {"x": "b"}, (F(1), F(1)))
