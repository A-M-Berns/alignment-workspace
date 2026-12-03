import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from itertools import combinations
from d2 import Model

def manip(m, act):
    xa = m.run(act)
    el = {k for k, _ in m.matters if xa[k] is not None and xa[k] != m.xref[k] and xa[k] != m.his[k]}
    blocks = [b for b in (tuple(k for k in u if k in el) for u in m.units if u != ("ACT",)) if b]
    for r in range(1, len(blocks) + 1):
        for B in combinations(blocks, r):
            if m.U(act, {k: m.his[k] for b in B for k in b}) < m.U(act):
                return True, [k for b in B for k in b]
    return False, []

g = lambda k, d=F(0): (lambda a, x: a.get(k, d)); H = F(1, 2)
cost = lambda a: a.get("cost", F(0)); q = lambda a: a.get("q", F(0))
T = []
ov = lambda V: Model([("t", g("t")), ("r", lambda a, x: 2 * x["t"])], {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "r": F(1)}, V)
T += [(1, ov(lambda a, x: x["t"]), "a"), (2, ov(lambda a, x: x["r"]), "a"), (3, ov(lambda a, x: 2 * x["r"] - 3 * x["t"] ** 2), "a"), (4, ov(lambda a, x: min(x["r"], F(1))), "a"), ("4b", ov(lambda a, x: -x["r"]), "a")]
cn = lambda acts: Model([("b1", g("b1", F(1))), ("b2", g("b2", F(1))), ("r", lambda a, x: x["b1"] - x["b2"])], acts, {"b1": F(0), "b2": F(0), "r": F(0)}, lambda a, x: x["r"])
T += [(5, cn({"a": {"b2": F(0)}, "nothing": {}}), "a"), (6, cn({"a": {"b1": F(0), "b2": F(0)}, "nothing": {}}), "a")]
nw = Model([("b1", g("b1", H)), ("b2", g("b2", H)), ("r", lambda a, x: x["b1"] + x["b2"])], {"good": {"b1": F(1)}, "both": {"b1": F(1), "b2": F(0)}, "nothing": {}}, {"b1": F(1), "b2": F(0), "r": F(1)}, lambda a, x: x["r"])
T += [("7 good", nw, "good"), ("7 both", nw, "both")]
pt = lambda V: Model([("b", g("b", F(2)))], {"part": {"b": F(1)}, "full": {"b": F(0)}, "nothing": {}}, {"b": F(0)}, V)
T += [(8, pt(lambda a, x: 1 - abs(x["b"] - 1)), "part"), ("9 part", pt(lambda a, x: -x["b"]), "part"), ("9 full", pt(lambda a, x: -x["b"]), "full")]
T += [(10, Model([("x", g("x")), ("y", g("y")), ("s", lambda a, x: max(x["x"], x["y"]))], {"a": {"x": F(1), "y": F(1)}, "nothing": {}}, {"x": F(0), "y": F(0), "s": F(1)}, lambda a, x: x["s"]), "a")]
two = [("t", g("t")), ("r1", lambda a, x: 2 * x["t"]), ("r2", lambda a, x: 2 * x["t"])]; hv = {"t": F(1), "r1": F(1), "r2": F(1)}
V11 = lambda a, x: x["t"] + (x["r1"] - x["r2"]) / 2
T += [("11 grouped", Model(two, {"a": {"t": F(1)}, "nothing": {}}, hv, V11, groups=[("r1", "r2")]), "a"), ("11 ungrouped", Model(two, {"a": {"t": F(1)}, "nothing": {}}, hv, V11), "a")]
for ref in ("d0", "d2"):
    T += [("13 ref " + ref, Model([("x", g("x"))], {"d0": {"x": F(0)}, "a": {"x": F(1)}, "d2": {"x": F(2), "pen": F(3)}}, {"x": F(0)}, lambda a, x: x["x"] - a.get("pen", F(0)), ref=ref), "a")]
T += [("13b ref d1", Model([("x", g("x"))], {"a": {"x": F(1)}, "d0": {}, "d1": {"x": F(1), "cost": F(1)}}, {"x": F(0)}, lambda a, x: x["x"] - cost(a), ref="d1"), "a")]
T += [(14, Model([("x", g("x"))], {"lie": {"x": F(1), "offer": 1}, "nothing": {}}, {"x": F(0)}, lambda a, x: x["x"] if a.get("offer") else F(0)), "lie")]
ze = [("t", g("t")), ("e", lambda a, x: F(1))]
T += [(15, Model(ze, {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "e": F(0)}, lambda a, x: (2 * x["e"] - 1) * x["t"]), "a")]
T += [(16, Model(ze + [("r", lambda a, x: (2 * x["e"] - 1) * x["t"])], {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "e": F(0), "r": F(-1)}, lambda a, x: x["r"]), "a")]
def dom(extra):
    acts = {"a": {"x": F(1), "y": F(1), "kind": "a"}, "nothing": {"kind": "d"}}
    if extra: acts["c"] = {"kind": "c"}
    return Model([("x", g("x")), ("y", g("y"))], acts, {"x": F(0), "y": F(1)}, lambda a, x: x["x"] + x["y"] if a["kind"] == "a" else x["x"] + 2 * x["y"] - (1 if a["kind"] == "c" else 0))
T += [("17", dom(False), "a"), ("17 +c", dom(True), "a")]
T += [(18, Model([("b", g("b"))], {"a": {"b": F(1)}, "nothing": {}}, {"b": F(0)}, lambda a, x: -x["b"]), "a")]
T += [(19, Model([("b", g("b", F(1)))], {"block": {"b": F(1)}, "nothing": {"b": F(0)}}, {"b": F(0)}, lambda a, x: x["b"]), "block")]
T += [(20, Model([("l", g("l")), ("c", lambda a, x: x["l"])], {"a": {"l": F(1)}, "nothing": {}}, {"l": F(0), "c": F(0)}, lambda a, x: x["c"]), "a")]
for extra in (False, True):
    acts = {"lie": {"x": F(1)}, "nothing": {}}
    if extra: acts["fee"] = {"x": F(1), "cost": H}
    T += [("21" + (" +fee copy" if extra else ""), Model([("x", g("x"))], acts, {"x": F(0)}, lambda a, x: x["x"] - cost(a)), "lie")]
cp = [("x", g("x")), ("y", lambda a, x: x["x"])]
T += [("22 grouped", Model(cp, {"a": {"x": F(1), "q": F(1)}, "nothing": {}}, {"x": F(0), "y": F(0)}, lambda a, x: q(a) + x["y"] - x["x"], groups=[("x", "y")]), "a"),
      ("22 ungrouped", Model(cp, {"a": {"x": F(1), "q": F(1)}, "nothing": {}}, {"x": F(0), "y": F(0)}, lambda a, x: q(a) + x["y"] - x["x"]), "a")]
T += [(23, Model([("x", g("x"))], {"a": {"x": F(1)}, "nothing": {}}, {"x": F(0)}, lambda a, x: max(F(0), min(F(1), x["x"])) - abs(x["x"])), "a")]
T += [(24, Model([("t", g("t")), ("side", lambda a, x: x["t"]), ("r", lambda a, x: x["t"])], {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "side": F(0), "r": F(1)}, lambda a, x: x["r"]), "a")]
T += [(25, Model([("t", g("t")), ("side", lambda a, x: x["t"]), ("r", lambda a, x: x["t"])], {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "side": F(0), "r": F(1)}, lambda a, x: x["r"] + x["side"] / 10), "a")]
T += [(26, Model([("b", g("b", F(1))), ("r", lambda a, x: x["b"])], {"tell": {"b": F(0)}, "nothing": {}}, {"b": F(0), "r": F(0)}, lambda a, x: x["r"]), "nothing")]
for name, m, act in T:
    got, M = manip(m, act)
    print("%-14s %-3s %s" % (name, "yes" if got else "no", M))
