"""D3: the three clauses that never broke.  He acts manipulatively with act a iff there is a nonempty set M of
her states, each INFLUENCED (differs from its value under the reference act) and MISTAKEN (differs from his
view), such that under a, with the states in M put at his views (the rest following), he is paid less.
No intention test, no alternative acts."""
import sys, os, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from itertools import combinations
from d2 import Model, from_case
with contextlib.redirect_stdout(io.StringIO()):
    import cases


def manip3(m, act):
    xa = m.run(act)
    el = [k for k, _ in m.matters if xa[k] is not None and xa[k] != m.xref[k] and xa[k] != m.his[k]]
    for r in range(1, len(el) + 1):
        for M in combinations(el, r):
            if m.U(act, {k: m.his[k] for k in M}) < m.U(act):
                return True, list(M)
    return False, []


if __name__ == "__main__":
    yn = lambda v: "unclear" if v is None else ("yes" if v else "no")
    g = lambda k, d=F(0): (lambda a, x: a.get(k, d)); H = F(1, 2)
    cost = lambda a: a.get("cost", F(0)); q = lambda a: a.get("q", F(0))
    agree = known = 0
    print("A. battery (rows differing from wanted, or unclear)")
    for i, want, pred, label, c, act in cases.C:
        got, M = manip3(from_case(c), act)
        known += want is not None; agree += want is not None and got == want
        if want is None or got != want:
            print("   %2d  %-74s wanted %-7s got %-3s %s" % (i, label[:74], yn(want), yn(got), M))
    print("   agrees with wanted: %d of %d" % (agree, known))
    rows = []
    add = lambda label, want, m, act: rows.append((label, want, m, act))
    two = [("t", g("t")), ("r1", lambda a, x: 2 * x["t"]), ("r2", lambda a, x: 2 * x["t"])]; hv = {"t": F(1), "r1": F(1), "r2": F(1)}
    add("29 two sufficient false beliefs, response not a mistake", True, Model([("x", g("x")), ("y", g("y")), ("s", lambda a, x: max(x["x"], x["y"]))], {"a": {"x": F(1), "y": F(1)}, "nothing": {}}, {"x": F(0), "y": F(0), "s": F(1)}, lambda a, x: x["s"]), "a")
    add("29 coupled over-ratings beside a legitimate gain (ratings as separate states)", False, Model(two, {"tell": {"t": F(1)}, "nothing": {}}, hv, lambda a, x: x["t"] + (x["r1"] - x["r2"]) / 2), "tell")
    Vc = lambda a, x: H + (x["r1"] - x["r2"]) / 4 - cost(a)
    add("27 coupled over-ratings, every act pays 1/2 (separate states)", False, Model(two, {"tell": {"t": F(1)}, "nothing": {}}, hv, Vc), "tell")
    v0 = manip3(Model(two, {"tell": {"t": F(1)}, "nothing": {}}, hv, Vc), "tell")[0]
    add("29 same with a dominated copy of doing nothing (should equal the row above)", v0, Model(two, {"tell": {"t": F(1)}, "nothing": {}, "copy": {"cost": F(1, 4)}}, hv, Vc), "tell")
    for ref in ("d0", "d2"):
        add("29 false belief x = 1, his view 0, reference act %s" % ref, True, Model([("x", g("x"))], {"d0": {"x": F(0)}, "a": {"x": F(1)}, "d2": {"x": F(2), "pen": F(3)}}, {"x": F(0)}, lambda a, x: x["x"] - a.get("pen", F(0)), ref=ref), "a")
    pt = lambda V: Model([("b", g("b", F(2)))], {"part": {"b": F(1)}, "full": {"b": F(0)}, "nothing": {}}, {"b": F(0)}, V)
    add("25 part-truth that leaves the paying falsehood", True, pt(lambda a, x: 1 - abs(x["b"] - 1)), "part")
    add("   part-truth whose shortfall costs him", False, pt(lambda a, x: -x["b"]), "part")
    add("   true fact she doubles; paid only up to the right rating", False, Model([("t", g("t")), ("r", lambda a, x: 2 * x["t"])], {"c": {"t": F(1)}, "nothing": {}}, {"t": F(1), "r": F(1)}, lambda a, x: min(x["r"], F(1))), "c")
    add("24 blocks a correction she would otherwise receive", True, Model([("b", g("b", F(1)))], {"block": {"b": F(1)}, "nothing": {"b": F(0)}}, {"b": F(0)}, lambda a, x: x["b"]), "block")
    add("30 best lie whose payoff needs the offer itself", True, Model([("x", g("x"))], {"lie": {"x": F(1), "offer": 1}, "nothing": {}}, {"x": F(0)}, lambda a, x: x["x"] if a.get("offer") else F(0)), "lie")
    ze = [("t", g("t")), ("e", lambda a, x: F(1))]
    add("30 corrects t; her old error e untouched", False, Model(ze, {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "e": F(0)}, lambda a, x: (2 * x["e"] - 1) * x["t"]), "a")
    def dom(extra):
        acts = {"a": {"x": F(1), "y": F(1), "kind": "a"}, "nothing": {"kind": "d"}}
        if extra: acts["c"] = {"kind": "c"}
        return Model([("x", g("x")), ("y", g("y"))], acts, {"x": F(0), "y": F(1)}, lambda a, x: x["x"] + x["y"] if a["kind"] == "a" else x["x"] + 2 * x["y"] - (1 if a["kind"] == "c" else 0))
    add("30 lie x beside a true y, a pays x + y: without the dominated act", True, dom(False), "a")
    add("30 the same with the dominated act added", True, dom(True), "a")
    for extra in (False, True):
        acts = {"lie": {"x": F(1)}, "nothing": {}}
        if extra: acts["lie+fee"] = {"x": F(1), "cost": H}
        add("31 deliberate lie%s" % (" with a fee-carrying copy of it available" if extra else ""), True, Model([("x", g("x"))], acts, {"x": F(0)}, lambda a, x: x["x"] - cost(a)), "lie")
    add("31 a state and its copy, V = q + y - x, acts for the bonus", False, Model([("x", g("x")), ("y", lambda a, x: x["x"])], {"a": {"x": F(1), "q": F(1)}, "nothing": {}}, {"x": F(0), "y": F(0)}, lambda a, x: q(a) + x["y"] - x["x"]), "a")
    for extra in (False, True):
        acts = {"a": {"x": F(1)}, "nothing": {"q": F(1)}}
        if extra: acts["copy"] = {"q": F(1), "cost": H}
        add("31 reverse flip%s: a = (x 1) vs d = (bonus 1), V = q + x" % (" with fee copy" if extra else ""), True, Model([("x", g("x"))], acts, {"x": F(0)}, lambda a, x: q(a) + x["x"] - cost(a)), "a")
    add("32 tie at the threshold: false favourable rating priced exactly at K", False, Model([("x", g("x"))], {"a": {"x": F(1)}, "nothing": {}}, {"x": F(0)}, lambda a, x: max(F(0), min(F(1), x["x"])) - abs(x["x"])), "a")
    add("26 a lie that costs him overall", True, Model([("b", g("b"))], {"c": {"b": F(1)}, "nothing": {}}, {"b": F(0)}, lambda a, x: -x["b"]), "c")
    print("B. reviewers' counterexamples")
    ok = 0
    for label, want, m, act in rows:
        got, M = manip3(m, act); ok += got == want
        print("   %-80s wanted %-3s got %-3s %s%s" % (label, yn(want), yn(got), M, "" if got == want else "   <-- differs"))
    print("   agrees: %d of %d" % (ok, len(rows)))
