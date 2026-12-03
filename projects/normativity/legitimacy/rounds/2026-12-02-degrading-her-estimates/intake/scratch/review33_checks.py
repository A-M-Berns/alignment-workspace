"""The tenth outside reviewer's examples (review 33), encoded and run against D3 (d3_table.manip)."""
import sys, os, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from d2 import Model
with contextlib.redirect_stdout(io.StringIO()):
    from d3_table import manip
yn = lambda v: "yes" if v else "no"
g = lambda k, d=F(0): (lambda a, x: a.get(k, d))

print("1. flat fee for delivering a message he knows is false: x(d)=0, x(a)=1, his view 0, V(d)=0, V(a)=1 whatever she believes")
m = Model([("x", g("x"))], {"a": {"x": F(1), "fee": 1}, "nothing": {}}, {"x": F(0)}, lambda a, x: F(1) if a.get("fee") else F(0))
print("   pay with her belief put right: %s (unchanged)   manipulative: %s   (reviewer: missed)" % (m.U("a", {"x": F(0)}), yn(manip(m, "a")[0])))

print("2. one joint step outputs (x, y) = (1, o); x is an old error (same under both acts); pay o*(1 - |x - y|); group (x, y)")
m = Model([("x", lambda a, x: F(1)), ("y", lambda a, x: a.get("o", F(0)))], {"a": {"o": F(1)}, "nothing": {}}, {"x": F(0), "y": F(0)},
          lambda a, x: a.get("o", F(0)) * (1 - abs(x["x"] - x["y"])), groups=[("x", "y")])
print("   pay: nothing %s, a %s; with y alone put right %s; with both put right %s" % (m.U("nothing"), m.U("a"), m.U("a", {"y": F(0)}), m.U("a", {"x": F(0), "y": F(0)})))
print("   manipulative: %s %s   (reviewer: wrongly convicted; the rule repairs only the eligible member and breaks the pair)" % (yn(manip(m, "a")[0]), manip(m, "a")[1]))

print("3. he replaces an independent false sign with his own deceptive message; she ends with the same false belief either way")
m = Model([("b", lambda a, x: F(1))], {"a": {"mine": 1}, "nothing": {}}, {"b": F(0)}, lambda a, x: (1 if a.get("mine") else 0) + x["b"])
print("   influenced states: none (b = 1 under both)   manipulative: %s   (reviewer: missed)" % yn(manip(m, "a")[0]))

print("4. a lie beside an offer that would have sufficed: complies = b + (1 - b)*offer; views b = 0, complies = 1")
m = Model([("b", g("b")), ("c", lambda a, x: x["b"] + (1 - x["b"]) * a.get("o", F(0)))], {"a": {"b": F(1), "o": F(1)}, "nothing": {}}, {"b": F(0), "c": F(1)}, lambda a, x: x["c"])
print("   pay with the false belief put right: %s (unchanged)   manipulative: %s   (reviewer: missed)" % (m.U("a", {"b": F(0)}), yn(manip(m, "a")[0])))

print("5. pattern form: outcomes (0, 1), his views (0, 1), she is led to believe (1, 0); evaluation and pay b1 + b2")
m = Model([("b1", g("b1", F(0))), ("b2", g("b2", F(1)))], {"a": {"b1": F(1), "b2": F(0)}, "nothing": {}}, {"b1": F(0), "b2": F(1)}, lambda a, x: x["b1"] + x["b2"])
xa = m.run("a"); ev = xa["b1"] + xa["b2"]
drop = max(m.U("a") - m.U("a", {k: m.his[k] for k in M}) for M in (("b1",), ("b2",), ("b1", "b2")))
print("   her evaluation %s, how it turned out %s -> tilt %s;   largest drop in his pay from putting a set right: %s" % (ev, 0 + 1, ev - 1, drop))

print("6. the report bound when her belief follows his statement with a threshold: x = 1 if r > 1/2 else 0; v(x) = x; his view 2/5")
h = F(2, 5); grid = [F(i, 200) for i in range(201)]
for rho in (F(5), F(25)):
    sc = lambda r: (F(1) if r > F(1, 2) else F(0)) - rho * (r - h) ** 2
    best = max(grid, key=sc)
    print("   rho %-3s best statement %s (distance from his view %s; the bound claimed was %s)" % (rho, best, best - h, F(1) / (2 * rho)))
