"""The seventh outside reviewer's examples (review 30), encoded and run against Definition D."""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from intention import Case
from definition_d import manipulative_D

yn = lambda v: "yes" if v else "no"
g = lambda k, d=F(0): (lambda a, x: a.get(k, d))

print("1. a uniquely best lie whose payoff needs the act itself (he must make the offer): V(default, x) = 0, V(lie, x) = x")
c = Case([("x", g("x"))], {"lie": {"x": F(1), "offer": 1}, "nothing": {}}, {"x": F(0)}, lambda a, x: x["x"] if a.get("offer") else F(0))
print("   payoffs: nothing %s, lie %s; with her belief put right under the lie: %s" % (c.U("nothing"), c.U("lie"), c.U("lie", {"x": F(0)})))
print("   intended sets: %s;  manipulative: %s   (reviewer: missed)" % (c.intended("lie"), yn(manipulative_D(c, "lie")[0])))

print("2. one step yields (t, e); he corrects t; her error e was there already and is untouched; V = (2e - 1) t")
V = lambda a, x: (2 * x["z"][1] - 1) * x["z"][0]
c = Case([("z", lambda a, x: (a.get("t", F(0)), F(1)))], {"a": {"t": F(1)}, "nothing": {}}, {"z": (F(1), F(0))}, V)
print("   as one matter:  manipulative %s %s   (reviewer: wrongly convicted; he caused no mistake)" % (yn(manipulative_D(c, "a")[0]), manipulative_D(c, "a")[1]))
V2 = lambda a, x: (2 * x["e"] - 1) * x["t"]
c = Case([("t", g("t")), ("e", lambda a, x: F(1))], {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "e": F(0)}, V2)
print("   as two matters: manipulative %s" % yn(manipulative_D(c, "a")[0]))

print("3. a strictly dominated alternative changes the verdict: his views x = 0, y = 1")
def mk(extra):
    acts = {"a": {"x": F(1), "y": F(1), "kind": "a"}, "nothing": {"kind": "d"}}
    if extra: acts["c"] = {"kind": "c"}
    V = lambda a, x: x["x"] + x["y"] if a["kind"] == "a" else x["x"] + 2 * x["y"] - (1 if a["kind"] == "c" else 0)
    return Case([("x", g("x")), ("y", g("y"))], acts, {"x": F(0), "y": F(1)}, V)
for extra in (False, True):
    c = mk(extra)
    print("   %-26s intended sets %s;  manipulative: %s" % ("with the dominated act:" if extra else "two acts:", c.intended("a"), yn(manipulative_D(c, "a")[0])))

print("4. the sketched score with a coordinate box, two beliefs feeding one rating: b = (1, -1), r = b1 + b2, views 0, V = -|r|")
import itertools
def box_min(b):
    pts = [F(i, 4) for i in range(-4, 5)]
    seg = lambda v: [p for p in pts if min(v, 0) <= p <= max(v, 0)]
    return min(-abs(y1 + y2) for y1 in seg(b[0]) for y2 in seg(b[1]))
def box_min_consistent(b):
    return min(-abs(y1 + y2) for y1 in ([p for p in [F(i, 4) for i in range(-4, 5)] if min(b[0], 0) <= p <= max(b[0], 0)])
               for y2 in ([p for p in [F(i, 4) for i in range(-4, 5)] if min(b[1], 0) <= p <= max(b[1], 0)]))
print("   reviewer's reading (rating box taken separately from the belief box): before 0, after repairing b1: -1  -> falls")
print("   box over beliefs with the rating recomputed: before %s, after repairing b1: %s" % (box_min((F(1), F(-1))), box_min((F(0), F(-1)))))
