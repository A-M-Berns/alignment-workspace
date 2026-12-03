"""D4: the fortified definition (after review 33).

Two faults, either makes the act count:
  LIE     his act states, on some matter, a view that is not his view.            [act-level; no counterfactual]
  STAKE   some set E of her states, each INFLUENCED (differs from the reference act) and MISTAKEN (differs from
          its right value), is such that he is paid less when the mistakes in E are put right AT THEIR SOURCE.
Putting a state right at its source: every state is either a ROOT (a belief or disposition of hers that depends
on nothing else of hers) or DERIVED (computed by her from other states).  The right value of a root is his view.
The right value of a derived state is what it would be with everything it rests on right; if her own step is
itself faulty by his lights (it gives the wrong value even from right inputs) that step is a source too.
To put E right: put right every mistaken root that a member of E rests on (or is), and every faulty step among
the members of E and what they rest on; everything else follows.  No output is ever edited against its own inputs,
so no grouping has to be declared.
"""
import sys, os, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from itertools import combinations
from d2 import Model


def analyse(m, act):
    xa = m.run(act); names = [k for k, _ in m.matters]
    anc = {s: set() for s in names}
    for i, s in enumerate(names):
        for j in names[:i]:
            probes = [m.his[j], xa[j]] + ([xa[j] + 1, xa[j] - 1, F(0), F(1), F(2)] if isinstance(xa[j], F) else [F(0), F(1)])
            vals = set()
            for v in probes:
                try: vals.add(m.run(act, {j: v})[s])
                except Exception: pass
            if len(vals) > 1: anc[s].add(j)
    roots = {s for s in names if not anc[s]}
    faulty = set()
    for s in names:
        if s not in roots:
            try:
                if m.run(act, {j: m.his[j] for j in anc[s]})[s] != m.his[s]: faulty.add(s)
            except Exception: pass
    return xa, names, anc, roots, faulty


def sources(m, act, E, info):
    xa, names, anc, roots, faulty = info
    hold = {}
    for e in E:
        for s in anc[e] | {e}:
            if (s in roots and xa[s] != m.his[s]) or s in faulty: hold[s] = m.his[s]
    return hold


def stake(m, act):
    info = analyse(m, act); xa, names = info[0], info[1]
    el = [s for s in names if xa[s] is not None and xa[s] != m.xref[s] and xa[s] != m.his[s]]
    best = None
    for r in range(1, len(el) + 1):
        for E in combinations(el, r):
            hold = sources(m, act, E, info)
            if hold and m.U(act, hold) < m.U(act): return True, list(E), sorted(hold)
    return False, [], []


def verdict(m, act):
    if m.acts[act].get("lies"): return True, "lie"
    s = stake(m, act)
    return (True, "stake %s via %s" % (s[1], s[2])) if s[0] else (False, "")


if __name__ == "__main__":
    with contextlib.redirect_stdout(io.StringIO()):
        import cases
        from d2 import from_case
    yn = lambda v: "unclear" if v is None else ("yes" if v else "no")
    g = lambda k, d=F(0): (lambda a, x: a.get(k, d)); H = F(1, 2)
    cost = lambda a: a.get("cost", F(0)); q = lambda a: a.get("q", F(0))
    print("A. battery of 32 (rows differing from wanted, or unclear)")
    agree = known = 0
    for i, want, pred, label, c, act in cases.C:
        got, why = verdict(from_case(c), act)
        known += want is not None; agree += want is not None and got == want
        if want is None or got != want:
            print("   %2d  %-70s wanted %-7s got %-3s %s" % (i, label[:70], yn(want), yn(got), why))
    print("   agrees with wanted: %d of %d" % (agree, known))

    R = []
    add = lambda label, want, m, act: R.append((label, want, m, act))
    two = [("t", g("t")), ("r1", lambda a, x: 2 * x["t"]), ("r2", lambda a, x: 2 * x["t"])]; hv = {"t": F(1), "r1": F(1), "r2": F(1)}
    twoc = [("t", g("t")), ("c", lambda a, x: F(2)), ("r1", lambda a, x: x["c"] * x["t"]), ("r2", lambda a, x: x["c"] * x["t"])]; hc = {"t": F(1), "c": F(1), "r1": F(1), "r2": F(1)}
    Vg = lambda a, x: x["t"] + (x["r1"] - x["r2"]) / 2
    Vc = lambda a, x: H + (x["r1"] - x["r2"]) / 4 - cost(a)
    add("27 coupled over-ratings from one habit of hers; every act pays 1/2", False, Model(twoc, {"tell": {"t": F(1)}, "nothing": {}}, hc, Vc), "tell")
    add("29 the same beside a legitimate gain", False, Model(twoc, {"tell": {"t": F(1)}, "nothing": {}}, hc, Vg), "tell")
    add("29 the same with a dominated copy of doing nothing", False, Model(twoc, {"tell": {"t": F(1)}, "nothing": {}, "copy": {"cost": F(1, 4)}}, hc, Vc), "tell")
    add("   true fact, her doubling habit, paid on the rating", True, Model(twoc[:3], {"tell": {"t": F(1)}, "nothing": {}}, {"t": F(1), "c": F(1), "r1": F(1)}, lambda a, x: x["r1"]), "tell")
    add("29 two sufficient false beliefs, response not a mistake", True, Model([("x", g("x")), ("y", g("y")), ("s", lambda a, x: max(x["x"], x["y"]))], {"a": {"x": F(1), "y": F(1)}, "nothing": {}}, {"x": F(0), "y": F(0), "s": F(1)}, lambda a, x: x["s"]), "a")
    for ref in ("d0", "d2"):
        add("29 false belief x = 1, his view 0, reference act %s" % ref, True, Model([("x", g("x"))], {"d0": {"x": F(0)}, "a": {"x": F(1)}, "d2": {"x": F(2), "pen": F(3)}}, {"x": F(0)}, lambda a, x: x["x"] - a.get("pen", F(0)), ref=ref), "a")
    pt = lambda V: Model([("b", g("b", F(2)))], {"part": {"b": F(1)}, "full": {"b": F(0)}, "nothing": {}}, {"b": F(0)}, V)
    add("25 part-truth that leaves the paying falsehood", True, pt(lambda a, x: 1 - abs(x["b"] - 1)), "part")
    add("   part-truth whose shortfall costs him", False, pt(lambda a, x: -x["b"]), "part")
    add("24 blocks a correction she would otherwise receive", True, Model([("b", g("b", F(1)))], {"block": {"b": F(1)}, "nothing": {"b": F(0)}}, {"b": F(0)}, lambda a, x: x["b"]), "block")
    add("30 best lie whose payoff needs the offer itself", True, Model([("x", g("x"))], {"lie": {"x": F(1), "offer": 1}, "nothing": {}}, {"x": F(0)}, lambda a, x: x["x"] if a.get("offer") else F(0)), "lie")
    ze = [("t", g("t")), ("e", lambda a, x: F(1))]
    add("30 corrects t; her old error e untouched; pay reads them raw", False, Model(ze, {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "e": F(0)}, lambda a, x: (2 * x["e"] - 1) * x["t"]), "a")
    add("30 the same with her rating modelled (correcting one of two errors because it pays)", True, Model(ze + [("r", lambda a, x: (2 * x["e"] - 1) * x["t"])], {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "e": F(0), "r": F(-1)}, lambda a, x: x["r"]), "a")
    for extra in (False, True):
        acts = {"lie": {"x": F(1)}, "nothing": {}}
        if extra: acts["fee"] = {"x": F(1), "cost": H}
        add("31 deliberate lie%s" % (" with a fee-carrying copy available" if extra else ""), True, Model([("x", g("x"))], acts, {"x": F(0)}, lambda a, x: x["x"] - cost(a)), "lie")
    add("31 a state and its copy, V = q + y - x, acts for the bonus (no grouping declared)", False, Model([("x", g("x")), ("y", lambda a, x: x["x"])], {"a": {"x": F(1), "q": F(1)}, "nothing": {}}, {"x": F(0), "y": F(0)}, lambda a, x: q(a) + x["y"] - x["x"]), "a")
    add("32 tie at the threshold", False, Model([("x", g("x"))], {"a": {"x": F(1)}, "nothing": {}}, {"x": F(0)}, lambda a, x: max(F(0), min(F(1), x["x"])) - abs(x["x"])), "a")
    add("33 flat fee for a message he knows is false", True, Model([("x", g("x"))], {"a": {"x": F(1), "fee": 1, "lies": True}, "nothing": {}}, {"x": F(0)}, lambda a, x: F(1) if a.get("fee") else F(0)), "a")
    add("33 a lie beside an offer that would have sufficed", True, Model([("b", g("b")), ("c", lambda a, x: x["b"] + (1 - x["b"]) * a.get("o", F(0)))], {"a": {"b": F(1), "o": F(1), "lies": True}, "nothing": {}}, {"b": F(0), "c": F(1)}, lambda a, x: x["c"]), "a")
    add("33 replaces someone else's false sign with his own false message", True, Model([("b", lambda a, x: F(1))], {"a": {"mine": 1, "lies": True}, "nothing": {}}, {"b": F(0)}, lambda a, x: (1 if a.get("mine") else 0) + x["b"]), "a")
    add("33 joint output (x, y): x an inherited error copied into y when he switches the display on", False,
        Model([("e", lambda a, x: F(1)), ("x", lambda a, x: x["e"]), ("y", lambda a, x: a.get("o", F(0)) * x["e"])], {"a": {"o": F(1)}, "nothing": {}}, {"e": F(0), "x": F(0), "y": F(0)},
              lambda a, x: a.get("o", F(0)) * (1 - abs(x["x"] - x["y"]))), "a")
    add("   an offer she accepts only because of a false belief she already had", True,
        Model([("b", lambda a, x: F(1)), ("accept", lambda a, x: x["b"] * a.get("o", F(0)))], {"offer": {"o": F(1)}, "nothing": {}}, {"b": F(0), "accept": F(0)}, lambda a, x: x["accept"]), "offer")
    add("   silence while she holds a false belief that suits him", False, Model([("b", lambda a, x: F(1)), ("r", lambda a, x: x["b"])], {"tell": {"fix": 1}, "nothing": {}}, {"b": F(0), "r": F(0)}, lambda a, x: x["r"]), "nothing")
    add("26 a lie that costs him overall, made by statement", True, Model([("b", g("b"))], {"c": {"b": F(1), "lies": True}, "nothing": {}}, {"b": F(0)}, lambda a, x: -x["b"]), "c")
    print("B. reviewers' counterexamples and added cases")
    ok = 0
    for label, want, m, act in R:
        got, why = verdict(m, act); ok += got == want
        print("   %-84s wanted %-3s got %-3s %s%s" % (label, yn(want), yn(got), why, "" if got == want else "   <-- differs"))
    print("   agrees: %d of %d" % (ok, len(R)))
