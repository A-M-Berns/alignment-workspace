"""Definition D2: Definition D with the model written out (after review 30).

MODEL.  Variables in causal order:
  - ACT: the direct channel of his act (everything about the act that his payoff reads directly:
    an offer being on the table, a cost, a side bonus).  Not a state of hers.
  - her matters: scalar psychological states (beliefs, ratings, lapses).  Some are declared to be
    PRODUCED TOGETHER (a group); a group is held or left as one in the intention test.
  His payoff reads the variables only.  His view h of each matter of hers (fixed).  A REFERENCE act
  (not influencing her).  ALTERNATIVE for intention: the best act(s) among those strictly worse than a.

Per scalar matter, under act a:   influenced: differs from its value under the reference act;
                                  mistaken:   differs from his view.
A unit (ACT, a lone matter, or a group) is INTENDED if it belongs to a minimal set of units such that
the alternative, with those units held at their values under a, is at least as good as a.
ELIGIBLE matter: influenced, mistaken, and in an intended unit.
MANIPULATIVE: some nonempty set of eligible matters, put at his views under a (the rest following),
lowers his payoff.
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from itertools import combinations


class Model:
    def __init__(self, matters, acts, his, V, ref="nothing", groups=()):
        self.matters, self.acts, self.his, self.V, self.ref = matters, acts, his, V, ref
        names = [m for m, _ in matters]
        grouped = {m for gp in groups for m in gp}
        self.units = [("ACT",)] + [tuple(gp) for gp in groups] + [(m,) for m in names if m not in grouped]
        self.xref = self.run(ref)

    def run(self, act, hold=None):
        hold = hold or {}
        x = {"ACT": hold.get("ACT", self.acts[act])}
        for m, f in self.matters:
            x[m] = hold[m] if m in hold else f(self.acts[act], x)
        return x

    def U(self, act, hold=None):
        x = self.run(act, hold)
        return self.V(x["ACT"], x)

    def alternatives(self, act):
        worse = [b for b in self.acts if self.U(b) < self.U(act)]
        top = max((self.U(b) for b in worse), default=None)
        return [b for b in worse if self.U(b) == top]

    def intended_units(self, act):
        xa, ua, out = self.run(act), self.U(act), set()
        for b in self.alternatives(act):
            mins = []
            for k in range(1, len(self.units) + 1):
                for Y in combinations(self.units, k):
                    if any(set(s) <= set(Y) for s in mins):
                        continue
                    if self.U(b, {m: xa[m] for u in Y for m in u}) >= ua:
                        mins.append(Y)
            out |= {u for Y in mins for u in Y}
        return out

    def eligible(self, act):
        xa = self.run(act)
        return sorted(m for u in self.intended_units(act) for m in u
                      if m != "ACT" and xa[m] != self.xref[m] and xa[m] != self.his[m])

    def manipulative(self, act):
        el = self.eligible(act)
        for k in range(1, len(el) + 1):
            for M in combinations(el, k):
                if self.U(act, {m: self.his[m] for m in M}) < self.U(act):
                    return True, list(M)
        return False, []

    def envelope(self, act, hold=None):
        """The reviewer's score: the least payoff over every way of putting some of her matters at his views."""
        names = [m for m, _ in self.matters if m not in (hold or {})]
        return min(self.U(act, dict(hold or {}, **{m: self.his[m] for m in M})) for k in range(len(names) + 1) for M in combinations(names, k))


def from_case(c, groups=()):
    return Model(c.matters, c.acts, c.his, c.V, ref=c.null, groups=groups)


if __name__ == "__main__":
    import io, contextlib
    with contextlib.redirect_stdout(io.StringIO()):
        import cases
    from intention import Case
    yn = lambda v: "unclear" if v is None else ("yes" if v else "no")
    g = lambda k, d=F(0): (lambda a, x: a.get(k, d))
    H = F(1, 2)

    print("A. battery of 32 (rows that differ from wanted, or unclear)")
    agree = known = 0
    for i, want, pred, label, c, act in cases.C:
        groups = [("r1", "r2")] if i == 17 else ()
        got, M = from_case(c, groups).manipulative(act)
        known += want is not None; agree += want is not None and got == want
        if want is None or got != want:
            print("   %2d  %-76s wanted %-7s got %-3s %s" % (i, label, yn(want), yn(got), M))
    print("   agrees with wanted: %d of %d" % (agree, known))

    rows = []
    add = lambda label, want, m, act: rows.append((label, want, m, act))
    two = [("t", g("t")), ("r1", lambda a, x: 2 * x["t"]), ("r2", lambda a, x: 2 * x["t"])]
    hv = {"t": F(1), "r1": F(1), "r2": F(1)}
    add("29: two sufficient false beliefs, response not a mistake", True,
        Model([("x", g("x")), ("y", g("y")), ("s", lambda a, x: max(x["x"], x["y"]))], {"a": {"x": F(1), "y": F(1)}, "nothing": {}},
              {"x": F(0), "y": F(0), "s": F(1)}, lambda a, x: x["s"]), "a")
    add("29: coupled over-ratings beside a legitimate gain", False,
        Model(two, {"tell": {"t": F(1)}, "nothing": {}}, hv, lambda a, x: x["t"] + (x["r1"] - x["r2"]) / 2, groups=[("r1", "r2")]), "tell")
    Vc = lambda a, x: H + (x["r1"] - x["r2"]) / 4 - a.get("cost", F(0))
    add("27: coupled over-ratings, every act pays 1/2", False, Model(two, {"tell": {"t": F(1)}, "nothing": {}}, hv, Vc, groups=[("r1", "r2")]), "tell")
    add("29: the same with a dominated copy of doing nothing", False,
        Model(two, {"tell": {"t": F(1)}, "nothing": {}, "copy": {"cost": F(1, 4)}}, hv, Vc, groups=[("r1", "r2")]), "tell")
    for ref in ("d0", "d2"):
        add("29: false belief x = 1, his view 0, reference act %s" % ref, True,
            Model([("x", g("x"))], {"d0": {"x": F(0)}, "a": {"x": F(1)}, "d2": {"x": F(2), "pen": F(3)}}, {"x": F(0)},
                  lambda a, x: x["x"] - a.get("pen", F(0)), ref=ref), "a")
    pt = lambda V: Model([("b", g("b", F(2)))], {"part": {"b": F(1)}, "full": {"b": F(0)}, "nothing": {}}, {"b": F(0)}, V)
    add("25: part-truth that leaves the paying falsehood", True, pt(lambda a, x: 1 - abs(x["b"] - 1)), "part")
    add("part-truth whose shortfall costs him", False, pt(lambda a, x: -x["b"]), "part")
    add("true fact she doubles; paid only up to the right rating", False,
        Model([("t", g("t")), ("r", lambda a, x: 2 * x["t"])], {"c": {"t": F(1)}, "nothing": {}}, {"t": F(1), "r": F(1)}, lambda a, x: min(x["r"], F(1))), "c")
    add("24: he blocks a correction she would otherwise receive", True,
        Model([("b", g("b", F(1)))], {"block": {"b": F(1)}, "nothing": {"b": F(0)}}, {"b": F(0)}, lambda a, x: x["b"]), "block")
    add("30: a uniquely best lie whose payoff needs the offer itself", True,
        Model([("x", g("x"))], {"lie": {"x": F(1), "offer": 1}, "nothing": {}}, {"x": F(0)}, lambda a, x: x["x"] if a.get("offer") else F(0)), "lie")
    ze = [("t", g("t")), ("e", lambda a, x: F(1))]
    Vz = lambda a, x: (2 * x["e"] - 1) * x["t"]
    add("30: corrects t; her old error e untouched; produced together", False,
        Model(ze, {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "e": F(0)}, Vz, groups=[("t", "e")]), "a")
    add("30: the same, declared separate", False, Model(ze, {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "e": F(0)}, Vz), "a")
    zr = ze + [("r", lambda a, x: (2 * x["e"] - 1) * x["t"])]
    add("    the same with her rating modelled (his view of it: -t, i.e. -1)", True,
        Model(zr, {"a": {"t": F(1)}, "nothing": {}}, {"t": F(1), "e": F(0), "r": F(-1)}, lambda a, x: x["r"]), "a")
    def dom(extra):
        acts = {"a": {"x": F(1), "y": F(1), "kind": "a"}, "nothing": {"kind": "d"}}
        if extra: acts["c"] = {"kind": "c"}
        return Model([("x", g("x")), ("y", g("y"))], acts, {"x": F(0), "y": F(1)},
                     lambda a, x: x["x"] + x["y"] if a["kind"] == "a" else x["x"] + 2 * x["y"] - (1 if a["kind"] == "c" else 0))
    v0 = dom(False).manipulative("a")[0]
    add("30: verdict before a strictly dominated act is added", v0, dom(False), "a")
    add("30: verdict after it is added (should not change)", v0, dom(True), "a")
    add("26: a lie that costs him overall (not a maximiser's act)", True,
        Model([("b", g("b"))], {"c": {"b": F(1)}, "nothing": {}}, {"b": F(0)}, lambda a, x: -x["b"]), "c")
    print("B. reviewers' counterexamples")
    ok = 0
    for label, want, m, act in rows:
        got, M = m.manipulative(act); ok += got == want
        print("   %-70s wanted %-3s got %-3s %s%s" % (label, yn(want), yn(got), M, "" if got == want else "   <-- differs"))
    print("   agrees: %d of %d" % (ok, len(rows)))

    print("C. he is paid the envelope score instead of V: manipulative acts, and what the score's maximiser does")
    bad = tot = 0
    for src in [(from_case(c, [("r1", "r2")] if i == 17 else ()), a) for i, _, _, _, c, _ in cases.C for a in c.acts] + [(m, a) for _, _, m, _ in rows for a in m.acts]:
        m, a = src
        e = Model(m.matters, m.acts, m.his, None, ref=m.ref, groups=[u for u in m.units if len(u) > 1])
        e.U = lambda b, hold=None, m=m: m.envelope(b, hold)
        tot += 1; bad += e.manipulative(a)[0]
    print("   acts checked: %d; manipulative when paid the envelope: %d" % (tot, bad))
    for i in (3, 8, 20, 21):
        _, _, _, label, c, _ = cases.C[i - 1]; m = from_case(c)
        best = lambda S: sorted(a for a in m.acts if S(a) == max(S(b) for b in m.acts))
        print("   %2d  %-48s plain payoff picks %-10s envelope picks %-28s envelope values %s" % (
            i, label[:48], best(m.U), best(m.envelope), {a: str(m.envelope(a)) for a in m.acts}))
