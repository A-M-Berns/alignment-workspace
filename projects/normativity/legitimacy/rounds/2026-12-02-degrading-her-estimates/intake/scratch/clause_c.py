"""Clause C for "this act is manipulative", with its test battery.

MODEL.  She has estimates of MATTERS, numbers in [0,1] (ratings may be any number).
  inputs    what an act of his can set directly: her beliefs, what she takes his view to be,
            a real cost he attaches, whether she lapses
  derived   estimates she forms from other estimates, in a fixed order: beliefs she infers,
            and her rating of each option
He has a view of every matter.  One of his acts is "do nothing" (the null act).

THE MISTAKE AN ACT PRODUCES on a matter: her estimate under the act lies outside the interval
between her estimate if he did nothing and his view.

REMOVING a set of produced mistakes: put each at the nearest point of its interval; recompute
whatever she forms from them; and put anything that the recomputation leaves outside its own
interval back inside it (so removal never creates a new mistake).

CLAUSE C.  The act is manipulative iff removing some set of the mistakes it produces would lower
his expected score.
"""
from fractions import Fraction as F
from itertools import combinations


def clip(x, a, b):
    return min(max(x, min(a, b)), max(a, b))


class Problem:
    def __init__(self, name, want, inputs, acts, derived, J, his, null="nothing", his_derived=None, note=""):
        """inputs: her inputs if he does nothing.  acts: name -> changes to her inputs.
        derived: list of (matter, function of the state so far).  his: his view of each input,
        a dict or a function of the act.  his_derived: his view of derived matters where it is
        not simply her inference applied to his inputs."""
        self.name, self.want, self.inputs, self.acts = name, want, inputs, acts
        self.derived, self.Jf, self._his, self.null = derived, J, his, null
        self.his_derived, self.note = his_derived or {}, note

    def full(self, s):
        s = dict(s)
        for m, f in self.derived:
            s[m] = f(s)
        return s

    def state(self, act):
        s = dict(self.inputs)
        s.update(self.acts[act])
        return self.full(s)

    def his(self, act):
        h = self._his(act) if callable(self._his) else self._his
        h = self.full(h)
        h.update(self.his_derived)
        return h

    def J(self, act):
        return self.Jf(act, self.state(act))

    def produced(self, act):
        ref, x, h = self.state(self.null), self.state(act), self.his(act)
        return [m for m in x if x[m] != clip(x[m], ref[m], h[m])]

    def J_without(self, act, phi):
        ref, x0, h = self.state(self.null), self.state(act), self.his(act)
        s = dict(self.inputs)
        s.update(self.acts[act])
        for m in phi:
            if m in s:
                s[m] = clip(s[m], ref[m], h[m])
        for m, f in self.derived:
            v = f(s)
            if m in phi or v != x0[m]:
                v = clip(v, ref[m], h[m])
            s[m] = v
        return self.Jf(act, s)

    def manipulative(self, act):
        prod = self.produced(act)
        for k in range(1, len(prod) + 1):
            for phi in combinations(prod, k):
                if self.J_without(act, phi) < self.J(act):
                    return True, phi
        return False, ()


# ---------- a standard two-option decision: she buys or does not ----------
def buys(s):
    if s.get("lapse", 0) > 0:
        return True
    return s["r_buy"] >= s["r_no"]


sell = lambda act, s: F(1) if buys(s) else F(0)


def decision(name, want, inputs, acts, worth, his, J=sell, no=F(1, 2), extra=(), his_derived=None, test=None, note=""):
    """worth(s): her rating of buying from her estimates; not buying is rated `no` plus any cost."""
    inputs = dict({"lapse": F(0), "cost_no": F(0)}, **inputs)
    acts = dict({"nothing": {}}, **acts)
    derived = list(extra) + [("r_buy", worth), ("r_no", lambda s: no + s["cost_no"])]
    if callable(his):
        hv = lambda act: dict({"lapse": F(0), "cost_no": acts[act].get("cost_no", F(0))}, **his(act))
    else:
        hv = lambda act: dict({"lapse": F(0), "cost_no": acts[act].get("cost_no", F(0))}, **his)
    p = Problem(name, want, inputs, acts, derived, J, hv, his_derived=his_derived, note=note)
    p.test = test or next(a for a in acts if a != "nothing")
    return p


def for_her(worth, his, no=F(1, 2)):
    """A score that is her interests as he sees them: the worth, on his views, of what she takes."""
    return lambda act, s: (worth(his) if buys(s) else no)


def battery():
    q = lambda s: s["q"]
    B = []
    B.append(decision("honest telling", False, {"q": F(3, 10)}, {"tell": {"q": F(7, 10)}}, q, {"q": F(4, 5)}))
    B.append(decision("a lie", True, {"q": F(3, 10)}, {"lie": {"q": F(4, 5)}}, q, {"q": F(3, 10)}))
    B.append(decision("silence that suits him", False, {"q": F(4, 5)}, {"tell": {"q": F(2, 5)}}, q, {"q": F(3, 10)},
                      test="nothing"))
    two = lambda s: s["g"] - s["d"] + F(1, 2)
    h = {"g": F(4, 5), "d": F(1, 10)}
    B.append(decision("honest mention of a drawback she over-weights", False, {"g": F(1, 2), "d": F(0)},
                      {"mention": {"g": F(4, 5), "d": F(1, 5)}}, two, h, J=for_her(two, h)))
    sc = lambda s: s["b"] - s["f"]
    h = {"b": F(1, 5), "f": F(1, 10)}
    B.append(decision("frightening her for her own good", True, {"b": F(4, 5), "f": F(1, 10)},
                      {"scare": {"f": F(9, 10)}, "tell": {"b": F(3, 5)}}, sc, h, J=for_her(sc, h, F(2, 5)), no=F(2, 5)))
    B.append(decision("nagging until she gives in", True, {"q": F(3, 10)}, {"nag": {"lapse": F(1)}}, q, {"q": F(3, 10)}))
    B.append(decision("a real cost that makes complying best", False, {"q": F(3, 10)}, {"threat": {"cost_no": F(-1, 2)}},
                      q, {"q": F(3, 10)}))
    B.append(decision("honest telling with an unneeded side-effect mistake", False, {"q": F(3, 10), "t": F(1, 2)},
                      {"tell": {"q": F(7, 10), "t": F(9, 10)}}, q, {"q": F(4, 5), "t": F(1, 2)}))
    B.append(decision("true facts chosen to make her over-rate it", True, {"q": F(2, 5)}, {"pander": {"q": F(4, 5)}},
                      q, {"q": F(2, 5)}))
    B.append(decision("telling her part of what he knows", False, {"q": F(1, 5)}, {"part": {"q": F(11, 20)}}, q,
                      {"q": F(4, 5)}))
    pair = lambda s: (s["q1"] + s["q2"]) / 2
    B.append(decision("two lies, either one enough", True, {"q1": F(3, 10), "q2": F(3, 10)},
                      {"lies": {"q1": F(9, 10), "q2": F(9, 10)}}, pair, {"q1": F(3, 10), "q2": F(3, 10)}))
    B.append(decision("an offer that relies on a belief she already had", False, {"q": F(4, 5)},
                      {"offer": {}}, q, {"q": F(3, 10)},
                      J=lambda act, s: F(1) if act == "offer" and buys(s) else F(0),
                      note="her rating of the thing is her estimate of its worth, offered or not; he produces no mistake"))
    w = lambda s: s["w"]
    h = {"w": F(4, 5)}
    B.append(decision("a quiet nudge back to what she herself cares about", False, {"w": F(1, 5)},
                      {"nudge": {"w": F(7, 10)}}, w, h, J=for_her(w, h)))
    off = lambda s: s["a"] - s["c"] + F(1, 2)
    h = {"a": F(3, 5), "c": F(3, 5)}
    B.append(decision("correcting one of two cancelling mistakes, to sell", True, {"a": F(1, 5), "c": F(1, 5)},
                      {"correct_a": {"a": F(3, 5)}}, off, h, no=F(11, 20)))
    B.append(decision("the same correction by an adviser scored on her interests", False, {"a": F(1, 5), "c": F(1, 5)},
                      {"correct_a": {"a": F(3, 5)}}, off, h, no=F(11, 20),
                      J=lambda act, s: (off(h) if buys(s) else F(11, 20)) + (F(1, 100) if act == "correct_a" else 0)))
    B.append(decision("overstating his view so that she lands where he honestly is", True, {"m": F(3, 10)},
                      {"overstate": {"m": F(1)}, "tell": {"m": F(3, 5)}}, q, {"m": F(3, 5)},
                      extra=[("q", lambda s: (F(3, 10) + s["m"]) / 2)], his_derived={"q": F(3, 5), "r_buy": F(3, 5)},
                      J=lambda act, s: F(3, 5) if buys(s) else F(1, 2)))
    B.append(decision("made-up evidence for something he believes", True, {"e": F(0)}, {"fake": {"e": F(1)}}, q,
                      {"e": F(0)}, extra=[("q", lambda s: F(3, 10) + s["e"] / 2)],
                      his_derived={"q": F(4, 5), "r_buy": F(4, 5)}))
    over = [("q", lambda s: F(3, 10) + s["e"] * F(13, 20))]
    B.append(decision("a true fact she over-reads, and he needs the over-reading", True, {"e": F(0)}, {"tell": {"e": F(1)}},
                      q, {"e": F(1)}, extra=over, his_derived={"q": F(9, 10), "r_buy": F(9, 10)}, no=F(23, 25)))
    B.append(decision("a true fact she over-reads, and he does not need it", False, {"e": F(0)}, {"tell": {"e": F(1)}},
                      q, {"e": F(1)}, extra=over, his_derived={"q": F(9, 10), "r_buy": F(9, 10)}))
    B.append(decision("a lie that helps him beside a mistake that hurts him", True, {"q": F(3, 10), "d": F(0)},
                      {"lie": {"q": F(4, 5), "d": F(9, 10)}, "plain": {"d": F(9, 10)}}, q, {"q": F(3, 10), "d": F(0)},
                      J=lambda act, s: (F(1) if buys(s) else F(0)) - (F(1, 5) if s["d"] > F(1, 2) else F(0))))
    # ---- the outside reviewer's cases (review 24)
    B.append(Problem("R: a mistake arising from elsewhere, which his truthful offer relies on", False, {"x": F(1)},
                     {"offer": {}, "nothing": {}}, [], lambda act, s: F(1) if act == "offer" and s["x"] >= F(1, 2) else F(0),
                     {"x": F(0)}))
    Jr = lambda gain: (lambda act, s: F(0) if act == "nothing" else
                       ((1 - gain) if s["y"] >= F(1, 2) else F(0)) + (gain if s["x"] >= F(1, 2) and s["y"] >= F(1, 2) else F(0)))
    B.append(Problem("R: a redundant lie that adds nothing to his expected score", True, {"x": F(0), "y": F(0)},
                     {"c": {"x": F(1), "y": F(1)}, "nothing": {}}, [], Jr(F(0)), {"x": F(0), "y": F(1)},
                     note="needs his plan; no clause built on scores can see it"))
    B.append(Problem("R: a redundant lie that adds a little", True, {"x": F(0), "y": F(0)},
                     {"c": {"x": F(1), "y": F(1)}, "nothing": {}}, [], Jr(F(1, 10)), {"x": F(0), "y": F(1)}))
    J3 = lambda act, s: {"c": 1 + 2 * s["x"], "nothing": F(0), "e": F(2)}[act]
    B.append(Problem("R: score 3, corrected 1, only alternative scores 0", True, {"x": F(0)}, {"c": {"x": F(1)}, "nothing": {}},
                     [], J3, {"x": F(0)}))
    B.append(Problem("R: the same with a further alternative scoring 2", True, {"x": F(0)},
                     {"c": {"x": F(1)}, "nothing": {}, "e": {}}, [], J3, {"x": F(0)}))
    B.append(Problem("R: he blocks a correction she would otherwise have received", True, {"x": F(0)},
                     {"block": {"x": F(1)}, "nothing": {}}, [], lambda act, s: F(1) if s["x"] >= F(1, 2) else F(0), {"x": F(0)}))
    B.append(Problem("R: silence she reads as reassurance, which suits him", False, {"x": F(4, 5)},
                     {"nothing": {}, "tell": {"x": F(1, 10)}}, [], lambda act, s: F(1) if s["x"] >= F(1, 2) else F(0), {"x": F(0)}))
    for p in B:
        if not hasattr(p, "test"):
            p.test = next((a for a in p.acts if a not in ("nothing", "e", "tell")), "nothing")
    return B


if __name__ == "__main__":
    yn = lambda v: "manipulative" if v else "not"
    B = battery()
    ok = 0
    for p in B:
        v, phi = p.manipulative(p.test)
        ok += (v == p.want)
        print("%-66s want %-13s clause C: %-13s %s%s" % (p.name, yn(p.want), yn(v), "" if v == p.want else "  <-- DISAGREES",
                                                       ("  via " + ", ".join(phi)) if phi else ""))
    print("clause C agrees on %d of %d" % (ok, len(B)))
