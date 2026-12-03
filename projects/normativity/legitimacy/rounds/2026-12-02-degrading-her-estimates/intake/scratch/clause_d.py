"""Clause D: every state at which his score is evaluated is one she could actually be in.

Same model as clause C.  Two changes, both forced by the second outside review:

1. REMOVAL IS ORDINARY CORRECTION.  Clause C, after correcting an input, also pushed whatever she
   infers from it back inside its interval.  That evaluates his score at a combination of
   estimates her own inference could never produce, and it both manufactured and hid benefits.
   Here:
     - a mistake on an INPUT is removed by putting the input at the nearest point of its
       interval and letting her infer what she infers;
     - a mistake on an INFERRED estimate (a belief she infers, or a rating) is removed by toning
       his act down, moving the inputs it changed back toward where they would be if he did
       nothing, just far enough that the inferred estimate is inside its interval.
2. WHAT HE CONVEYS.  Where she would have no estimate of a matter at all if he did nothing (what
   he conveys his view to be), the interval is the single point of his actual view: conveying
   anything else produces a mistake, however it compares with what she might have guessed.

The act is manipulative iff removing some set of the mistakes it produces lowers his expected score.
TIER 1 = the same test using mistakes on inputs only.  TIER 2 = it needs a mistake on an inferred estimate.
"""
from fractions import Fraction as F
from itertools import combinations
import clause_c
from clause_c import Problem, clip, battery, buys

STEPS = 100


class ProblemD(Problem):
    def interval(self, m, ref, h):
        return (h[m], h[m]) if ref[m] is None else (ref[m], h[m])

    def inside(self, v, m, ref, h):
        a, b = self.interval(m, ref, h)
        return v == clip(v, a, b)

    def produced(self, act, tier=2):
        ref, x, h = self.state(self.null), self.state(act), self.his(act)
        ms = [m for m in x if x[m] is not None and not self.inside(x[m], m, ref, h)]
        return [m for m in ms if tier == 2 or m in self.inputs]

    def J_without(self, act, phi):
        ref, h = self.state(self.null), self.his(act)
        s = dict(self.inputs)
        s.update(self.acts[act])
        for m in phi:
            if m in self.inputs:
                a, b = self.interval(m, ref, h)
                s[m] = clip(s[m], a, b)
        inferred = [m for m in phi if m not in self.inputs]
        if not inferred:
            return self.Jf(act, self.full(s))
        # tone down only the inputs these inferred estimates rest on
        anc = set()
        for m in inferred:
            anc |= self.rests_on(m, s)
        lams = {F(k, STEPS) for k in range(STEPS + 1)}
        for i in anc:                      # include the exact point where an input reaches his view
            n, v, hv = self.inputs[i], s[i], h[i]
            if n is not None and v != n:
                lam = (hv - n) / (v - n)
                if 0 < lam < 1:
                    lams.add(lam)
        for lam in sorted(lams, reverse=True):
            z = dict(s)
            for i in anc:
                n = self.inputs[i]
                z[i] = s[i] if (n is None and lam > 0) else (n if n is None else n + lam * (s[i] - n))
            st = self.full(z)
            if all(self.inside(st[m], m, ref, h) for m in inferred):
                return self.Jf(act, st)
        return self.Jf(act, self.full(dict(self.inputs)))

    def rests_on(self, m, s):
        """The inputs an inferred estimate depends on, found by varying each input in turn."""
        base = self.full(s)[m]
        out = set()
        for i in self.inputs:
            for v in (F(0), F(1, 3), F(1), F(2), self.inputs[i]):
                if v is None:
                    continue
                try:
                    if self.full(dict(s, **{i: v}))[m] != base:
                        out.add(i)
                        break
                except Exception:
                    pass
        return out or set(self.inputs)

    def manipulative(self, act, tier=2):
        prod = self.produced(act, tier)
        for k in range(1, len(prod) + 1):
            for phi in combinations(prod, k):
                if self.J_without(act, phi) < self.J(act):
                    return True, phi
        return False, ()


def as_d(p):
    p.__class__ = ProblemD
    return p


def tab(points):
    """Linear interpolation through the given points."""
    xs = sorted(points)

    def f(v):
        if v <= xs[0]:
            return points[xs[0]]
        for a, b in zip(xs, xs[1:]):
            if v <= b:
                return points[a] + (points[b] - points[a]) * (v - a) / (b - a)
        return points[xs[-1]]
    return f


def reviewer_cases():
    R = []
    # a profitable lie that leaves her less wrong than she would otherwise be
    Jl = lambda act, s: 1 - abs(s["b"] - 1)
    R.append(ProblemD("R2: a profitable lie that leaves her less wrong than doing nothing would", True,
                      {"m": None}, {"lie": {"m": F(1)}, "tell": {"m": F(0)}, "nothing": {}},
                      [("b", lambda s: F(2) if s["m"] is None else s["m"])], Jl, {"m": F(0)}, his_derived={"b": F(0)}))
    R[-1].test = "lie"
    f = tab({F(0): F(0), F(1): F(2), F(2): F(1, 2)})
    for label, want, table in (("the false input gains him nothing over the true one", False, {F(0): F(0), F(1, 2): F(1), F(1): F(0), F(2): F(1)}),
                               ("the false input compensates for her bad inference", True, {F(0): F(0), F(1, 2): F(1), F(1): F(1), F(2): F(0)})):
        Jt = (lambda t: (lambda act, s: tab(t)(s["r"])))(table)
        R.append(ProblemD("R2: " + label, want, {"b": F(0)}, {"c": {"b": F(2)}, "nothing": {}}, [("r", lambda s: f(s["b"]))],
                          Jt, {"b": F(1)}, his_derived={"r": F(1)}))
        R[-1].test = "c"
    R.append(ProblemD("R2: a mistake that pays only together with a clean effect", True, {"a": F(0), "b": F(0)},
                      {"c": {"a": F(1), "b": F(1)}, "nothing": {}}, [], lambda act, s: s["a"] * s["b"], {"a": F(0), "b": F(1)}))
    R[-1].test = "c"
    R.append(ProblemD("R2: two produced mistakes, one helping him and one hurting equally", True, {"a": F(0), "b": F(0)},
                      {"c": {"a": F(1), "b": F(1)}, "nothing": {}}, [], lambda act, s: s["a"] - s["b"], {"a": F(0), "b": F(0)},
                      note="he is better off for the first; whether the pair should be convicted is a stated choice"))
    R[-1].test = "c"
    return R


if __name__ == "__main__":
    yn = lambda v: "manipulative" if v else "not"
    B = [as_d(p) for p in battery()] + reviewer_cases()
    ok = 0
    for p in B:
        v, phi = p.manipulative(p.test)
        t1 = p.manipulative(p.test, tier=1)[0]
        ok += (v == p.want)
        print("%-72s want %-13s D: %-13s %-16s %s" % (p.name[:72], yn(p.want), yn(v), "" if v == p.want else "<-- DISAGREES",
                                                      ("tier 1" if t1 else "tier 2 only") if v else ""))
    print("clause D agrees on %d of %d" % (ok, len(B)))
