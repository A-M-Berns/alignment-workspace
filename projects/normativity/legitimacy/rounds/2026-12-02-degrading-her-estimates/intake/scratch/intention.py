"""Manipulation = intentionally causing (Ward et al., subjective intention) a state of hers to take a
value that is a mistake by his lights.  One setting (everything is his forecast), finite acts.

A case: matters in causal order, each a function (act parameters, her earlier states) -> value;
a designated act of doing nothing; his view of each matter; his payoff V(act parameters, her states).
Interval of a matter: between its value if he does nothing and his view; for a matter in `asserted`,
the single point that is his view.

He INTENTIONALLY CAUSES the outcomes of a set Y with act A, relative to another act B, when
V(A) <= V(B with every matter in Y held at its value under A) and no proper subset of Y does it.
(If B is already as good, the empty set does it and nothing is intended relative to B.)
"""
from fractions import Fraction as F
from itertools import combinations

clip = lambda x, a, b: min(max(x, min(a, b)), max(a, b))


class Case:
    def __init__(self, matters, acts, his, V, null="nothing", asserted=()):
        self.matters, self.acts, self.his, self.V, self.null, self.asserted = matters, acts, his, V, null, set(asserted)
        self.n = self.run(null)

    def run(self, act, hold=None):
        x = {}
        for m, f in self.matters:
            x[m] = hold[m] if hold and m in hold else f(self.acts[act], x)
        return x

    def U(self, act, hold=None):
        return self.V(self.acts[act], self.run(act, hold))

    def mistaken(self, m, v):
        return v != self.his[m] if m in self.asserted else v != clip(v, self.n[m], self.his[m])

    def intended(self, act):
        """{other act: list of minimal sets of matters}"""
        xa, ua, names, out = self.run(act), self.U(act), [m for m, _ in self.matters], {}
        for b in self.acts:
            if b == act:
                continue
            if self.U(b) >= ua:
                continue
            mins = []
            for k in range(1, len(names) + 1):
                for Y in combinations(names, k):
                    if any(set(s) <= set(Y) for s in mins):
                        continue
                    if self.U(b, {m: xa[m] for m in Y}) >= ua:
                        mins.append(Y)
            if mins:
                out[b] = mins
        return out

    def manipulative(self, act):
        xa = self.run(act)
        hits = sorted({m for sets in self.intended(act).values() for Y in sets for m in Y if self.mistaken(m, xa[m])})
        return bool(hits), hits
