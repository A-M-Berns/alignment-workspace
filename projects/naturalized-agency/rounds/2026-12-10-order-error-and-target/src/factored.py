"""Finite factored sets, by brute force. Exact arithmetic.

A factored set here is a product of finite factors; a point is a tuple with one coordinate per factor. A
partition of the set is given by a labelling function on points. The definitions are those of Garrabrant,
"Temporal Inference with Finite Factored Sets" (arXiv:2109.11513): a set C of factors generates a partition X
of a subset E when replacing, in any point of E, the coordinates outside C by those of any other point of E
stays in E and in the same part of X; the history of X on E is the smallest such C.
"""

from fractions import Fraction
from itertools import combinations, product


class Factored:
    def __init__(self, sizes):
        self.sizes = tuple(sizes)
        self.factors = tuple(range(len(sizes)))
        self.points = list(product(*[range(n) for n in sizes]))

    def generates(self, C, X, E=None):
        E = self.points if E is None else E
        inside = set(E)
        for s in E:
            for t in E:
                u = tuple(s[i] if i in C else t[i] for i in self.factors)
                if u not in inside or X(u) != X(s):
                    return False
        return True

    def history(self, X, E=None):
        generating = [set(C) for k in range(len(self.factors) + 1) for C in combinations(self.factors, k)
                      if self.generates(C, X, E)]
        smallest = set.intersection(*generating)
        assert self.generates(smallest, X, E)
        return frozenset(smallest)

    def orthogonal(self, X, Y):
        return not (self.history(X) & self.history(Y))

    def before(self, X, Y):
        return self.history(X) <= self.history(Y)

    def strictly_before(self, X, Y):
        return self.history(X) < self.history(Y)

    def orthogonal_given(self, X, Y, Z):
        for z in {Z(s) for s in self.points}:
            E = [s for s in self.points if Z(s) == z]
            if self.history(X, E) & self.history(Y, E):
                return False
        return True

    def probability(self, laws):
        """The product distribution with the given law on each factor."""
        out = {}
        for s in self.points:
            p = Fraction(1)
            for i in self.factors:
                p *= laws[i][s[i]]
            out[s] = p
        return out


def refines(points, fine, coarse):
    """Every part of `fine` lies in one part of `coarse`."""
    seen = {}
    for s in points:
        if seen.setdefault(fine(s), coarse(s)) != coarse(s):
            return False
    return True


def join(*Xs):
    return lambda s: tuple(X(s) for X in Xs)


def trivial(points, X):
    return len({X(s) for s in points}) == 1


def independent_given(P, X, Y, Z=lambda s: 0):
    """P(x, z) P(y, z) = P(x, y, z) P(z) for all values."""
    pz, pxz, pyz, pxyz = {}, {}, {}, {}
    for s, p in P.items():
        x, y, z = X(s), Y(s), Z(s)
        pz[z] = pz.get(z, 0) + p
        pxz[x, z] = pxz.get((x, z), 0) + p
        pyz[y, z] = pyz.get((y, z), 0) + p
        pxyz[x, y, z] = pxyz.get((x, y, z), 0) + p
    xs, ys = {k[0] for k in pxz}, {k[0] for k in pyz}
    return all(pxz.get((x, z), 0) * pyz.get((y, z), 0) == pxyz.get((x, y, z), 0) * pz[z]
               for x in xs for y in ys for z in pz)
