"""The fallible-belief agent: entropies as exact linear forms, and exact joint laws.

Per context k there are three observables: the world fact E_k (bit 3k), the report R_k
(bit 3k+1) and the act F_k (bit 3k+2). The pair (E_k, R_k) has an arbitrary joint law, the
pairs are independent across contexts and of the setting G, and F_k = f(G, R_k) where
(R_k, F_k) determines G and (G, F_k) determines R_k.

An entropy is written as a linear form in four numbers, in this order:
    H(G), H(E), H(R), H(E, R).
"""

from fractions import Fraction
from itertools import product

from . import certificates as cf

HG = (1, 0, 0, 0)
HE = (0, 1, 0, 0)
HR = (0, 0, 1, 0)
HER = (0, 0, 0, 1)
ZERO = (0, 0, 0, 0)


def add(x, y):
    return tuple(a + b for a, b in zip(x, y))


def times(c, x):
    return tuple(c * a for a in x)


E = lambda k: 1 << (3 * k)
R = lambda k: 1 << (3 * k + 1)
F = lambda k: 1 << (3 * k + 2)


def has_act(s, K):
    return any(s & F(k) for k in range(K))


def determines_setting(s, K):
    return any(s & R(k) and s & F(k) for k in range(K))


def entropy_given_setting(s, K):
    """H(X_S | G): contexts are independent given G, and given G the report and act carry the same thing."""
    total = ZERO
    for k in range(K):
        e, r_or_f = bool(s & E(k)), bool(s & (R(k) | F(k)))
        if e and r_or_f:
            total = add(total, HER)
        elif e:
            total = add(total, HE)
        elif r_or_f:
            total = add(total, HR)
    return total


def entropy(s, K):
    """H(X_S) as a linear form, for the sets where it is one; None otherwise."""
    if determines_setting(s, K):
        return add(entropy_given_setting(s, K), HG)
    if not has_act(s, K):
        return entropy_given_setting(s, K)
    return None


def description(K):
    """The description of the theorem: posit -> weight (a linear form)."""
    mutual = add(add(HE, HR), times(-1, HER))
    d = {sum(F(k) for k in range(K)): HG}
    for k in range(K):
        d[E(k) | R(k) | F(k)] = mutual
        d[R(k) | F(k)] = add(HER, times(-1, HE))
        d[E(k)] = add(HER, times(-1, HR))
    return d


def coverage(desc, s):
    total = ZERO
    for posit, weight in desc.items():
        if posit & s:
            total = add(total, weight)
    return total


def certificate(K):
    """Uniformly random set of world facts, united with the pairs-and-transversals set on (R_k, F_k)."""
    pt = cf.pairs_and_transversals(K)
    pt[0] = cf.empty_weight(pt, 2 * K)
    out = {}
    for world in product((0, 1), repeat=K):
        se = sum(E(k) for k in range(K) if world[k])
        for q, w in pt.items():
            s = se
            for k in range(K):
                if q >> (2 * k) & 1:
                    s |= R(k)
                if q >> (2 * k + 1) & 1:
                    s |= F(k)
            if s:
                out[s] = Fraction(w)          # (4**K) * (2**K) / 2**K: weights are out of 2**(3K)
    return out


def joint_law(K, pg, joint_er, rule=lambda g, r: g ^ r):
    """Exact joint law of (G, x), x the tuple of observable values (E_0, R_0, F_0, E_1, ...).

    joint_er[(e, r)] is the law of one context's (E, R); symbols may be any hashable values.
    """
    law = {}
    for g, p_g in pg.items():
        for ctx in product(joint_er.items(), repeat=K):
            p = Fraction(p_g)
            x = []
            for (e, r), p_er in ctx:
                p *= p_er
                x += [e, r, rule(g, r)]
            if p:
                key = (g, tuple(x))
                law[key] = law.get(key, Fraction(0)) + p
    return law


def _project(x, s):
    return tuple(v for i, v in enumerate(x) if s >> i & 1)


def independent_of_setting(law, s):
    """Is X_S independent of G?  s is a bitmask over the 3K observables."""
    pg, ps, pgs = {}, {}, {}
    for (g, x), p in law.items():
        v = _project(x, s)
        pg[g] = pg.get(g, 0) + p
        ps[v] = ps.get(v, 0) + p
        pgs[(g, v)] = pgs.get((g, v), 0) + p
    return all(pgs.get((g, v), 0) == pg[g] * ps[v] for g in pg for v in ps)


def fixes_setting(law, s):
    """Is G a function of X_S?"""
    seen = {}
    for (g, x), _ in law.items():
        if seen.setdefault(_project(x, s), g) != g:
            return False
    return True
