"""Two statistics of a record (state S, variables U recorded before the act, act A). Exact arithmetic.

A joint law is a dict {(s, u, a): probability} with u a tuple.

decision_state  classes of u with the same law of the act: the coarsest function of U that keeps
                everything U says about A.
state_reading   classes of decision-state values with the same law of the state.
The same two steps in the other order are `state_first`.
"""

from fractions import Fraction


def _marginal(joint, pick):
    out = {}
    for key, p in joint.items():
        k = pick(key)
        out[k] = out.get(k, Fraction(0)) + p
    return out


def _classes(values, law_of):
    groups = {}
    for v in values:
        groups.setdefault(law_of(v), []).append(v)
    return [tuple(g) for g in groups.values()]


def _conditional(joint, of, given):
    """Returns given-value -> sorted tuple of (of-value, probability)."""
    pair = _marginal(joint, lambda k: (given(k), of(k)))
    total = _marginal(joint, given)
    out = {}
    for (g, o), p in pair.items():
        out.setdefault(g, {})[o] = p / total[g]
    return {g: tuple(sorted(d.items())) for g, d in out.items()}


S = lambda key: key[0]
U = lambda key: key[1]
A = lambda key: key[2]


def decision_state(joint):
    """u -> index of its class."""
    law = _conditional(joint, A, U)
    classes = _classes(sorted(law), lambda u: law[u])
    return {u: i for i, cls in enumerate(classes) for u in cls}


def state_reading(joint):
    """u -> index of the class of its decision state under 'same law of the state'."""
    d = decision_state(joint)
    law = _conditional(joint, S, lambda k: d[U(k)])
    classes = _classes(sorted(law), lambda i: law[i])
    of_class = {i: j for j, cls in enumerate(classes) for i in cls}
    return {u: of_class[d[u]] for u in d}


def state_first(joint):
    law_s = _conditional(joint, S, U)
    first = _classes(sorted(law_s), lambda u: law_s[u])
    f = {u: i for i, cls in enumerate(first) for u in cls}
    law_a = _conditional(joint, A, lambda k: f[U(k)])
    classes = _classes(sorted(law_a), lambda i: law_a[i])
    of_class = {i: j for j, cls in enumerate(classes) for i in cls}
    return {u: of_class[f[u]] for u in f}


def number_of_values(stat):
    return len(set(stat.values()))


def independent_given(joint, x, y, stat):
    """Is x(key) independent of y(key) given stat[u]?"""
    z = lambda k: stat[U(k)]
    pz = _marginal(joint, z)
    pxz = _marginal(joint, lambda k: (x(k), z(k)))
    pyz = _marginal(joint, lambda k: (y(k), z(k)))
    pxyz = _marginal(joint, lambda k: (x(k), y(k), z(k)))
    xs = {x(k) for k in joint}
    ys = {y(k) for k in joint}
    return all(pxyz.get((a, b, c), 0) * pz[c] == pxz.get((a, c), 0) * pyz.get((b, c), 0) for a in xs for b in ys for c in pz)


def same_partition(stat1, stat2):
    pairs = {(stat1[u], stat2[u]) for u in stat1}
    return len(pairs) == len({a for a, _ in pairs}) == len({b for _, b in pairs})
