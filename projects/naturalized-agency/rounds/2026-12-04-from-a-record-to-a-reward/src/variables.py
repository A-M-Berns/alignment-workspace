"""Shared variables of a set of observables. Exact and combinatorial.

An observable is a function of a hidden world; `possible` lists the worlds that can occur. The
common part of a set of observables is the finest variable that is a function of each of them
separately: the classes of jointly possible value-tuples under "agree in some coordinate".
"""

from itertools import combinations


def common_part(observables, possible):
    """Returns the classes, each a frozenset of value-tuples."""
    tuples = sorted({tuple(o(w) for o in observables) for w in possible})
    parent = list(range(len(tuples)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x

    for c in range(len(observables)):
        first = {}
        for k, t in enumerate(tuples):
            if t[c] in first:
                parent[find(first[t[c]])] = find(k)
            else:
                first[t[c]] = k
    classes = {}
    for k, t in enumerate(tuples):
        classes.setdefault(find(k), set()).add(t)
    return [frozenset(c) for c in classes.values()]


def shared_variables(observables, possible):
    """For each pair with a nontrivial common part, the largest set of observables carrying it.

    Returns {footprint (tuple of indices): number of values}.
    """
    n = len(observables)
    size = lambda idx: len(common_part([observables[i] for i in idx], possible))
    found = {}
    for i, j in combinations(range(n), 2):
        k = size([i, j])
        if k > 1:
            footprint = tuple(sorted([i, j] + [x for x in range(n) if x not in (i, j) and size([i, j, x]) == k]))
            found[footprint] = k
    return found
