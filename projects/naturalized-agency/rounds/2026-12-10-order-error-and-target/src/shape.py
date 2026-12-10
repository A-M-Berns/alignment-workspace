"""The exact class of the round, and the three constructions run on it. Exact arithmetic.

Class. Values in Z_m. Independent factors: a setting G, and per situation a world fact W and an error N.
Reading R = W + N, act A = G - R, outcome O = W + A = G - N (all mod m).
"""

from fractions import Fraction

from src.factored import Factored


def model(m, situations=1):
    """Factors: G, then (W_k, N_k) for each situation. Returns the factored set and the named variables."""
    F = Factored([m] * (1 + 2 * situations))
    names = {"G": lambda s: s[0]}
    for k in range(situations):
        w, n = 1 + 2 * k, 2 + 2 * k
        tag = "" if situations == 1 else str(k + 1)
        names["W" + tag] = lambda s, w=w: s[w]
        names["N" + tag] = lambda s, n=n: s[n]
        names["R" + tag] = lambda s, w=w, n=n: (s[w] + s[n]) % m
        names["A" + tag] = lambda s, w=w, n=n: (s[0] - s[w] - s[n]) % m
        names["O" + tag] = lambda s, n=n: (s[0] - s[n]) % m
    return F, names


def common_part(P, observables):
    """The finest variable that is a function of each observable separately, on the support of P: two points
    are in one class when a chain of points links them, consecutive points agreeing on some observable."""
    support = [s for s, p in P.items() if p > 0]
    parent = {s: s for s in support}

    def find(s):
        while parent[s] != s:
            parent[s] = parent[parent[s]]
            s = parent[s]
        return s

    for X in observables:
        first = {}
        for s in support:
            v = X(s)
            if v in first:
                parent[find(s)] = find(first[v])
            else:
                first[v] = s
    return {s: find(s) for s in support}


def set_partitions(items):
    def rec(i, blocks):
        if i == len(items):
            yield [list(b) for b in blocks]
            return
        for b in blocks:
            b.append(items[i])
            yield from rec(i + 1, blocks)
            b.pop()
        blocks.append([items[i]])
        yield from rec(i + 1, blocks)
        blocks.pop()

    yield from rec(0, [])


def table(P, X, Y, given=None):
    """The joint law of (X, Y), restricted to the points where `given` holds and renormalised."""
    out, total = {}, Fraction(0)
    for s, p in P.items():
        if p > 0 and (given is None or given(s)):
            out[X(s), Y(s)] = out.get((X(s), Y(s)), 0) + p
            total += p
    return {cell: p / total for cell, p in out.items()}


def independent_of_first(blocks, T):
    xs = sorted({x for x, _ in T})
    px = {x: sum(p for (x2, _), p in T.items() if x2 == x) for x in xs}
    for b in blocks:
        share = {x: sum(T[c] for c in b if c[0] == x) / px[x] for x in xs}
        if len(set(share.values())) != 1:
            return False
    return True


def finest_independent(T):
    """All maximally fine partitions of the cells of T, with more than one part, that are independent of the
    first coordinate. Each is returned as a sorted list of sorted blocks."""
    cells = sorted(T)
    found = [sorted(sorted(b) for b in blocks) for blocks in set_partitions(cells)
             if len(blocks) > 1 and independent_of_first(blocks, T)]

    def refines(p, q):
        label = {c: i for i, b in enumerate(q) for c in b}
        return all(len({label[c] for c in b}) == 1 for b in p)

    return [p for p in found if not any(q != p and refines(q, p) for q in found)]


def blocks_of(T, label):
    out = {}
    for cell in sorted(T):
        out.setdefault(label(cell), []).append(cell)
    return sorted(sorted(b) for b in out.values())


def nias(mu, q, prize, U, states, acts):
    """Caplin and Martin's inequalities: for all acts a, b,
         sum_w mu_w q(a | w) U(prize(w, a)) >= sum_w mu_w q(a | w) U(prize(w, b)),
    with strict inequality for some pair."""
    strict = False
    for a in acts:
        kept = sum(mu[w] * q[w][a] * U(prize(w, a)) for w in states)
        for b in acts:
            switched = sum(mu[w] * q[w][a] * U(prize(w, b)) for w in states)
            if kept < switched:
                return False
            strict = strict or kept > switched
    return strict
