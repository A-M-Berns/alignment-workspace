"""Descriptions, their cost, and certificates of optimality. Exact arithmetic throughout.

Observables are indexed 0..n-1 and a set of observables is a bitmask. A description gives a
nonnegative weight to each nonempty set (a posit). A certificate gives a nonnegative weight
to each nonempty set, total at most 2**n; the remaining weight sits on the empty set, so a
certificate is 2**n times the law of a random set of observables.
"""

from fractions import Fraction
from itertools import product


def size(mask):
    return bin(mask).count("1")


def cost(posit, n):
    """Number of nonempty sets of observables that meet the posit."""
    return (1 << n) - (1 << (n - size(posit)))


def slack(cert, n, posit):
    """cost(posit) minus the certificate's weight on sets meeting the posit."""
    return cost(posit, n) - sum(w for s, w in cert.items() if s & posit)


def is_valid(cert, n):
    if any(s == 0 or w < 0 for s, w in cert.items()):
        return False
    return all(slack(cert, n, b) >= 0 for b in range(1, 1 << n))


def tight_posits(cert, n):
    return {b for b in range(1, 1 << n) if slack(cert, n, b) == 0}


def empty_weight(cert, n):
    return (1 << n) - sum(cert.values())


def uniform(n):
    """The uniformly random set: every posit has zero slack."""
    return {s: Fraction(1) for s in range(1, 1 << n)}


def scaled(cert, factor):
    return {s: w * factor for s, w in cert.items()}


def union(cert1, n1, cert2, n2):
    """Independent union of two random sets on disjoint blocks.

    Block 1 keeps bits 0..n1-1; block 2 is moved to bits n1..n1+n2-1.
    """
    law1 = dict(cert1)
    law1[0] = empty_weight(cert1, n1)
    law2 = dict(cert2)
    law2[0] = empty_weight(cert2, n2)
    out = {}
    for s1, w1 in law1.items():
        for s2, w2 in law2.items():
            s = s1 | (s2 << n1)
            if s and w1 and w2:
                out[s] = out.get(s, Fraction(0)) + Fraction(w1) * Fraction(w2)
    return out


# The certificate on K contexts of two observables each (bit 2k and bit 2k+1).

def pair_weights(K):
    """Weights p (on each pair) and q (on each pair plus a transversal of the others), out of 4**K."""
    M = 1 << K
    p = Fraction(M * (M - 4), 4 * (K - 1))
    q = Fraction(M * (3 * K - 4) + 4, 2 * K * (K - 1))
    return p, q


def pairs_and_transversals(K):
    p, q = pair_weights(K)
    cert = {}
    for k in range(K):
        pair = 0b11 << (2 * k)
        cert[pair] = p
        others = [j for j in range(K) if j != k]
        for choice in product((0, 1), repeat=K - 1):
            s = pair
            for j, c in zip(others, choice):
                s |= 1 << (2 * j + c)
            cert[s] = q
    return cert


def posit_type(posit, K):
    """(a, b, c): contexts met in both observables, in exactly one, in neither."""
    a = b = c = 0
    for k in range(K):
        bits = (posit >> (2 * k)) & 0b11
        if bits == 0b11:
            a += 1
        elif bits:
            b += 1
        else:
            c += 1
    return a, b, c


def missing_weight(K, a, b, c):
    """4**K times the probability that the pairs-and-transversals set misses a posit of type (a, b, c)."""
    M = 1 << K
    p, q = pair_weights(K)
    w = M + c * p
    if a == 0 and c > 0:
        w += c * (1 << (c - 1)) * q
    return w


def required_weight(a, b, c):
    """4**K times 2**-(size of the posit), with K = a + b + c."""
    return Fraction(1 << (b + 2 * c))
