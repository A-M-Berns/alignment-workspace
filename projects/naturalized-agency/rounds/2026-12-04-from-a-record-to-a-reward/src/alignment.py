"""The explicit points used in the alignment theorem and in its exceptional cases. Exact arithmetic.

n states, m actions, p a strictly positive probability vector, v any vector, eps = 1/(2n). In
environment 1, action 0 moves to a uniformly random state from every state, action 1 moves by
uniform + eps (p - e_s), and any further action copies action 0. Environment 2 has transitions that
do not depend on the action. The reward is f(s, a) = v_s - gamma_1 T_1(s, a) . v - log m, so the
value in environment 1 is v. The reduced system A w = b_rho of the README then has, on the rows of
action 1, A = eps (I - 1 p^T) and b_rho(s) = eps (v_rho(s) - p . v), and is zero on the other rows.
"""

from fractions import Fraction
from itertools import permutations


def weights(n):
    total = n * (n + 1) // 2
    return [Fraction(k + 1, total) for k in range(n)]


def kernel_one(p, m):
    """T_1[s][a] as a list of n fractions."""
    n = len(p)
    eps = Fraction(1, 2 * n)
    uniform = [Fraction(1, n)] * n
    T = []
    for s in range(n):
        shifted = [uniform[j] + eps * (p[j] - (1 if j == s else 0)) for j in range(n)]
        T.append([uniform, shifted] + [uniform] * (m - 2))
    return T


def reduced_matrix(p, m):
    """Rows A(s, 1) = -Delta_1(s, 1); Delta_2 = 0."""
    T = kernel_one(p, m)
    n = len(p)
    return [[-(T[s][1][j] - T[s][0][j]) for j in range(n)] for s in range(n)]


def rank(matrix):
    rows = [list(r) for r in matrix]
    r = 0
    for col in range(len(rows[0])):
        pivot = next((i for i in range(r, len(rows)) if rows[i][col] != 0), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i][col] != 0:
                factor = rows[i][col] / rows[r][col]
                rows[i] = [a - factor * b for a, b in zip(rows[i], rows[r])]
        r += 1
    return r


def target(p, v, m, rho):
    """b_rho(s, 1) = A(rho(s), 1) . v."""
    A, n = reduced_matrix(p, m), len(p)
    return [sum(A[rho[s]][j] * v[j] for j in range(n)) for s in range(n)]


def mismatch(p, v, rho):
    """sum_s p_s (v_rho(s) - v_s); p . b_rho equals eps times this."""
    return sum(p[s] * (v[rho[s]] - v[s]) for s in range(len(p)))


def matchings(n):
    return list(permutations(range(n)))


def wrong_matchings(n):
    identity = tuple(range(n))
    return [rho for rho in matchings(n) if rho != identity]


def consistent_matchings(p, v, m):
    """Those rho for which A w = b_rho is solvable, decided by comparing ranks."""
    A = reduced_matrix(p, m)
    r = rank(A)
    out = []
    for rho in matchings(len(p)):
        b = target(p, v, m, rho)
        if rank([row + [b[s]] for s, row in enumerate(A)]) == r:
            out.append(rho)
    return out


def lookup_table_is_optimal_everywhere(q):
    """With reward log q the value 0 solves the soft Bellman equation in every environment
    exactly when each row of q sums to one, and then the policy is q itself."""
    return all(sum(row) == 1 and all(x > 0 for x in row) for row in q)
