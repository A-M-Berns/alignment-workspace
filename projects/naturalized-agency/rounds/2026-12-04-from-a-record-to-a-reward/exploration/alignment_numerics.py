"""The full two-environment system at the explicit point of Theorem 3, in floating point.

For each case: the value in environment 1 against v; the rank of M = [L_1, -L_2]; the Euclidean
distance from d_rho to range M for every rho against the closed form of 3.2,
   gamma_1 eps sqrt((m-1)/m) |sum_s p_s (v_rho(s) - v_s)| / |p|;
the permutations at distance below 1e-10; the smallest distance of a wrong permutation."""
from itertools import permutations
import numpy as np


def soft(f, T, g):
    v = np.zeros(f.shape[0])
    for _ in range(200000):
        v2 = np.log(np.exp(f + g * T @ v).sum(axis=1))
        if np.abs(v2 - v).max() < 1e-15:
            break
        v = v2
    return v, np.exp(f + g * T @ v - v[:, None])


def system(Ts, gs, n, m):
    rows = []
    for s in range(n):
        for a in range(m):
            r = np.zeros(2 * n)
            r[:n] -= gs[0] * Ts[0][s, a]; r[s] += 1
            r[n:] += gs[1] * Ts[1][s, a]; r[n + s] -= 1
            rows.append(r)
    return np.array(rows)


CASES = [(2, 2, .9, .9, "v = p"), (3, 2, .5, .5, "v = p"), (4, 3, .3, .95, "v = p"), (5, 2, .99, .2, "v = p"),
         (3, 3, .7, .7, "p uniform"), (4, 2, .6, .8, "two entries of p equal"), (4, 3, .6, .8, "p, v random")]
rng = np.random.default_rng(0)
for n, m, g1, g2, mode in CASES:
    p = np.arange(1, n + 1) / (n * (n + 1) / 2)
    if mode == "p uniform":
        p = np.ones(n) / n
    if mode == "two entries of p equal":
        p = np.array([1, 1, 2, 4]) / 8
    v = p.copy()
    if mode in ("p uniform", "p, v random"):
        v = rng.normal(size=n)
    if mode == "p, v random":
        p = rng.dirichlet(np.ones(n) * 3)
    eps = 1 / (2 * n)
    T1 = np.full((n, m, n), 1 / n)
    for s in range(n):
        T1[s, 1] = 1 / n + eps * (p - np.eye(n)[s])
    base = rng.dirichlet(np.ones(n) * 5, size=n)
    T2 = np.repeat(base[:, None, :], m, axis=1)
    f = v[:, None] - g1 * T1 @ v - np.log(m)
    V1, pol1 = soft(f, T1, g1)
    _, pol2 = soft(f, T2, g2)
    M = system([T1, T2], [g1, g2], n, m)
    d = np.log(pol2) - np.log(pol1)
    identity = tuple(range(n))
    dist, form = {}, {}
    for r in permutations(range(n)):
        dr = d[list(r)].ravel()
        x, *_ = np.linalg.lstsq(M, dr, rcond=None)
        dist[r] = np.linalg.norm(M @ x - dr)
        form[r] = g1 * eps * np.sqrt((m - 1) / m) * abs(p @ v[list(r)] - p @ v) / np.linalg.norm(p)
    consistent = [r for r in dist if dist[r] < 1e-10]
    print(f"n={n} m={m} discounts=({g1}, {g2}) {mode}: |V_1 - v| {np.abs(V1 - v).max():.0e}; rank M {np.linalg.matrix_rank(M)};"
          f" distance vs closed form {max(abs(dist[r] - form[r]) for r in dist):.0e};"
          f" consistent {len(consistent)} of {len(dist)};"
          f" smallest wrong distance {min(dist[r] for r in dist if r != identity):.2e}")
