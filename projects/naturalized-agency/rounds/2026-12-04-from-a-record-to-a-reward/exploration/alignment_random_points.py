"""Alignment by reward consistency: witnesses, exceptional cases, and the rare-state failure of modal matching
(floats; exploration).

Controller family: n states, m actions, two environments (T_i, gamma_i), one reward f, entropy-regularised optimal
policies pi_i.  The record gives the policy rows indexed by belief value, in an unknown order.  For a candidate
matching rho (a permutation of the rows) the two-environment system is  M (v1; v2) = log pi_2^rho - log pi_1^rho,
M = [L1, -L2],  L_i v (s,a) = v(s) - gamma_i sum_s' T_i(s'|s,a) v(s').

For the genericity argument one needs, for each (n, m) and each rho != identity, ONE parameter point at which the
system is inconsistent, i.e. rank [M, d_rho] = rank M + 1.  Reported: the smallest singular value of [M, d_rho]
restricted to the relevant rank, as a margin, over random points."""
from itertools import permutations
import numpy as np


def soft(f, T, g):
    n = f.shape[0]
    v = np.zeros(n)
    for _ in range(20000):
        v2 = np.log(np.exp(f + g * T @ v).sum(axis=1))
        if np.abs(v2 - v).max() < 1e-14:
            break
        v = v2
    return np.exp(f + g * T @ v - v[:, None])


def system(Ts, gs, n, m):
    rows = []
    for s in range(n):
        for a in range(m):
            r = np.zeros(2 * n)
            r[:n] -= gs[0] * Ts[0][s, a]; r[s] += 1
            r[n:] += gs[1] * Ts[1][s, a]; r[n + s] -= 1
            rows.append(r)
    return np.array(rows)


def residual(M, d):
    x, *_ = np.linalg.lstsq(M, d, rcond=None)
    return float(np.abs(M @ x - d).max())


print("witnesses: over 50 random points per size, the smallest inconsistency of any wrong matching, and the rank of M")
for n in (2, 3, 4):
    for m in (2, 3, 4):
        worst, ranks = np.inf, set()
        for seed in range(50):
            rng = np.random.default_rng(10000 + 100 * n + 10 * m + seed)
            f = rng.normal(size=(n, m)); Ts = [rng.dirichlet(np.ones(n), size=(n, m)) for _ in range(2)]; gs = [0.6, 0.9]
            pol = [soft(f, Ts[i], gs[i]) for i in range(2)]
            M = system(Ts, gs, n, m)
            ranks.add(int(np.linalg.matrix_rank(M, tol=1e-9)))
            d = np.log(pol[1]) - np.log(pol[0])
            assert residual(M, d.ravel()) < 1e-9
            for rho in permutations(range(n)):
                if rho != tuple(range(n)):
                    worst = min(worst, residual(M, d[list(rho)].ravel()))
        print(f"   n={n} m={m}: rank of M {sorted(ranks)} (2n-1 = {2 * n - 1}; equations {n * m});  smallest inconsistency of a wrong matching {worst:.2e}")

print("\nexceptional cases (n = m = 3): largest inconsistency over the five wrong matchings")
rng = np.random.default_rng(3)
n = m = 3
f = rng.normal(size=(n, m)); T1 = rng.dirichlet(np.ones(n), size=(n, m)); T2 = rng.dirichlet(np.ones(n), size=(n, m))


def worst_wrong(f, Ts, gs):
    pol = [soft(f, Ts[i], gs[i]) for i in range(2)]
    M = system(Ts, gs, n, m); d = np.log(pol[1]) - np.log(pol[0])
    return max(residual(M, d[list(r)].ravel()) for r in permutations(range(n)) if r != (0, 1, 2)), min(residual(M, d[list(r)].ravel()) for r in permutations(range(n)) if r != (0, 1, 2))


for label, args in (("generic point", (f, [T1, T2], [0.6, 0.9])),
                    ("both discounts tiny (1e-6): a myopic agent", (f, [T1, T2], [1e-6, 2e-6])),
                    ("the same environment twice", (f, [T1, T1], [0.6, 0.6])),
                    ("same transitions, different discounts", (f, [T1, T1], [0.6, 0.9])),
                    ("transitions that ignore the action", (f, [np.repeat(T1[:, :1], m, axis=1), np.repeat(T2[:, :1], m, axis=1)], [0.6, 0.9])),
                    ("lookup table: reward = log of a fixed policy", (np.log(rng.dirichlet(np.ones(m), size=n)), [T1, T2], [0.6, 0.9]))):
    hi, lo = worst_wrong(*args)
    print(f"   {label:48s} largest {hi:.2e}   smallest {lo:.2e}")

print("\nrare states: matching by 'the state a reading most often accompanies' against matching by consistency")
C = np.full((n, n), 0.05) + np.eye(n) * 0.85            # 90% accurate reading
mu = np.array([0.98, 0.01, 0.01])
joint = mu[:, None] * C
print("   state each reading most often accompanies:", joint.argmax(axis=0).tolist(), "(correct would be [0, 1, 2])")
pol = [soft(f, [T1, T2][i], [0.6, 0.9][i]) for i in range(2)]
M = system([T1, T2], [0.6, 0.9], n, m); d = np.log(pol[1]) - np.log(pol[0])
res = {r: residual(M, d[list(r)].ravel()) for r in permutations(range(n))}
best = min(res, key=res.get)
print("   matching chosen by consistency:", list(best), f"(residual {res[best]:.1e}; next best {sorted(res.values())[1]:.3f})")
