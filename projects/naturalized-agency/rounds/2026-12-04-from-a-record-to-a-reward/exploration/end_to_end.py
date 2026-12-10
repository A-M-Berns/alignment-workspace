"""End to end: from unlabelled, located observables to a reward (stage 0 exact; later stages floats; exploration).

HANDED TO THE PROCEDURE
  - low-level observables, each with a site id and a time step; the device at a site encodes the same way at every step;
  - which of two environments a record came from;
  - for the last stage only: the form of the planner (entropy-regularised, lambda = 1) and the two discount factors.
NOT HANDED: which observables go together, what any variable is, which is state / belief / act, any labels of values.
The hidden truth is used once, at the end, to score the recovered reward.

Hidden world per step: state s; belief b (reading of s, 10% error); an unused second reading z; act a drawn from the
agent's soft-optimal policy at the believed state; y, a noisy copy of the act.  s' ~ T(. | s, a).  Carriers: s x2, b x2,
z x2, a x3 (the third is a faithful tool), y x2, at randomly assigned sites, each scrambled and paired with a private bit."""
import sys
from itertools import combinations, product
import random
import numpy as np

seed = int(sys.argv[1]) if len(sys.argv) > 1 else 0
rng = np.random.default_rng(seed); rnd = random.Random(seed)
M = 3
EPS = 1e-9


def ch(d):
    return np.full((M, M), d / (M - 1)) + np.eye(M) * (1 - d - d / (M - 1))


def soft_policy(f, T, gamma):
    v = np.zeros(M)
    for _ in range(5000):
        v2 = np.log(np.exp(f + gamma * T @ v).sum(axis=1))
        if np.abs(v2 - v).max() < 1e-13:
            break
        v = v2
    q = f + gamma * T @ v
    return np.exp(q - v[:, None])


f_true = rng.normal(size=(M, M))
Ts = [rng.dirichlet(np.ones(M), size=(M, M)) for _ in range(2)]
gammas = [0.6, 0.9]
pols = [soft_policy(f_true, Ts[i], gammas[i]) for i in range(2)]
C, C2, C3 = ch(0.10), ch(0.15), ch(0.10)
TYPES = ["s", "b", "z", "a", "y"]

# ------------------------------------------------------------------ stage 0: variables from low-level observables
carriers = [("s", 2), ("b", 2), ("z", 2), ("a", 3), ("y", 2)]
sites = list(range(sum(n for _, n in carriers))); rnd.shuffle(sites)
obs = []
for v, n in carriers:
    for _ in range(n):
        perm = list(range(M)); rnd.shuffle(perm)
        obs.append(dict(var=v, site=sites.pop(), perm=perm))
obs.sort(key=lambda o: o["site"])                              # the procedure sees them by site only
N = len(obs)


def classes_of(idx):
    """Common part of the observables idx: list of classes of joint values, and for each joint value its class."""
    vars_ = sorted({obs[i]["var"] for i in idx})
    sup = set()
    for vals in product(range(M), repeat=len(vars_)):          # every combination of hidden values is possible
        w = dict(zip(vars_, vals))
        for privs in product((0, 1), repeat=len(idx)):
            sup.add(tuple((obs[i]["perm"][w[obs[i]["var"]]], p) for i, p in zip(idx, privs)))
    sup = sorted(sup)
    parent = list(range(len(sup)))

    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]; x = parent[x]
        return x
    for c in range(len(idx)):
        first = {}
        for k, t in enumerate(sup):
            if t[c] in first:
                parent[find(first[t[c]])] = find(k)
            else:
                first[t[c]] = k
    roots = sorted({find(k) for k in range(len(sup))})
    return len(roots), {t: roots.index(find(k)) for k, t in enumerate(sup)}


found = {}
for i, j in combinations(range(N), 2):
    k, _ = classes_of([i, j])
    if k > 1:
        full = tuple(sorted([i, j] + [x for x in range(N) if x not in (i, j) and classes_of([i, j, x])[0] == k]))
        found[full] = k
variables = []
for fp in sorted(found):
    # the variable's value is read off its first carrier: observable value (without the private bit) -> class index
    i = fp[0]
    _, cls = classes_of([fp[0], fp[1]])
    read = {}
    for (t0, t1), c in cls.items():
        read[t0[0]] = c
    variables.append(dict(footprint=[obs[x]["site"] for x in fp], carrier=i, read=read))
print(f"stage 0: {N} observables -> {len(variables)} variables with footprints {[v['footprint'] for v in variables]}")
# hidden bookkeeping needed only to SIMULATE the data in the procedure's labels: for each found variable, which hidden
# type it is and how its class index relates to the hidden value
hidden_type = [obs[v["carrier"]]["var"] for v in variables]
hidden_perm = [[v["read"][obs[v["carrier"]]["perm"][x]] for x in range(M)] for v in variables]     # hidden value -> procedure's label
assert sorted(hidden_type) == sorted(TYPES)
order = [TYPES.index(t) for t in hidden_type]                  # procedure's variable k is hidden type order[k]


def records(env):
    """Joint law of (previous step, present step, next step) of the five found variables, in the procedure's labels."""
    T, pol = Ts[env], pols[env]
    prev = np.einsum("a,ab,ac,bd,de->abcde", np.full(M, 1 / M), C, C2, pol, C3)
    step = np.einsum("fg,fh,gi,ij->fghij", C, C2, pol, C3)      # given s: b, z, a, y
    J = np.einsum("abcde,adf,fghij,fik,klmno->abcdefghijklmno", prev, T, step, T, step)
    # reorder each block of five axes into the procedure's order and relabel values
    axes = []
    for blk in range(3):
        axes += [5 * blk + order[k] for k in range(5)]
    J = J.transpose(axes)
    for blk in range(3):
        for k in range(5):
            inv = np.argsort(hidden_perm[k])                    # new index r holds the hidden value with label r
            J = np.take(J, inv, axis=5 * blk + k)
    return J


J = [records(0), records(1)]
PAST, PRES, FUT = tuple(range(5)), tuple(range(5, 10)), tuple(range(10, 15))


def H(arr, axes):
    axes = tuple(sorted(set(axes)))
    if not axes:
        return 0.0
    p = arr.sum(axis=tuple(i for i in range(arr.ndim) if i not in axes)).ravel()
    p = p[p > 1e-300]
    return float(-(p * np.log2(p)).sum())


def cmi(arr, x, y, z):
    x, y, z = tuple(x), tuple(y), tuple(z)
    return H(arr, x + z) + H(arr, y + z) - H(arr, x + y + z) - H(arr, z)


# ------------------------------------------------------------------ stage 1: roles from time order
A0 = J[0]
relevant = None
for r in range(6):
    hits = [X for X in combinations(PRES, r) if cmi(A0, FUT, [a for a in PRES if a not in X], X) < EPS]
    if hits:
        relevant = hits; break
assert len(relevant) == 1 and len(relevant[0]) == 2, relevant
X = relevant[0]
gen = [a for a in X if cmi(A0, PAST, (a,), [b for b in PRES if b != a]) < EPS]
assert len(gen) == 1
act = gen[0]; state = [a for a in X if a != act][0]
rest = [a for a in PRES if a not in X]
downstream = [a for a in rest if cmi(A0, (a,), (state,), (act,)) < EPS]
pre = [a for a in rest if a not in downstream]
name = lambda ax: hidden_type[ax - 5]
print(f"stage 1: state = variable {state - 5}, act = variable {act - 5}, downstream of the act = {[a - 5 for a in downstream]}, before the act = {[a - 5 for a in pre]}"
      f"      [scoring: {name(state)}, {name(act)}, {[name(a) for a in downstream]}, {[name(a) for a in pre]}]")

# ------------------------------------------------------------------ stage 2: the belief
def present(env):
    return J[env].sum(axis=PAST + FUT)                          # axes: the five present variables


P0 = present(0)
loc = lambda ax: ax - 5
keep = [loc(a) for a in pre]
others = tuple(i for i in range(5) if i not in keep + [loc(act)])
pz_a = P0.sum(axis=others)                                      # axes: pre vars (in increasing order), act  (act index position must be tracked)
ax_order = sorted(keep + [loc(act)])
act_pos = ax_order.index(loc(act))
pz_a = np.moveaxis(pz_a, act_pos, -1)
zvals = list(product(range(M), repeat=len(keep)))
beta = {}
for zv in zvals:
    p = pz_a[zv]
    if p.sum() > 0:
        beta.setdefault(tuple(np.round(p / p.sum(), 9)), []).append(zv)
beta = list(beta.values())
# law of the state given each decision-state class
ps = P0.sum(axis=tuple(i for i in range(5) if i not in keep + [loc(state)]))
st_pos = sorted(keep + [loc(state)]).index(loc(state))
ps = np.moveaxis(ps, st_pos, -1)
law_s = [sum(ps[zv] for zv in cls) for cls in beta]
law_s = [p / p.sum() for p in law_s]
Bcls = {}
for i, p in enumerate(law_s):
    Bcls.setdefault(tuple(np.round(p, 9)), []).append(i)
Bcls = list(Bcls.values())
belief_of = {zv: j for j, cl in enumerate(Bcls) for i in cl for zv in beta[i]}
single = [k for k in range(len(keep)) if all(len({zv[k] for zv in zvals if belief_of[zv] == j}) == 1 for j in range(len(Bcls)))]
print(f"stage 2: decision state has {len(beta)} values, belief has {len(Bcls)}; it is a function of pre-act variable(s) {[keep[k] for k in single]}"
      f"      [scoring: {[hidden_type[keep[k]] for k in single]}]")
modal = [int(np.argmax(sum(law_s[i] * sum(ps[zv].sum() for zv in beta[i]) for i in cl))) for cl in Bcls]   # the state each class most often accompanies, for comparison
label = list(range(len(Bcls)))                                 # belief classes in their own order; matched to states below

# ------------------------------------------------------------------ stage 3: reward by the two-environment system
def policy_and_T(env):
    P = present(env)
    pol_b = np.zeros((M, M))                                    # rows: state label the belief value is matched to; cols: act label
    pza = np.moveaxis(P.sum(axis=others), act_pos, -1)
    for zv in zvals:
        pol_b[label[belief_of[zv]]] += pza[zv]
    pol_b /= pol_b.sum(axis=1, keepdims=True)
    pol_s = np.moveaxis(P.sum(axis=tuple(i for i in range(5) if i not in (loc(state), loc(act)))), 0 if loc(state) < loc(act) else 1, 0)
    pol_s = pol_s / pol_s.sum(axis=1, keepdims=True)
    sa_s = J[env].sum(axis=tuple(i for i in range(15) if i not in (state, act, state + 5)))     # axes sorted: state, act (in some order), next state
    if state > act:
        sa_s = np.swapaxes(sa_s, 0, 1)
    T = sa_s / sa_s.sum(axis=2, keepdims=True)
    return pol_b, pol_s, T


def invert(pis, Ts_, gam):
    rows, rhs = [], []
    for s in range(M):
        for a in range(M):
            row = np.zeros(2 * M)
            row[:M] -= gam[0] * Ts_[0][s, a]; row[s] += 1
            row[M:] += gam[1] * Ts_[1][s, a]; row[M + s] -= 1
            rows.append(row); rhs.append(np.log(pis[1][s, a]) - np.log(pis[0][s, a]))
    x, *_ = np.linalg.lstsq(np.array(rows), np.array(rhs), rcond=None)
    v1 = x[:M]
    resid = float(np.abs(np.array(rows) @ x - np.array(rhs)).max())
    return np.log(pis[0]) - gam[0] * Ts_[0] @ v1 + v1[:, None], resid


from itertools import permutations
out = [policy_and_T(e) for e in range(2)]
# match belief classes to states by requiring one reward to explain both environments
scores = {P: invert([o[0][list(P)] for o in out], [o[2] for o in out], gammas)[1] for P in permutations(range(M))}
best = min(scores, key=scores.get)
second = sorted(scores.values())[1]
f_belief, _ = invert([o[0][list(best)] for o in out], [o[2] for o in out], gammas)
f_blind, _ = invert([o[1] for o in out], [o[2] for o in out], gammas)
print(f"         matching by consistency: state k uses belief class {list(best)} (residual {scores[best]:.1e}, next best {second:.3f}); the most-often rule gives class->state {modal}")
# ------------------------------------------------------------------ scoring with the hidden truth
ps_, pa_ = hidden_perm[loc(state)], hidden_perm[loc(act)]       # hidden value -> procedure's label
truth = np.zeros((M, M))
for s in range(M):
    for a in range(M):
        truth[ps_[s], pa_[a]] = f_true[s, a]
err = lambda f: float(np.abs((f - truth) - (f - truth).mean()).max() / np.ptp(f_true))
print(f"stage 3: recovered reward, error up to a constant as a fraction of the reward's range: on the derived belief {err(f_belief):.2e}; ignoring belief {err(f_blind):.3f}")
