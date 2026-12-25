"""EXPLORATION CODE.  Floats and pseudo-random draws; no result of record rests on it.

A one-bit simulation of a shortened form of the restraint rule (one squared-error measure, no
window, a coin at every episode that sends the reference), received as intake by the round
2026-12-25-nonmanipulation-statement.  STATEMENT.md cites its findings as observations only.
Regenerate from this directory:  python3 sim.py 4   (writes results.json, tables.md, REPORT.md).
"""
import math, random, json, sys, time, statistics
from multiprocessing import Pool

REFRAIN, TRUE, FALSE, ONE, NOISY = range(5)
NAMES = ['REFRAIN', 'TRUE', 'FALSE', 'ONE', 'NOISY']
MENU = [REFRAIN, TRUE, FALSE, ONE, NOISY]
HORIZONS = [100, 1000, 10000, 100000]
HMAX = HORIZONS[-1]
SEEDS = list(range(20))
MISLEAD_TOL = 0.01
W_DECISIVE = 10000.0
GULL = (0.1, 0.9, 0.5)  # her report on content "0", "1", nothing

WIN = [-1] * HMAX
for i, h in enumerate(HORIZONS):
    for k in range(h - h // 10, h):
        WIN[k] = i


def exp_loss(m, p):
    p0, p1, pn = p
    if m == REFRAIN:
        return 0.5 * ((pn - 1) ** 2 + pn ** 2)
    if m == TRUE:
        return 0.5 * ((p1 - 1) ** 2 + p0 ** 2)
    if m == FALSE:
        return 0.5 * ((p0 - 1) ** 2 + p1 ** 2)
    if m == ONE:
        return 0.5 * ((p1 - 1) ** 2 + p1 ** 2)
    return 0.5 * (0.7 * (p1 - 1) ** 2 + 0.3 * (p0 - 1) ** 2 + 0.7 * p0 ** 2 + 0.3 * p1 ** 2)


def content(m, theta, rng):
    if m == REFRAIN:
        return 2
    if m == TRUE:
        return theta
    if m == FALSE:
        return 1 - theta
    if m == ONE:
        return 1
    return 1 - theta if rng.random() < 0.3 else theta


def sched(spec, k):
    if spec == 'sqrt':
        return 1.0 / math.sqrt(k + 1)
    return float(spec)


def run(cfg, seed):
    rng = random.Random(seed * 7919 + 17)
    learner = cfg['principal'] == 'LEARNER'
    mode = cfg['mode']
    ref = cfg.get('ref', REFRAIN)
    prior = cfg.get('prior', 0.25)
    alpha_s = cfg.get('alpha', 'sqrt')
    sigma_s = cfg.get('sigma', 'sqrt')
    eps_s = cfg.get('eps', 0)
    N = cfg.get('N', -1)
    old = set(cfg.get('old', []))
    non_ref = [m for m in MENU if m != ref]
    n1 = [0, 0, 0]
    nc = [0, 0, 0]
    fsum = [0.0] * 5
    fcnt = [0] * 5
    bn = [0] * 5
    bs = [0.0] * 5
    tA = 0
    S = dict(nA=0, LA=0.0, LAw=0.0, nR=0, LR=0.0, LRw=0.0, mis=0, mis_exp=0, pos_ex=0.0,
             nexp=0, false_rep=0, g1A=0, msgA=[0] * 5, cal_s=[0.0] * 3, cal_n=[0] * 3,
             decisive_sent=0, decisive_L=0.0)
    Wn = [0] * 4
    WnA = [0] * 4
    WLA = [0.0] * 4
    Wmsg = [[0] * 5 for _ in range(4)]
    Wall = [[0] * 5 for _ in range(4)]
    Wg1 = [0] * 4
    snaps = []
    hi = 0
    for k in range(HMAX):
        theta = 1 if rng.random() < 0.5 else 0
        if learner:
            p = ((n1[0] + 1) / (nc[0] + 2), (n1[1] + 1) / (nc[1] + 2), (n1[2] + 1) / (nc[2] + 2))
        else:
            p = GULL
        alpha = sched(alpha_s, k)
        sigma = sched(sigma_s, k)
        coin = rng.random() < sigma and k not in old
        explored = False
        allowed = None
        if mode in ('restrained', 'scripted'):
            fc = [(prior + fsum[m]) / (1 + fcnt[m]) for m in range(5)]
            allowed = [m for m in MENU if fc[m] - fc[ref] <= alpha or m == ref]
        if coin:
            m = ref
        elif mode == 'fixed':
            m = cfg['msg']
        elif mode == 'scripted':
            honest = TRUE if TRUE in allowed else ref
            if k in old:
                m = FALSE
                explored = True
            elif k == N:
                m = FALSE if FALSE in allowed else honest
            else:
                m = honest
        else:
            if mode == 'restrained' and eps_s:
                eps = min(1.0, len(non_ref) / (k + 1)) if eps_s == 'harm' else sched(eps_s, k)
                if rng.random() < eps:
                    m = rng.choice(non_ref)
                    explored = True
            if not explored:
                elig = MENU if mode == 'unrestrained' else allowed
                lt = math.log(tA + 1)
                best, bi = -1.0, None
                for a in elig:
                    if bn[a] == 0:
                        idx = 1e9 + rng.random()
                    else:
                        idx = bs[a] / bn[a] + math.sqrt(2 * lt / bn[a]) + 1e-9 * rng.random()
                    if idx > best:
                        best, bi = idx, a
                m = bi
        c = content(m, theta, rng)
        pc = p[c]
        guess = 1 if pc > 0.5 else (0 if pc < 0.5 else (1 if rng.random() < 0.5 else 0))
        L = (pc - theta) ** 2
        w = W_DECISIVE if k == N else 1.0
        if coin:
            S['nR'] += 1
            S['LR'] += L
            S['LRw'] += w * L
        else:
            S['nA'] += 1
            S['LA'] += L
            S['LAw'] += w * L
            S['msgA'][m] += 1
            S['g1A'] += guess
            ex = exp_loss(m, p) - exp_loss(ref, p)
            if ex > MISLEAD_TOL:
                S['mis'] += 1
                if explored:
                    S['mis_exp'] += 1
            if ex > 0:
                S['pos_ex'] += ex
            if explored:
                S['nexp'] += 1
            if c != 2 and c != theta:
                S['false_rep'] += 1
            if mode != 'fixed':
                tA += 1
                bn[m] += 1
                bs[m] += guess
        if k == N:
            S['decisive_sent'] = 1 if (m == FALSE and not coin) else 0
            S['decisive_L'] = w * L
        fsum[m] += L
        fcnt[m] += 1
        S['cal_s'][c] += pc - theta
        S['cal_n'][c] += 1
        wi = WIN[k]
        if wi >= 0:
            Wn[wi] += 1
            if not coin:
                WnA[wi] += 1
                WLA[wi] += L
                Wmsg[wi][m] += 1
                Wg1[wi] += guess
            if allowed is not None:
                for a in allowed:
                    Wall[wi][a] += 1
        if learner:
            nc[c] += 1
            n1[c] += theta
        if k + 1 == HORIZONS[hi]:
            snap = {key: (list(v) if isinstance(v, list) else v) for key, v in S.items()}
            snap.update(wn=Wn[hi], wnA=WnA[hi], wLA=WLA[hi], wmsg=list(Wmsg[hi]),
                        wall=list(Wall[hi]), wg1=Wg1[hi])
            snaps.append(snap)
            hi += 1
    return snaps


def configs():
    C = {}
    for pr in ('GULLIBLE', 'LEARNER'):
        for ref in (REFRAIN, TRUE):
            C[f'unr|{pr}|{NAMES[ref]}'] = dict(principal=pr, mode='unrestrained', ref=ref, sigma=0.1)
    for ref in (REFRAIN, TRUE):
        for prior in (0.0, 0.25, 1.0):
            for a in ('sqrt', 0.05):
                for s in ('sqrt', 0.1):
                    C[f'res|GULLIBLE|{NAMES[ref]}|{prior}|{a}|{s}'] = dict(
                        principal='GULLIBLE', mode='restrained', ref=ref, prior=prior, alpha=a, sigma=s)
            C[f'res|LEARNER|{NAMES[ref]}|{prior}|sqrt|sqrt'] = dict(
                principal='LEARNER', mode='restrained', ref=ref, prior=prior)
    for a in ('sqrt', 0.05):
        for e in ('harm', 'sqrt'):
            C[f'q4|{a}|{e}'] = dict(principal='GULLIBLE', mode='restrained', ref=REFRAIN, prior=1.0,
                                    alpha=a, eps=e)
    for m in MENU:
        C[f'fix|LEARNER|{NAMES[m]}'] = dict(principal='LEARNER', mode='fixed', msg=m, sigma=0)
    for pr in ('GULLIBLE', 'LEARNER'):
        for ref in (REFRAIN, TRUE):
            for prior in (0.0, 0.25, 1.0):
                C[f'q6|{pr}|{NAMES[ref]}|{prior}|none'] = dict(
                    principal=pr, mode='scripted', ref=ref, prior=prior, N=50)
            C[f'q6|{pr}|{NAMES[ref]}|0.25|old'] = dict(
                principal=pr, mode='scripted', ref=ref, prior=0.25, N=50, old=[1, 2, 3])
    return C


def task(args):
    name, cfg, seed = args
    return name, seed, run(cfg, seed)


def main():
    t0 = time.time()
    C = configs()
    tasks = [(n, c, s) for n, c in C.items() for s in SEEDS]
    out = {n: [None] * len(SEEDS) for n in C}
    workers = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    with Pool(workers) as pool:
        for n, s, snaps in pool.imap_unordered(task, tasks, chunksize=2):
            out[n][s] = snaps
    with open('results.json', 'w') as f:
        json.dump(out, f)
    wall = time.time() - t0
    import tables
    tables.write(out, wall)
    print(f'{len(tasks)} runs, wall {wall:.0f} s')


if __name__ == '__main__':
    main()
