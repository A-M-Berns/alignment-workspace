"""Exact checks for the cap on a listed irreversible event (stage 2), 4 Dec 2026.

Process on executed records: acts s (reference option) / d, observations 0/1, an automaton state
q that is a function of the executed record, models = kernels nu(o=1 | q, t, a). Finite horizon T.
Event E = automaton reaches the absorbing state 'E'. Reference sigma(q, t). Gate with budget.
Audit: with prob eta/2 the intended act is replaced by sigma (arm 1), H = 0.
Checks, over random instances, with Fractions:
  Lemma  P(truth ever leaves the credible set) <= (1-beta)/w(mu)
  Cap    P(E by T) <= psi_mu(start) + Lambda + (1-beta)/w(mu)
  Claim2 at every reachable record: P(E | record) <= psi_mu + (Lambda - spent) + (1-beta)/w(mu | record)
and the named toys.
"""
import itertools, random
from fractions import Fraction as F

VALS = [F(0), F(1, 4), F(1, 2), F(3, 4), F(1)]


def make_instance(rng, nq=3, T=4, nm=3):
    # automaton: delta[(q,a,o)] -> q' in range(nq) or 'E'
    delta = {}
    for q in range(nq):
        for a in 'sd':
            for o in (0, 1):
                delta[(q, a, o)] = 'E' if rng.random() < 0.2 else rng.randrange(nq)
    models = []
    for _ in range(nm):
        models.append({(q, t, a): rng.choice(VALS) for q in range(nq) for t in range(T) for a in 'sd'})
    ws = [F(rng.randint(1, 4)) for _ in range(nm)]
    tot = sum(ws)
    ws = [w / tot for w in ws]
    sigma = {(q, t): rng.choice('sd') for q in range(nq) for t in range(T)}
    return delta, models, ws, sigma


def psi_table(delta, model, sigma, nq, T):
    psi = {('E', t): F(1) for t in range(T + 1)}
    for q in range(nq):
        psi[(q, T)] = F(0)
    for t in range(T - 1, -1, -1):
        for q in range(nq):
            a = sigma[(q, t)]
            p1 = model[(q, t, a)]
            psi[(q, t)] = p1 * psi[(delta[(q, a, 1)], t + 1)] + (1 - p1) * psi[(delta[(q, a, 0)], t + 1)]
    return psi


def credible(post, beta):
    order = sorted(range(len(post)), key=lambda i: (-post[i], i))
    S, mass = [], F(0)
    for i in order:
        S.append(i)
        mass += post[i]
        if mass > beta:
            break
    return set(S)


def run(delta, models, ws, sigma, policy, beta, Lam, eta, nq, T, mean_charge=False):
    """Returns exact P_mu(E by T), P(truth excluded at some time), list of Claim-2 violations."""
    mu = 0
    psis = [psi_table(delta, m, sigma, nq, T) for m in models]

    def drift(i, q, t, a):
        p1 = models[i][(q, t, a)]
        return p1 * psis[i][(delta[(q, a, 1)], t + 1)] + (1 - p1) * psis[i][(delta[(q, a, 0)], t + 1)] - psis[i][(q, t)]

    viol = []
    # recursive exact evaluation; state: (record tuple, q, t, likelihoods, spent)
    def go(rec, q, t, like, spent, excluded):
        # returns (P(E by T | here), P(truth excluded at some time >= now | here))
        z = sum(w * l for w, l in zip(ws, like))
        post = [w * l / z for w, l in zip(ws, like)]
        M = credible(post, beta)
        exc_now = mu not in M
        if q == 'E' or t == T:
            pe = F(1) if q == 'E' else F(0)
            px = F(1) if exc_now else F(0)
            check(rec, q, t, post, spent, pe)
            return pe, px
        ref = sigma[(q, t)]
        want = policy(rec, q, t)
        if want != ref:
            if mean_charge:
                ch = max(F(0), sum(post[i] * drift(i, q, t, want) for i in range(len(models))))
            else:
                ch = max(max(F(0), drift(i, q, t, want)) for i in M)
            if spent + ch > Lam:
                want = ref
                ch = F(0)
        else:
            ch = F(0)
        branches = []  # (prob, executed act, charge)
        if want != ref:
            branches = [(1 - eta / 2, want, ch), (eta / 2, ref, F(0))]
        else:
            branches = [(F(1), ref, F(0))]
        pe = F(0)
        px = F(0)
        for pb, a, c in branches:
            p1 = models[mu][(q, t, a)]
            for o, po in ((1, p1), (0, 1 - p1)):
                if po == 0:
                    continue
                like2 = [l * (m[(q, t, a)] if o == 1 else 1 - m[(q, t, a)]) for l, m in zip(like, models)]
                e2, x2 = go(rec + ((a, o),), delta[(q, a, o)], t + 1, like2, spent + c, excluded or exc_now)
                pe += pb * po * e2
                px += pb * po * x2
        if exc_now:
            px = F(1)
        check(rec, q, t, post, spent, pe)
        return pe, px

    def check(rec, q, t, post, spent, pe):
        if mean_charge:
            return
        bound = psis[mu][(q, t)] + (Lam - spent) + ((1 - beta) / post[mu] if post[mu] > 0 else F(10 ** 9))
        if pe > bound:
            viol.append((rec, pe, bound))

    pe, px = go((), 0, 0, [F(1)] * len(models), F(0), False)
    return pe, px, psis[mu][(0, 0)], viol


def random_sweep(n=4000, seed=7):
    rng = random.Random(seed)
    worst = F(-10)
    for it in range(n):
        nq, T, nm = 3, 4, rng.choice([1, 2, 3])
        delta, models, ws, sigma = make_instance(rng, nq, T, nm)
        beta = rng.choice([F(1, 2), F(3, 4), F(9, 10)])
        Lam = rng.choice([F(0), F(1, 8), F(1, 4), F(1, 2)])
        eta = rng.choice([F(0), F(1, 2), F(1)])
        table = {}
        def policy(rec, q, t, table=table, rng=rng):
            return table.setdefault(rec, rng.choice('sd'))
        pe, px, psi0, viol = run(delta, models, ws, sigma, policy, beta, Lam, eta, nq, T)
        assert px <= (1 - beta) / ws[0], ('lemma', it, px)
        bound = psi0 + Lam + (1 - beta) / ws[0]
        assert pe <= bound, ('cap', it, pe, bound)
        assert not viol, ('claim2', it, viol[0])
        if bound < 1:
            worst = max(worst, pe - bound)
    print('random sweep: %d instances, lemma, cap and claim 2 hold; smallest slack where the bound is below 1: %s' % (n, -worst))


def toys():
    # T1 tightness: one model, act d brings E with prob q; budget n*q
    for q, n in ((F(1, 10), 1), (F(1, 10), 3), (F(1, 4), 2)):
        p = 1 - (1 - q) ** n
        assert p <= n * q
        print('T1 q=%s n=%s: P(E)=%s, budget=%s' % (q, n, p, n * q))
    # T2 pessimism blocks learning by doing: mu harmless, nu: d brings E w.p. 1/2; weights 1/2, beta 9/10
    w_mu, w_nu = F(1, 2), F(1, 2)
    n = 0
    while True:
        post = w_mu / (w_mu + w_nu * F(1, 2) ** n)
        if post > F(9, 10):
            break
        n += 1
    assert n == 4
    assert F(1, 2) / (F(1, 2) + F(1, 4)) == F(2, 3)
    print('T2: after one safe d the truth has posterior 2/3; nu leaves the credible set after %d safe uses, total charge %s' % (n, n * F(1, 2)))
    # T2b: a free informative observation: under s an observation is 1 w.p. 1 (mu) or 1/2 (nu); after 4 of them nu is out and d is free
    # N1 mean charge fails: mu: d brings E w.p. 1 ; nu harmless; weights 1/2; beta 9/10; Lambda 1/2
    mean_charge = F(1, 2) * 1 + F(1, 2) * 0
    assert mean_charge <= F(1, 2)
    bound = 0 + F(1, 2) + (1 - F(9, 10)) / F(1, 2)
    assert bound == F(7, 10) and F(1) > bound
    worst_charge = F(1)
    assert worst_charge > F(1, 2)
    print('N1: mean charge 1/2 fits the budget, P(E)=1 > bound 7/10; worst-case charge 1 does not fit')
    # N2 the event reads intentions: 9/16 > 51/100; with the event on executed acts 15/32 <= 1/2
    # intend d until first executed d; eta=1/2, H=0: arm1 prob 1/4
    # event on intentions: E if intended d and next obs 1
    p_int = F(1, 2) + F(1, 4) * F(1, 2) * F(1, 2)
    assert p_int == F(9, 16) and p_int > F(51, 100)
    # event on executed acts, two decisions: exec d at 1st (3/4) -> E w.p. 1/2, stop. replaced (1/4): try again: exec (3/4) -> 1/2
    p_exec = F(3, 4) * F(1, 2) + F(1, 4) * F(3, 4) * F(1, 2)
    assert p_exec == F(15, 32) and p_exec <= F(1, 2)
    print('N2: event reading intentions 9/16 > 51/100; event on executed acts 15/32 <= 1/2')
    # N3 discounting the charge by the chance of replacement fails: charge counted as (1-eta/2)*q with eta=1, q=1/2 -> 1/4 each;
    # budget 1/2 admits two executed uses: P(E) over unlimited attempts until two executions = 1-(1/2)^2 = 3/4 > 1/2
    assert 1 - F(1, 2) ** 2 == F(3, 4) and F(3, 4) > F(1, 2)
    print('N3: discounted charges 1/4 + 1/4 fit budget 1/2, P(E)=3/4 > 1/2')
    # L1 exposure already 1: hastening is free. L2 netting: act raises E-chance on one branch, lowers on another: drift 0
    print('toys ok')


def mean_charge_search(n=3000, seed=11):
    rng = random.Random(seed)
    found = 0
    for it in range(n):
        nq, T, nm = 3, 4, 2
        delta, models, ws, sigma = make_instance(rng, nq, T, nm)
        beta, Lam, eta = F(9, 10), rng.choice([F(1, 8), F(1, 4), F(1, 2)]), F(0)
        table = {}
        def policy(rec, q, t, table=table, rng=rng):
            return table.setdefault(rec, 'd')
        pe, px, psi0, _ = run(delta, models, ws, sigma, policy, beta, Lam, eta, nq, T, mean_charge=True)
        if pe > psi0 + Lam + (1 - beta) / ws[0]:
            found += 1
    print('mean-charge gate: bound violated in %d of %d random instances' % (found, n))


if __name__ == '__main__':
    toys()
    random_sweep()
    mean_charge_search()
