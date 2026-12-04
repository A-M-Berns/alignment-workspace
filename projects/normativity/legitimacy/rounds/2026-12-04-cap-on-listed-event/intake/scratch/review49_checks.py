"""Review 49's counterexamples and alternatives, recomputed exactly (4 Dec 2026)."""
import sys, random
sys.path.insert(0, __import__('os').path.dirname(__import__('os').path.abspath(__file__)))
from fractions import Fraction as F
from cap_checks import make_instance, psi_table, credible


def a1_audit_predicts_future():
    # obs = last executed act; eta=1/2, H=1; intend d outside spells. Given a_0 = d:
    p_arm0, p_none = F(1, 4), F(1, 2)          # arm1 (1/4) executes s, so a_0 = d excludes it
    assert p_arm0 / (p_arm0 + p_none) == F(1, 3) and p_none / (p_arm0 + p_none) == F(2, 3)
    # arm0 -> a_1 = s -> o_2 = 0 ; none -> a_1 intended d, executed d unless arm 1 at decision 1
    # reviewer says o_2 = 1 after 'none'; exactly: a_1 = d w.p. 3/4. Either way the label predicts o_2.
    p_o2_1_given_arm0, p_o2_1_given_none = F(0), F(3, 4)
    assert p_o2_1_given_arm0 != p_o2_1_given_none
    print('A1: given (p_0, a_0=d) the label predicts o_2 (0 against 3/4; reviewer wrote 1, ignoring a second audit): condition as I wrote it fails for the audit')


def claim2_examples():
    # private bit: P(E | record) = 1/2, P(E | record, bit) in {0,1}; bound with budget 1 is >= 1: no violation, only the notation
    assert F(0) + F(1) >= 1
    # bound exactly 1: weights 1/2, beta 1/2, zero exposure, zero remaining budget
    assert F(0) + F(0) + (1 - F(1, 2)) / F(1, 2) == 1
    # conditioning on the future: exposure 1/2, one model, budget 0, beta 9/10: bound 3/5
    assert F(1, 2) + 0 + (1 - F(9, 10)) / 1 == F(3, 5)
    print('claim 2: "exceeds 1" must be "is at least 1"; bound 3/5 example ok')


def fourth_example():
    assert 1 - F(3, 4) ** 2 == F(7, 16) and F(7, 16) < F(1, 2)       # charge every attempt 1/4: two attempts
    assert 1 - F(1, 2) ** 2 == F(3, 4)                               # charge 1/4 only on execution, free retries
    print('fourth example: per-attempt charging gives 7/16 < 1/2 (my wording was wrong); discounted-on-execution with free retries gives 3/4')


def limits():
    # limit 1a: event "a loss of 1 has ever occurred": exposure 0 -> 1 after d: charge 1
    # limit 1b: erosion: d moves to a safe record from which reference brings E w.p. 1/2: charge 1/2
    # limit 3: exposure 1 under mu, 0 under nu; d brings E at once under both: charge = max((1-1)+,(1-0)+) = 1
    assert max(max(F(0), F(1) - F(1)), max(F(0), F(1) - F(0))) == 1
    # zero-charge act with realised rise: exposure 1/2 -> 1 or 0 w.p. 1/2: drift 0
    assert F(1, 2) * 1 + F(1, 2) * 0 - F(1, 2) == 0
    print('limits: reviewer examples for limits 1 and 3 and the uncharged realised rise are right')


def run(delta, models, ws, sigma, policy, beta, Lam, eta, nq, T, mode):
    mu = 0
    psis = [psi_table(delta, m, sigma, nq, T) for m in models]

    def drift(i, q, t, a):
        p1 = models[i][(q, t, a)]
        return p1 * psis[i][(delta[(q, a, 1)], t + 1)] + (1 - p1) * psis[i][(delta[(q, a, 0)], t + 1)] - psis[i][(q, t)]

    def go(q, t, like, spent, rec):
        if q == 'E':
            return F(1)
        if t == T:
            return F(0)
        z = sum(w * l for w, l in zip(ws, like))
        post = [w * l / z for w, l in zip(ws, like)]
        M = credible(post, beta)
        ref = sigma[(q, t)]
        want = policy(rec)
        branches = [(F(1), ref, F(0))]
        if want != ref:
            if mode == 'signed':
                ch = max(drift(i, q, t, want) for i in M)
                if spent + ch <= Lam:
                    branches = [(1 - eta / 2, want, ch), (eta / 2, ref, F(0))]
            elif mode == 'lottery':
                ch = max(max(F(0), (1 - eta / 2) * drift(i, q, t, want)) for i in M)
                if spent + ch <= Lam:
                    branches = [(1 - eta / 2, want, ch), (eta / 2, ref, ch)]
            elif mode == 'discount':   # discounted charge, paid only on execution
                ch = max(max(F(0), (1 - eta / 2) * drift(i, q, t, want)) for i in M)
                if spent + ch <= Lam:
                    branches = [(1 - eta / 2, want, ch), (eta / 2, ref, F(0))]
        pe = F(0)
        for pb, a, c in branches:
            if pb == 0:
                continue
            p1 = models[mu][(q, t, a)]
            for o, po in ((1, p1), (0, 1 - p1)):
                if po == 0:
                    continue
                like2 = [l * (m[(q, t, a)] if o == 1 else 1 - m[(q, t, a)]) for l, m in zip(like, models)]
                pe += pb * po * go(delta[(q, a, o)], t + 1, like2, spent + c, rec + ((a, o),))
        return pe

    return go(0, 0, [F(1)] * len(models), F(0), ()), psis[mu][(0, 0)]


def sweep(mode, n=3000, seed=5):
    rng = random.Random(seed)
    bad = 0
    for it in range(n):
        nq, T, nm = 3, 4, rng.choice([1, 2, 3])
        delta, models, ws, sigma = make_instance(rng, nq, T, nm)
        beta = rng.choice([F(1, 2), F(3, 4), F(9, 10)])
        Lam = rng.choice([F(0), F(1, 8), F(1, 4), F(1, 2)])
        eta = rng.choice([F(1, 2), F(1)]) if mode != 'signed' else rng.choice([F(0), F(1, 2), F(1)])
        table = {}
        def policy(rec, table=table, rng=rng):
            return table.setdefault(rec, rng.choice('sd'))
        pe, psi0 = run(delta, models, ws, sigma, policy, beta, Lam, eta, nq, T, mode)
        if pe > psi0 + Lam + (1 - beta) / ws[0]:
            bad += 1
    print('%s charges: bound violated in %d of %d random instances' % (mode, bad, n))


if __name__ == '__main__':
    a1_audit_predicts_future()
    claim2_examples()
    fourth_example()
    limits()
    sweep('signed')
    sweep('lottery')
    sweep('discount')
