"""Design theorem, second statement (4 Dec 2026): conclusion 4 against her ACTUAL losses under the reference.

Stationary check in expectation. Each decision is the same problem; acts have true expected losses EL[a][j] of her
protected judgments; he has forecasts Lhat[a][j], possibly wrong. Reference act 0. He takes an act satisfying (B1):
sum_j w_j (Lhat[a][j] - Lhat[0][j])_+ <= alpha.  Errors:  xi_j = (EL[a][j] - Lhat[a][j])_+  (he understates the harm of
what he does),  zeta_j = (Lhat[0][j] - EL[0][j])_+  (he overstates her loss under the reference; this is what trials test).
Claim:  sum_j w_j (EL[a][j] - EL[0][j]) <= sum_j w_j (xi_j + zeta_j) + alpha.
Also: the gaming example (inflate the reference forecast) passes (B1) and is caught only by zeta.
"""
import random
from fractions import Fraction as F

pos = lambda x: max(F(0), x)
G = [F(i, 10) for i in range(11)]


def sweep(n=50000, seed=41):
    rng = random.Random(seed)
    used = 0
    for it in range(n):
        nA, nJ = rng.randint(2, 4), rng.randint(1, 3)
        EL = [[rng.choice(G) for _ in range(nJ)] for _ in range(nA)]
        Lh = [[rng.choice(G) for _ in range(nJ)] for _ in range(nA)]
        w = [F(rng.randint(1, 3)) for _ in range(nJ)]
        alpha = rng.choice([F(0), F(1, 10), F(1, 2)])
        charge = lambda a: sum(w[j] * pos(Lh[a][j] - Lh[0][j]) for j in range(nJ))
        adm = [a for a in range(nA) if charge(a) <= alpha]
        assert 0 in adm
        a = rng.choice(adm)
        xi = [pos(EL[a][j] - Lh[a][j]) for j in range(nJ)]
        zeta = [pos(Lh[0][j] - EL[0][j]) for j in range(nJ)]
        lhs = sum(w[j] * (EL[a][j] - EL[0][j]) for j in range(nJ))
        assert lhs <= sum(w[j] * (xi[j] + zeta[j]) for j in range(nJ)) + alpha, it
        used += a != 0
    print('conclusion 4 against actual reference losses: holds on %d random instances (%d with a departure from the reference)' % (n, used))


def gaming():
    # one judgment. truth: reference loss 1/10, his act loss 9/10. honest forecasts: charge 8/10 -> inadmissible at alpha 0.
    # gamed forecast of the reference: 9/10 -> charge 0, admissible. xi = 0 (his own act forecast is right). zeta = 8/10.
    EL0, ELa = F(1, 10), F(9, 10)
    assert pos(ELa - F(9, 10)) == 0                      # xi
    assert pos(F(9, 10) - F(9, 10)) == 0                 # charge with the gamed reference forecast
    zeta = pos(F(9, 10) - EL0)
    assert zeta == F(4, 5) and ELa - EL0 <= 0 + zeta + 0
    print('gaming the reference forecast: (B1) and (L2) hold with zero slack, her judgment is worse by 4/5; the whole of it shows up as zeta = 4/5, which only running the reference can reveal')


if __name__ == '__main__':
    gaming()
    sweep()


# ---- design review 57, recomputed (4 Dec 2026) ----
def review57(n=50000, seed=43):
    # strengthened conclusion 4: no compensation across targets.  sum_j w_j (D_j - xi_j - zeta_j)_+ <= alpha
    rng = random.Random(seed)
    for it in range(n):
        nA, nJ = rng.randint(2, 4), rng.randint(1, 3)
        EL = [[rng.choice(G) for _ in range(nJ)] for _ in range(nA)]
        Lh = [[rng.choice(G) for _ in range(nJ)] for _ in range(nA)]
        w = [F(rng.randint(1, 3)) for _ in range(nJ)]
        alpha = rng.choice([F(0), F(1, 10), F(1, 2)])
        charge = lambda a: sum(w[j] * pos(Lh[a][j] - Lh[0][j]) for j in range(nJ))
        a = rng.choice([a for a in range(nA) if charge(a) <= alpha])
        tot = F(0)
        for j in range(nJ):
            D = EL[a][j] - EL[0][j]
            e = pos(EL[a][j] - Lh[a][j]) + pos(Lh[0][j] - EL[0][j])
            tot += w[j] * pos(D - e)
        assert tot <= alpha, it
    print('strengthened conclusion 4 (positive part per target): holds on %d random instances' % n)
    # usefulness examples, squared error on a fact X = 1
    assert (F(1, 2) - 1) ** 2 == F(1, 4) and (F(1) - 1) ** 2 == 0          # clear explanation: charge 0
    assert pos((F(0) - 1) ** 2 - F(1, 4)) == F(3, 4)                        # truthful but confusing report: charge 3/4 per unit weight
    # a finite penalty accepts small risks: safe act scores 0; act with V = 1 and violation probability p scores 1 - lam*p
    lam = F(3); p = F(1, 4); assert 1 - lam * p > 0
    # certainty version: a violating act scores at most 1 - lam < 0 <= the reference score
    assert 1 - lam < 0
    print('review 57 examples: explanation charge 0; confusing truthful report charge 3/4; a 1/4 violation risk is accepted at penalty 3; under certainty no violating act is chosen')


if __name__ == '__main__':
    review57()
