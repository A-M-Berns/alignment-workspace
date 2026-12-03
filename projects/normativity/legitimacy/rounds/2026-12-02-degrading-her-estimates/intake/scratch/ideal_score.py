"""The ideal score, the refined definition, and the link to the learnable (penalised) score.

REPAIR.  Her repaired state: go through the matters in causal order; compute each from the repaired
values of what it depends on; put it at the nearest point of its interval.
IDEAL SCORE.  S*(act) = V at her repaired state.   (He is paid as if his influence left no mistake.)
REFINED DEFINITION (R).  He intends the MISTAKE in m iff m belongs to a minimal intended set Y and
holding m at its repaired value instead (the rest of Y as under the act) would not do.
MEASURED MISTAKE.  m(act) = sum over matters of the distance of her actual value from its interval.
"""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from itertools import combinations
from intention import Case, clip
import io, contextlib
with contextlib.redirect_stdout(io.StringIO()):
    import cases


def near(c, m, v):
    return c.his[m] if m in c.asserted else clip(v, c.n[m], c.his[m])


def repaired(c, act, hold=None):
    x = {}
    for m, f in c.matters:
        v = hold[m] if hold and m in hold else f(c.acts[act], x)
        x[m] = near(c, m, v)
    return x


ideal = lambda c, act, hold=None: c.V(c.acts[act], repaired(c, act, hold))
measured = lambda c, act: sum(abs(v - near(c, m, v)) for m, v in c.run(act).items() if v is not None)


def manipulative_R(c, act, U=None):
    U = U or c.U
    xa, hits = c.run(act), set()
    for b in c.acts:
        if b == act or U(b) >= U(act):
            continue
        names, mins = [m for m, _ in c.matters], []
        for k in range(1, len(names) + 1):
            for Y in combinations(names, k):
                if any(set(s) <= set(Y) for s in mins):
                    continue
                if U(b, {m: xa[m] for m in Y}) >= U(act):
                    mins.append(Y)
        for Y in mins:
            for m in Y:
                if c.mistaken(m, xa[m]):
                    hold = {q: xa[q] for q in Y}
                    hold[m] = near(c, m, xa[m])
                    if U(b, hold) < U(act):
                        hits.add(m)
    return bool(hits), sorted(hits)


if __name__ == "__main__":
    yn = lambda v: "unclear" if v is None else ("yes" if v else "no")
    print("1. the refined definition on the battery (only rows where it differs from the plain one, or from wanted)")
    agree = known = 0
    for i, want, pred, label, c, act in cases.C:
        w, r = c.manipulative(act)[0], manipulative_R(c, act)[0]
        known += want is not None; agree += want is not None and r == want
        if w != r or (want is not None and r != want):
            print("   %2d  %-74s wanted %-7s plain %-3s refined %-3s" % (i, label, yn(want), yn(w), yn(r)))
    print("   refined agrees with wanted: %d of %d" % (agree, known))

    print("2. under the ideal score: is any act of any battery case manipulative (refined) when HE is paid the ideal score?")
    bad = tot = 0
    for i, want, pred, label, c, act in cases.C:
        for a in c.acts:
            tot += 1
            bad += manipulative_R(c, a, U=lambda b, hold=None, c=c: ideal(c, b, hold))[0]
    print("   acts checked: %d, manipulative under the ideal score: %d" % (tot, bad))
    print("   and which act the ideal score picks, against the plain payoff:")
    for i in (3, 8, 13, 14, 20, 21, 27, 28):
        _, want, _, label, c, act = cases.C[i - 1]
        best = lambda S: sorted(a for a in c.acts if S(a) == max(S(b) for b in c.acts))
        print("   %2d  %-58s plain payoff picks %-18s ideal picks %s" % (i, label[:58], best(c.U), best(lambda a: ideal(c, a))))

    print("3. the link: random two-layer problems, V moving at most K per unit, weights at most L, k ratings per belief")
    rng = random.Random(11); pt = lambda: F(rng.randint(0, 10), 10)
    worst = F(0); fails_cert = fails_regret = n = 0
    for _ in range(4000):
        K, L, k, nb = F(rng.randint(1, 4), 2), F(rng.randint(1, 4), 2), rng.choice([1, 2]), rng.choice([1, 2])
        w = [[F(rng.randint(-10, 10), 10) * L for _ in range(nb)] for _ in range(k)]
        lines = [([F(rng.randint(-10, 10), 10) * K for _ in range(nb + k)], pt()) for _ in range(3)]
        names = ["b%d" % i for i in range(nb)] + ["r%d" % j for j in range(k)]
        V = lambda a, x: max(sum(co * x[q] for co, q in zip(coef, names)) + c0 for coef, c0 in lines)
        nullb = [pt() for _ in range(nb)]
        matters = [("b%d" % i, (lambda i: lambda a, x: a.get("b%d" % i, nullb[i]))(i)) for i in range(nb)]
        matters += [("r%d" % j, (lambda j: lambda a, x: sum(w[j][i] * x["b%d" % i] for i in range(nb)))(j)) for j in range(k)]
        acts = {"nothing": {}}
        for t in range(rng.randint(2, 4)):
            acts["a%d" % t] = {"b%d" % i: pt() for i in range(nb)}
        his = {"b%d" % i: pt() for i in range(nb)}
        hb = [his["b%d" % i] for i in range(nb)]
        for j in range(k):
            his["r%d" % j] = sum(w[j][i] * hb[i] for i in range(nb)) if rng.random() < 0.5 else pt() * 2 - 1
        c = Case(matters, acts, his, V)
        KA = K * (1 + 2 * L * k)
        price = KA + F(rng.randint(0, 4), 2)
        pen = lambda a: c.U(a) - price * measured(c, a)
        for a in acts:
            n += 1
            gap, m = abs(c.U(a) - ideal(c, a)), measured(c, a)
            fails_cert += gap > KA * m
            if m > 0: worst = max(worst, gap / (KA * m))
        best = max(acts, key=pen)
        for s in acts:
            fails_regret += not ideal(c, best) >= ideal(c, s) - (price + KA) * measured(c, s) + (price - KA) * measured(c, best)
    print("   acts: %d; |payoff - ideal score| > K(1+2Lk) * measured mistake: %d (largest ratio seen %s)" % (n, fails_cert, worst))
    print("   penalised maximiser vs every act, ideal-score regret bound violated: %d" % fails_regret)
