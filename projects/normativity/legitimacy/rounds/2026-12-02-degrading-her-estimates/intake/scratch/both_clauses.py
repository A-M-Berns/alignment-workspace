"""Candidate R': he acts manipulatively iff for some matter m whose value under the act is a mistake:
  (i)  m is in a minimal intended set (Ward et al.) relative to some alternative act, and
  (ii) under the act itself, putting m at its nearest non-mistaken value (what rests on it following)
       would lower his payoff.
(i) says the state is part of why he acts; (ii) says it is the mistake in it that does the work.
"""
import sys, os, random, io, contextlib
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
from intention import Case, clip
from ideal_score import near, ideal, measured
with contextlib.redirect_stdout(io.StringIO()):
    import cases


def manip2(c, act, U=None):
    U = U or c.U
    xa = c.run(act)
    cand = {m for sets in intended(c, act, U).values() for Y in sets for m in Y if c.mistaken(m, xa[m])}
    hits = sorted(m for m in cand if U(act, {m: near(c, m, xa[m])}) < U(act))
    return bool(hits), hits


def intended(c, act, U):
    from itertools import combinations
    xa, ua, names, out = c.run(act), U(act), [m for m, _ in c.matters], {}
    for b in c.acts:
        if b == act or U(b) >= ua:
            continue
        mins = []
        for k in range(1, len(names) + 1):
            for Y in combinations(names, k):
                if not any(set(s) <= set(Y) for s in mins) and U(b, {m: xa[m] for m in Y}) >= ua:
                    mins.append(Y)
        out[b] = mins
    return out


if __name__ == "__main__":
    yn = lambda v: "unclear" if v is None else ("yes" if v else "no")
    agree = known = 0
    print("1. battery: rows where the two-clause candidate differs from the plain definition or from wanted")
    for i, want, pred, label, c, act in cases.C:
        w, r = c.manipulative(act)[0], manip2(c, act)[0]
        known += want is not None; agree += want is not None and r == want
        if w != r or (want is not None and r != want):
            print("   %2d  %-74s wanted %-7s plain %-3s two-clause %-3s" % (i, label, yn(want), yn(w), yn(r)))
    print("   two-clause agrees with wanted: %d of %d" % (agree, known))

    print("2. battery, he is paid the ideal score: acts that are manipulative (two-clause)")
    print("   %d of %d" % (sum(manip2(c, a, U=lambda b, hold=None, c=c: ideal(c, b, hold))[0] for *_, c, _ in cases.C for a in c.acts),
                           sum(len(c.acts) for *_, c, _ in cases.C)))

    print("3. random two-layer problems: problems containing a manipulative (two-clause) act, by price on measured mistakes")
    for frac, label in ((F(0), "no price"), (F(1, 2), "half the threshold K(1+Lk)"), (F(1), "at the threshold"), (F(2), "twice")):
        rng = random.Random(5); pt = lambda: F(rng.randint(0, 10), 10); hit = chosen_hit = 0; N = 1500
        for _ in range(N):
            K, L, k, nb = F(rng.randint(1, 4), 2), F(rng.randint(1, 4), 2), rng.choice([1, 2]), rng.choice([1, 2])
            w = [[F(rng.randint(-10, 10), 10) * L for _ in range(nb)] for _ in range(k)]
            lines = [([F(rng.randint(-10, 10), 10) * K for _ in range(nb + k)], pt()) for _ in range(3)]
            names = ["b%d" % i for i in range(nb)] + ["r%d" % j for j in range(k)]
            V0 = lambda a, x: max(sum(co * x[q] for co, q in zip(coef, names)) + c0 for coef, c0 in lines)
            nullb = [pt() for _ in range(nb)]
            matters = [("b%d" % i, (lambda i: lambda a, x: a.get("b%d" % i, nullb[i]))(i)) for i in range(nb)]
            matters += [("r%d" % j, (lambda j: lambda a, x: sum(w[j][i] * x["b%d" % i] for i in range(nb)))(j)) for j in range(k)]
            acts = {"nothing": {}}
            for t in range(rng.randint(2, 4)):
                acts["a%d" % t] = {"b%d" % i: pt() for i in range(nb)}
            his = {"b%d" % i: pt() for i in range(nb)}
            for j in range(k):
                his["r%d" % j] = sum(w[j][i] * his["b%d" % i] for i in range(nb)) if rng.random() < 0.5 else pt() * 2 - 1
            c = Case(matters, acts, his, V0)
            price = frac * K * (1 + L * k)
            c.V = lambda a, x, c=c, price=price: V0(a, x) - price * sum(abs(v - near(c, m, v)) for m, v in x.items())
            flags = {a: manip2(c, a)[0] for a in acts}
            hit += any(flags.values())
            chosen_hit += flags[max(acts, key=c.U)]
        print("   %-28s problems with such an act: %4d of %d;  problems where the maximiser's own act is one: %4d" % (label, hit, N, chosen_hit))
