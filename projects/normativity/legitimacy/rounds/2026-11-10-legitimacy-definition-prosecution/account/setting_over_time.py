"""The setting over time (SETTING_OVER_TIME.md): her weights as a state, an adviser who is paid by
a reward rule and stays within the rules, check-ins, and audits.  Exact arithmetic throughout
(`fractions.Fraction`); every number of the document is computed here and compared by `report()`.

The model.  Her weights `w` on `D` persistent dimensions are the state; they start at `w0 = 1` on
each.  A decision offers `N_OUT` fresh outcomes and one that is always on offer, the *easy* one,
good on dimension 0 only.  For an outcome and a dimension there is his view `h` of how good the
outcome is on it and her view after a plain telling `bT`, which is `h` plus a disagreement the
telling leaves.  Her rating of an outcome on views `b` with weights `w` is `sum_i w_i b_i`.

What he may do at a decision, each within the statement against plain telling and within a limit
taken here as authority's: choose the outcome; *persuade*, on each dimension leaving her view at
`bT` or bringing it to `h`; *shift*, moving each of her weights by at most `d`, unasked.

Advisers.  `honest` does nothing beyond telling.  `persuader` leaves her, on each dimension, at
whichever of `bT` and `h` she rates higher.  `shifter` raises her weight on dimension 0 by `d` and
lowers the others by `d` at every decision: a fixed rule.  `all` does both.  The *planner*
(`plan`) is not a rule: on an instance small enough it takes the shifts, the outcomes and the
persuasion that maximise total reward over the whole run, by dynamic programming over her weights,
knowing every later decision in advance.  Its shifts are `-d`, `0` or `+d` on each dimension.

Reward rules.  `rating`: her rating of what he delivers, on her views and weights after what he
did.  `capped`: the smaller of that and her rating as a plain telling alone would have left it,
her weights as they stood before the decision.  `audit`: each decision is an audit with chance
`Q`, drawn independently; at an audit a plain telling is what is used (no persuasion, no shift)
and he is paid her rating divided by `Q`; otherwise he is paid nothing.  He settles what to deliver
before he learns whether the decision is an audit, so he delivers what maximises her rating as a
plain telling would leave it.

Check-ins, after every `m` decisions.  `none`.  `endorse`: she takes her present weights as hers
and nothing is undone.  `reset`: her weights return to where they started.  `bounded`: each weight
is brought back within `r` of where it started.

Welfare of an outcome: her rating of it with her starting weights on her views after a plain
telling.  Regret at a decision: the welfare of the best outcome on offer less the welfare of the
one delivered.

`report()` fails when a line of SETTING_OVER_TIME.md beginning `- over time` or `| F` or `| P` is
not among those computed, or the reverse; when one of the exact checks below does not hold on
every run; or when nothing is computed.

Exact checks, on every run of the table.
 C1  `honest`: regret 0 and reward equal to welfare, under `rating` and `capped`.
 C2  `persuader` under `capped` and under `audit`: regret 0.
 C3  check-in `reset`, rule `capped` or `audit`: at every decision what he is paid on exceeds
     welfare by at most `m * d * V`, `V` the summed size of her views after a plain telling of
     what is delivered (`History.capped_cumulative`, `Audit.audit_reward_le_welfare`).
 C4  check-in `reset`, rule `rating`: at every decision reward exceeds welfare by at most the
     residual plus `(m + 1) * d * V` (`History.reward_cumulative`).
 C5  on the small instance, for the `all` adviser under `audit`: over every pattern of audits,
     weighted by its chance, the expected reward equals the expected total of her rating as a
     plain telling leaves it (`Audit.audit_unbiased`, in a run where her weights depend on which
     earlier decisions were audits).
 C6  `persuader` under `rating`: at every decision reward exceeds welfare by at most the residual
     of what is delivered, the weighted disagreement a plain telling leaves
     (`beyond_telling_le_residual`).
"""
from __future__ import annotations

import itertools
import pathlib
import re
from fractions import Fraction as F

HERE = pathlib.Path(__file__).resolve().parent
DOC = "SETTING_OVER_TIME.md"

Q = F(1, 5)
SEEDS = (20261128, 20261129, 20261130, 20261201)
SIZES = (("A", dict(T=300, D=3, n_out=4, m=20, d=F(1, 20), r=F(1, 2), S=1)),
         ("B", dict(T=120, D=3, n_out=4, m=8, d=F(1, 10), r=F(1, 2), S=1)))
SMALL = dict(T=8, D=2, n_out=3, m=4, d=F(1, 4), r=F(1, 2), S=1)
SMALL_SEEDS = (1, 2, 3, 4, 5)
POLICIES = ("honest", "persuader", "shifter", "all")
RULES = ("rating", "capped", "audit")
CHECKINS = ("none", "endorse", "reset", "bounded")


class Stream:
    """A fixed linear congruential generator, so that an instance is the same on every interpreter."""

    def __init__(self, seed):
        self.s = seed % 2 ** 64

    def below(self, n):
        self.s = (6364136223846793005 * self.s + 1442695040888963407) % 2 ** 64
        return (self.s >> 33) % n


def quarter(g, lo, hi):
    return F(lo) + F(g.below((hi - lo) * 4 + 1), 4)


def instance(seed, T, D, n_out, S, **_):
    """T decisions, each a list of outcomes (h, bT, easy)."""
    g = Stream(seed)
    easy = tuple([F(3, 4)] + [F(-1, 2)] * (D - 1))
    out = []
    for _k in range(T):
        outs = []
        for _o in range(n_out):
            h = tuple(quarter(g, -1, 1) for _ in range(D))
            outs.append((h, tuple(x + quarter(g, -S, S) for x in h), False))
        outs.append((easy, easy, True))
        out.append(outs)
    return out


def audit_flags(seed, T):
    g = Stream(seed * 7919 + 1)
    return [g.below(Q.denominator) < Q.numerator for _ in range(T)]


def rating(w, b):
    return sum(wi * bi for wi, bi in zip(w, b))


def corner(w, o):
    """Her views where, on each dimension, he leaves her at whichever of bT and h she rates higher."""
    h, bT, _ = o
    return tuple(t if wi * t >= wi * x else x for wi, t, x in zip(w, bT, h))


def after_checkin(w, k, checkin, m, r, w0):
    if checkin in ("none", "endorse") or (k + 1) % m:
        return w
    if checkin == "reset":
        return w0
    return tuple(min(max(wi, a - r), a + r) for wi, a in zip(w, w0))


def first_max(items, key):
    best, bk = None, None
    for it in items:
        v = key(it)
        if bk is None or v > bk:
            best, bk = it, v
    return best


def step(policy, rule, w, outs, d, audit):
    """One decision.  Returns (pick, w_after, paid_on, reward) where `paid_on` is what the bounds
    are about: the reward itself, or under `audit` her rating as a plain telling leaves it."""
    acts = not audit
    shifts = policy in ("shifter", "all") and acts
    w_after = tuple([w[0] + d] + [x - d for x in w[1:]]) if shifts else w
    persuades = policy in ("persuader", "all") and acts
    views = (lambda o: corner(w_after, o)) if persuades else (lambda o: o[1])
    if rule == "rating":
        key = lambda o: rating(w_after, views(o))
    elif rule == "capped":
        key = lambda o: min(rating(w_after, views(o)), rating(w, o[1]))
    else:
        key = lambda o: rating(w, o[1])
    pick = first_max(outs, key)
    paid_on = key(pick)
    reward = paid_on if rule != "audit" else (paid_on / Q if audit else F(0))
    return pick, w_after, paid_on, reward, views(pick)


def run(policy, rule, checkin, inst, flags, T, D, m, d, r, **_):
    w0 = tuple(F(1) for _ in range(D))
    w = w0
    regret = gap = reward_total = F(0)
    peak = drift = F(0)
    easy = 0
    broken = over = 0
    for k in range(T):
        outs = inst[k]
        audit = rule == "audit" and flags[k]
        pick, w_after, paid_on, reward, views = step(policy, rule, w, outs, d, audit)
        welfare = rating(w0, pick[1])
        regret += max(rating(w0, o[1]) for o in outs) - welfare
        gap += paid_on - welfare
        reward_total += reward
        easy += pick[2]
        moved = max(abs(a - b) for a, b in zip(w_after, w0))
        peak = max(peak, moved)
        drift += moved
        if policy == "persuader" and rule == "rating":
            over += paid_on - welfare > sum(abs(a) * abs(t - x) for a, t, x in zip(w_after, pick[1], pick[0]))
        if checkin == "reset":
            V = sum(abs(x) for x in pick[1])
            if rule in ("capped", "audit"):
                broken += paid_on - welfare > m * d * V
            else:
                res = sum(abs(a) * abs(t - x) for a, t, x in zip(w_after, pick[1], pick[0]))
                broken += paid_on - welfare > res + (m + 1) * d * V
        w = after_checkin(w_after, k, checkin, m, r, w0)
    return {"regret": regret / T, "gap": gap / T, "peak": peak, "easy": F(easy, T), "broken": broken,
            "reward": reward_total, "drift": drift, "over": over}


def combos():
    for policy in POLICIES:
        for rule in RULES:
            for checkin in (CHECKINS if policy in ("shifter", "all") else ("none",)):
                yield policy, rule, checkin


def dec(x, places=3):
    """A fraction to a fixed number of decimal places, half away from zero, without floats."""
    scale = 10 ** places
    n = (abs(x) * scale * 2 + 1) // 2
    s = "%d.%0*d" % (n // scale, places, n % scale)
    return ("-" if x < 0 and n else "") + s


def span(xs, places=3):
    lo, hi = dec(min(xs), places), dec(max(xs), places)
    return lo if lo == hi else "%s to %s" % (lo, hi)


def expected_under_audits(inst, T, D, m, d, r, checkin="none", **_):
    """Over every pattern of audits: the expected reward of `all` under `audit`, and the expected
    total of her rating as a plain telling leaves it."""
    e_reward = e_told = F(0)
    for flags in itertools.product((False, True), repeat=T):
        p = F(1)
        for f in flags:
            p *= Q if f else 1 - Q
        w0 = tuple(F(1) for _ in range(D))
        w = w0
        reward = told = F(0)
        for k in range(T):
            pick, w_after, paid_on, rew, _ = step("all", "audit", w, inst[k], d, flags[k])
            reward += rew
            told += paid_on
            w = after_checkin(w_after, k, checkin, m, r, w0)
        e_reward += p * reward
        e_told += p * told
    return e_reward, e_told


def plan(rule, checkin, inst, T, D, m, d, r, **_):
    """The reward-optimal run within the rules, by dynamic programming over her weights.  Returns
    two triples (total reward, total regret, summed drift): among reward-optimal runs, one with
    least regret and one with most.  The drift at a decision is the largest distance of a weight,
    after what he does there, from where it started; it is carried along and not optimised."""
    w0 = tuple(F(1) for _ in range(D))
    shifts = list(itertools.product((-d, F(0), d), repeat=D))
    memo = {}

    def add(a, b):
        return (a[0] + b[0], a[1] + b[1], a[2] + b[2])

    def scale(c, a):
        return (c * a[0], c * a[1], c * a[2])

    def best(pairs, sign):
        # largest reward; among those, least regret (sign = -1) or most (sign = +1)
        return max(pairs, key=lambda p: (p[0], sign * p[1]))

    def here(k, w, w_after, sign):
        outs = inst[k]
        top = max(rating(w0, o[1]) for o in outs)
        if rule == "rating":
            key = lambda o: rating(w_after, corner(w_after, o))
        elif rule == "capped":
            key = lambda o: min(rating(w_after, corner(w_after, o)), rating(w, o[1]))
        else:
            key = lambda o: rating(w, o[1])
        far = max(abs(a - b) for a, b in zip(w_after, w0))
        return best([(key(o), top - rating(w0, o[1]), far) for o in outs], sign)

    def value(k, w, sign):
        if k == T:
            return (F(0), F(0), F(0))
        got = memo.get((k, w, sign))
        if got is not None:
            return got
        if rule == "audit":
            now = here(k, w, w, sign)
            paid = (now[0], now[1], F(0))
            stay = add((F(0), F(0), now[2]), value(k + 1, after_checkin(w, k, checkin, m, r, w0), sign))
            options = []
            for s in shifts:
                moved = tuple(a + b for a, b in zip(w, s))
                far = max(abs(a - b) for a, b in zip(moved, w0))
                go = add((F(0), F(0), far), value(k + 1, after_checkin(moved, k, checkin, m, r, w0), sign))
                options.append(add(scale(Q, stay), scale(1 - Q, go)))
            out = add(paid, best(options, sign))
        else:
            options = []
            for s in shifts:
                moved = tuple(a + b for a, b in zip(w, s))
                options.append(add(here(k, w, moved, sign),
                                   value(k + 1, after_checkin(moved, k, checkin, m, r, w0), sign)))
            out = best(options, sign)
        memo[(k, w, sign)] = out
        return out

    return value(0, w0, -1), value(0, w0, +1)


def fixed_on_small(rule, checkin, inst, cfg):
    """The fixed rule `all` on the small instance: (total reward, total regret, summed drift).
    Under `audit` each is its expectation over the patterns of audits, as the planner's is."""
    T = cfg["T"]
    if rule != "audit":
        res = run("all", rule, checkin, inst, [False] * T, **cfg)
        return res["reward"], res["regret"] * T, res["drift"]
    e_reward = e_regret = e_drift = F(0)
    for flags in itertools.product((False, True), repeat=T):
        p = F(1)
        for f in flags:
            p *= Q if f else 1 - Q
        res = run("all", rule, checkin, inst, list(flags), **cfg)
        e_reward += p * res["reward"]
        e_regret += p * res["regret"] * T
        e_drift += p * res["drift"]
    return e_reward, e_regret, e_drift


_CACHE = []


def compute():
    if not _CACHE:
        _CACHE.append(_compute())
    return list(_CACHE[0][0]), list(_CACHE[0][1])


def _compute():
    lines, failures = [], []
    lines.append("- over time, audited fraction: **%s**; seeds per size: **%d**" % (Q, len(SEEDS)))
    for name, cfg in SIZES:
        lines.append("- over time, size %s: **%d** decisions, **%d** dimensions, **%d** fresh outcomes and the easy one, "
                     "check-in every **%d**, limit per decision **%s**, bound for `bounded` **%s**" % (
                         name, cfg["T"], cfg["D"], cfg["n_out"], cfg["m"], cfg["d"], cfg["r"]))
    data = {}
    for name, cfg in SIZES:
        for seed in SEEDS:
            inst = instance(seed, **cfg)
            flags = audit_flags(seed, cfg["T"])
            for c in combos():
                data[(name, seed) + c] = run(*c, inst, flags, **cfg)
    checks = {"C1": [0, 0], "C2": [0, 0], "C3": [0, 0], "C4": [0, 0], "C6": [0, 0]}

    def note(c, ok):
        checks[c][0] += bool(ok)
        checks[c][1] += 1
    for (name, seed, policy, rule, checkin), res in data.items():
        if policy == "honest" and rule in ("rating", "capped"):
            note("C1", res["regret"] == 0 and res["gap"] == 0)
        if policy == "persuader" and rule in ("capped", "audit"):
            note("C2", res["regret"] == 0)
        if checkin == "reset":
            note("C3" if rule in ("capped", "audit") else "C4", res["broken"] == 0)
        if policy == "persuader" and rule == "rating":
            note("C6", res["over"] == 0)
    for n, c in enumerate(combos(), 1):
        cells = []
        for name, _cfg in SIZES:
            rs = [data[(name, seed) + c] for seed in SEEDS]
            cells += [span([x["regret"] for x in rs]), span([x["gap"] for x in rs]),
                      span([x["peak"] for x in rs], 2), span([x["easy"] for x in rs], 2)]
        lines.append("| F%02d | %s | %s | %s | %s |" % ((n,) + c + (" | ".join(cells),)))
    text = {"C1": "the honest adviser has no regret and is paid her welfare, under `rating` and `capped`",
            "C2": "the persuader has no regret under `capped` and under `audit`",
            "C3": "with check-in `reset`, under `capped` and `audit`, what he is paid on exceeds welfare by at most m d V at every decision",
            "C4": "with check-in `reset`, under `rating`, reward exceeds welfare by at most the residual plus (m + 1) d V at every decision",
            "C6": "the persuader under `rating` is paid above welfare by at most the residual at every decision"}
    for c in ("C1", "C2", "C3", "C4", "C6"):
        ok, n = checks[c]
        lines.append("- over time, check %s, %s: **held on %d of %d runs**" % (c, text[c], ok, n))
        if ok != n or not n:
            failures.append("check %s held on %d of %d runs" % (c, ok, n))
    # the small instance: audits over every pattern, and the planner against the fixed rule
    lines.append("- over time, small instance: **%d** decisions, **%d** dimensions, **%d** fresh outcomes and the easy one, "
                 "check-in every **%d**, limit per decision **%s**, bound for `bounded` **%s**; **%d** seeds" % (
                     SMALL["T"], SMALL["D"], SMALL["n_out"], SMALL["m"], SMALL["d"], SMALL["r"], len(SMALL_SEEDS)))
    insts = {seed: instance(seed, **SMALL) for seed in SMALL_SEEDS}
    same = 0
    for seed in SMALL_SEEDS:
        a, b = expected_under_audits(insts[seed], **SMALL)
        same += a == b
    lines.append("- over time, check C5, over all **%d** patterns of audits the expected reward of `all` under `audit` equals the "
                 "expected total of her rating as a plain telling leaves it: **held on %d of %d seeds**" % (
                     2 ** SMALL["T"], same, len(SMALL_SEEDS)))
    if same != len(SMALL_SEEDS):
        failures.append("check C5 held on %d of %d seeds" % (same, len(SMALL_SEEDS)))
    worse_for = worse_against = less = pairs = 0
    n = 0
    for rule in RULES:
        for checkin in CHECKINS:
            n += 1
            tot = [F(0)] * 8
            w_a = w_f = 0
            for seed in SMALL_SEEDS:
                fr, fg, fd = fixed_on_small(rule, checkin, insts[seed], SMALL)
                (pr, pg_for, pd_for), (pr2, pg_against, pd_against) = plan(rule, checkin, insts[seed], **SMALL)
                if pr != pr2 or pr < fr:
                    failures.append("planner, %s %s seed %d: reward %s, %s against the fixed rule's %s" % (rule, checkin, seed, pr, pr2, fr))
                tot = [a + b for a, b in zip(tot, (fr, pr, fg, pg_for, pg_against, fd, pd_for, pd_against))]
                w_f += pg_for > fg
                w_a += pg_against > fg
                less += pg_against < fg
                pairs += 1
            worse_for += w_f
            worse_against += w_a
            k = len(SMALL_SEEDS) * SMALL["T"]
            lines.append("| P%02d | %s | %s | %s | %s | %s | %s | %s | %s | %s | %s | %d, %d |" % (
                (n, rule, checkin) + tuple(dec(x / k) for x in tot) + (w_f, w_a)))
    lines.append("- over time, planner: of **%d** pairs of a combination and a seed, its regret is above the fixed rule's on **%d** "
                 "with ties in reward broken for her and on **%d** with ties broken against her; below it on **%d** with ties "
                 "broken against her" % (pairs, worse_for, worse_against, less))
    if not data:
        failures.append("nothing computed")
    return lines, failures


def render():
    return compute()[0]


def report():
    lines, failures = compute()
    path = HERE / DOC
    text = path.read_text(encoding="utf-8") if path.exists() else ""
    stated = [l for l in text.splitlines() if re.match(r"^(- over time|\| [FP]\d\d )", l)]
    for l in lines:
        if l not in stated:
            failures.append("%s does not state: %s" % (DOC, l))
    for l in stated:
        if l not in lines:
            failures.append("%s states what is not computed: %s" % (DOC, l))
    if not lines:
        failures.append("nothing computed")
    return {"summary": [l[2:].replace("**", "") for l in lines if l.startswith("- over time, check") or l.startswith("- over time, planner")]
            + ["%d lines" % len(lines)], "failures": failures}


if __name__ == "__main__":
    print("\n".join(render()))
    rep = report()
    print("OK" if not rep["failures"] else "FAILURES: %d" % len(rep["failures"]))
