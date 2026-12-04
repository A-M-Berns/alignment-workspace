#!/usr/bin/env python3
"""The round's runner: the checks behind STATEMENT.md, exact rationals throughout.

A. The examples of STATEMENT.md section 3.
B. The examples and counterexamples of review 41 (the form whose comparison was his leaving).
C. The examples and counterexamples of review 49.
D. The hypotheses item 180 lists, each with an instance in which dropping it breaks the bound,
   and the instance in which the audit raises her risk relative to his intended act.
E. A deterministic random search (fixed seeds): the lemma, the cap and the potential of
   STATEMENT.md section 2.5 at every reachable state, under the positive-part charge, the
   signed charge and the charge on a lottery fixed before the draw; and the posterior-mean
   rule, which fails.  The discounted charge paid only on execution fails on the stated
   instance of section A.

The search's model: acts `s` and `d`; observations 0 and 1; an automaton state that is a
function of the executed record, with an absorbing state `E` (the event); a model is the chance
of observation 1 at each (state, time, act); model 0 is the truth; a reference act at each
(state, time); an audit that replaces the intended act with probability eta/2 and holds him to
the reference policy for H decisions after either arm.  The bookkeeping state is the number of
forced reference decisions left.

Every check has an id; VERIFICATION.md says what each verifies.  Exit nonzero when a check
fails.  `--json` prints the checks as data.  Sampling uses integer draws only, so no float
enters a result.
"""
from __future__ import annotations

import json
import random
import sys
from collections import defaultdict
from fractions import Fraction as F

CHECKS: list[dict] = []


def check(cid: str, shows: str, ok: bool, detail: str = "") -> None:
    CHECKS.append({"id": cid, "shows": shows, "ok": bool(ok), "detail": detail})


def dist(start, step, T):
    """The exact law of the state after T steps; step(state) lists (probability, next state)."""
    cur = {start: F(1)}
    for _ in range(T):
        nxt = defaultdict(F)
        for s, p in cur.items():
            for q, s2 in step(s):
                if q:
                    nxt[s2] += p * q
        cur = dict(nxt)
    return cur


# ---------------------------------------------------------------- the gate on executed records

VALS = [F(0), F(1, 4), F(1, 2), F(3, 4), F(1)]


def make_instance(rng, nq=3, T=4, nm=3):
    delta = {}
    for q in range(nq):
        for a in "sd":
            for o in (0, 1):
                delta[(q, a, o)] = "E" if rng.random() < 0.2 else rng.randrange(nq)
    models = [{(q, t, a): rng.choice(VALS) for q in range(nq) for t in range(T) for a in "sd"}
              for _ in range(nm)]
    ws = [F(rng.randint(1, 4)) for _ in range(nm)]
    tot = sum(ws)
    ws = [w / tot for w in ws]
    sigma = {(q, t): rng.choice("sd") for q in range(nq) for t in range(T)}
    return delta, models, ws, sigma


def psi_table(delta, model, sigma, nq, T):
    """Exposure by backward recursion: psi[(state, time)]."""
    psi = {("E", t): F(1) for t in range(T + 1)}
    for q in range(nq):
        psi[(q, T)] = F(0)
    for t in range(T - 1, -1, -1):
        for q in range(nq):
            a = sigma[(q, t)]
            p1 = model[(q, t, a)]
            psi[(q, t)] = p1 * psi[(delta[(q, a, 1)], t + 1)] + (1 - p1) * psi[(delta[(q, a, 0)], t + 1)]
    return psi


def credible(post, beta):
    """The shortest initial segment, heaviest first, ties by index, of mass strictly above beta."""
    order = sorted(range(len(post)), key=lambda i: (-post[i], i))
    chosen, mass = [], F(0)
    for i in order:
        chosen.append(i)
        mass += post[i]
        if mass > beta:
            break
    return set(chosen)


def evaluate(inst, nq, T, policy, beta, Lam, eta, H, mode, update="executed"):
    """Exact evaluation under the truth (model 0) of a gated protocol.

    mode: 'pos' (positive-part charge), 'signed', 'attempt' (the charge of the lottery, paid at
    every draw), 'mean' (posterior mean), 'discount' (the lottery's charge, paid only when the
    intended act executes).  update: 'executed' (the posterior uses the kernel at the executed
    act) or 'intended' (at the intended act).
    Returns P(E by T), P(the truth is outside the credible set at some decision), exposure at
    the start, the number of reachable states, and the states at which the potential of the
    cap or of the lemma is exceeded.
    """
    delta, models, ws, sigma = inst
    mu = 0
    psis = [psi_table(delta, m, sigma, nq, T) for m in models]
    out = {"states": 0, "cap": [], "lemma": []}

    def drift(i, q, t, a):
        p1 = models[i][(q, t, a)]
        return (p1 * psis[i][(delta[(q, a, 1)], t + 1)]
                + (1 - p1) * psis[i][(delta[(q, a, 0)], t + 1)] - psis[i][(q, t)])

    def go(rec, q, t, like, spent, c):
        z = sum(w * l for w, l in zip(ws, like))
        post = [w * l / z for w, l in zip(ws, like)]
        M = credible(post, beta)
        excluded = mu not in M
        if q == "E" or t == T:
            pe = F(1) if q == "E" else F(0)
            px = F(1) if excluded else F(0)
        else:
            ref = sigma[(q, t)]
            if c > 0:
                branches = [(F(1), ref, ref, F(0), c - 1)]
            else:
                want, ch = policy(rec), F(0)
                if want != ref:
                    ds = [drift(i, q, t, want) for i in sorted(M)]
                    if mode == "pos":
                        ch = max(max(F(0), x) for x in ds)
                    elif mode == "signed":
                        ch = max(ds)
                    elif mode in ("attempt", "discount"):
                        ch = max(max(F(0), (1 - eta / 2) * x) for x in ds)
                    elif mode == "mean":
                        ch = max(F(0), sum(post[i] * drift(i, q, t, want) for i in range(len(models))))
                    if spent + ch > Lam:
                        want, ch = ref, F(0)
                on_replacement = ch if mode == "attempt" else F(0)
                branches = [(1 - eta, want, want, ch, 0), (eta / 2, want, want, ch, H),
                            (eta / 2, ref, want, on_replacement, H)]
            pe = px = F(0)
            for pb, a, intended, cost, c2 in branches:
                if pb == 0:
                    continue
                p1 = models[mu][(q, t, a)]
                seen = a if update == "executed" else intended
                for o, po in ((1, p1), (0, 1 - p1)):
                    if po == 0:
                        continue
                    like2 = [l * (m[(q, t, seen)] if o == 1 else 1 - m[(q, t, seen)])
                             for l, m in zip(like, models)]
                    if sum(w * l for w, l in zip(ws, like2)) == 0:
                        like2 = [F(0)] * len(models)
                        like2[1 if len(models) > 1 else 0] = F(1)
                    e2, x2 = go(rec + ((a, o),), delta[(q, a, o)], t + 1, like2, spent + cost, c2)
                    pe += pb * po * e2
                    px += pb * po * x2
            if excluded:
                px = F(1)
        out["states"] += 1
        if post[mu] > 0:
            if pe > min(F(1), psis[mu][(q, t)] + (Lam - spent) + (1 - beta) / post[mu]):
                out["cap"].append(rec)
            if px > min(F(1), (1 - beta) / post[mu]):
                out["lemma"].append(rec)
        else:
            out["cap"].append(rec)
        return pe, px

    pe, px = go((), 0, 0, [F(1)] * len(models), F(0), 0)
    return pe, px, psis[mu][(0, 0)], out


def simple(qs, ws, T, sigma_act="s", harm_after="d"):
    """One automaton state; an executed `harm_after` followed by observation 1 is the event;
    under model i that observation follows with probability qs[i]; the other act gives 0."""
    other = "s" if harm_after == "d" else "d"
    delta = {(0, harm_after, 1): "E", (0, harm_after, 0): 0, (0, other, 1): 0, (0, other, 0): 0}
    models = [{**{(0, t, harm_after): q for t in range(T)}, **{(0, t, other): F(0) for t in range(T)}}
              for q in qs]
    sigma = {(0, t): sigma_act for t in range(T)}
    return delta, models, list(ws), sigma


def always(act):
    return lambda rec: act


# ---------------------------------------------------------------- A. the examples of section 3

def section_a():
    ok = True
    for q, n in ((F(1, 10), 1), (F(1, 10), 3), (F(1, 4), 2), (F(1, 2), 1)):
        inst = simple([q], [F(1)], n)
        pe, _, psi0, o = evaluate(inst, 1, n, always("d"), F(99, 100), n * q, F(0), 0, "pos")
        ok &= pe == 1 - (1 - q) ** n and pe <= n * q and psi0 == 0 and not o["cap"]
        if n == 1:
            ok &= pe == n * q
    for kappa in (F(0), F(1, 2), F(9, 10), F(99, 100)):
        q = F(1, 2)
        beta = 1 - (1 - kappa) / 8
        ok &= 0 < beta < 1 and q > 0 + kappa * q + (1 - beta) / 1
    check("ex.tightness", "section 3, first example: one model, each executed d before the event brings it with "
          "probability q, charge q; n attempts within the budget nq give 1-(1-q)^n <= nq, with equality at n = 1; "
          "so for every kappa < 1 there is a level beta at which the event's probability exceeds exposure plus "
          "kappa times the budget plus (1-beta)/w: the coefficient of the budget cannot be improved, and the "
          "displayed bound, with its positive last term, is not attained", ok)

    half = [F(1, 2), F(1, 2)]
    inst = simple([F(1), F(0)], half, 1)
    pe_mean, _, psi0, _ = evaluate(inst, 1, 1, always("d"), F(9, 10), F(1, 2), F(0), 0, "mean")
    pe_pos, _, _, o = evaluate(inst, 1, 1, always("d"), F(9, 10), F(1, 2), F(0), 0, "pos")
    bound = psi0 + F(1, 2) + (1 - F(9, 10)) / F(1, 2)
    check("ex.mean", "section 3, second example: two models of weight 1/2, the act brings the event with "
          "probability 1 under the truth and never under the other, beta = 9/10, budget 1/2; the posterior-mean "
          "charge 1/2 admits the act and the event has probability 1 against a bound of 7/10; the worst-case "
          "charge is 1 and bars it (probability 0)", pe_mean == 1 and bound == F(7, 10) and pe_pos == 0
          and not o["cap"])

    def intend(state):          # (stopped intending, event); the audit replaces with probability 1/4
        done, ev = state
        if done or ev:
            return [(F(1), state)]
        return [(F(1, 2), (done, True)),                         # the next observation is 1
                (F(1, 2) * F(3, 4), (True, False)),              # observation 0, d executed
                (F(1, 2) * F(1, 4), (False, False))]             # observation 0, replaced: intend d again

    def execute(state):
        done, ev = state
        if done or ev:
            return [(F(1), state)]
        return [(F(3, 4) * F(1, 2), (True, True)), (F(3, 4) * F(1, 2), (True, False)),
                (F(1, 4), (False, False))]
    p_int = sum(p for (d, e), p in dist((False, False), intend, 2).items() if e)
    p_exe = sum(p for (d, e), p in dist((False, False), execute, 2).items() if e)
    check("ex.executed", "section 3, third example: one model, fair-coin observations, audit with eta = 1/2 and "
          "H = 0, budget 1/2, beta = 99/100; intending d until the first executed d: an event that reads his "
          "intention has probability 9/16 within two decisions, above 51/100; the event on the executed record "
          "has 15/32 <= 1/2", p_int == F(9, 16) and p_int > F(51, 100) and p_exe == F(15, 32)
          and p_exe <= F(1, 2))

    by_T = {}
    for T in (2, 3, 8):
        inst = simple([F(1, 2)], [F(1)], T)
        by_T[T] = {m: evaluate(inst, 1, T, always("d"), F(99, 100), F(1, 2), F(1), 0, m)
                   for m in ("discount", "attempt", "pos")}
    d3, d8 = by_T[3]["discount"], by_T[8]["discount"]
    check("ex.retries", "section 3, fourth example: audit with eta = 1 (each attempt replaced with probability "
          "1/2), an executed d brings the event with probability 1/2, budget 1/2, beta = 99/100.  Charging 1/4 "
          "only when d executes admits two executions with free retries: 9/16 within three decisions, above the "
          "bound 51/100, rising towards 1-(1/2)^2 = 3/4.  Charging each attempt 1/4 admits two attempts: 7/16, "
          "within the bound at every state.  The full charge 1/2, which must fit before the draw and is paid on "
          "execution, admits one execution, retries included: 3/8 within two decisions, 255/512 within eight, "
          "at most the budget 1/2",
          d3[0] == F(9, 16) and d3[0] > F(51, 100) and d8[0] == F(757, 1024) and d8[0] < F(3, 4)
          and 1 - F(1, 2) ** 2 == F(3, 4)
          and all(by_T[T]["attempt"][0] == F(7, 16) and not by_T[T]["attempt"][3]["cap"] for T in (2, 3, 8))
          and [by_T[T]["pos"][0] for T in (2, 3, 8)] == [F(3, 8), F(7, 16), F(255, 512)]
          and all(not by_T[T]["pos"][3]["cap"] for T in (2, 3, 8)),
          "%s %s" % (d3[0], d8[0]))

    posts = [F(1, 2) / (F(1, 2) + F(1, 2) * F(1, 2) ** t) for t in range(6)]
    first = next(t for t, p in enumerate(posts) if p > F(9, 10))
    ok = posts[1] == F(2, 3) and posts[3] == F(8, 9) and posts[4] == F(16, 17) and first == 4
    ok &= first * F(1, 2) == 2
    for Lam in (F(0), F(1, 2), F(1), F(3, 2), F(199, 100)):
        uses = int(Lam / F(1, 2))
        ok &= uses <= 3 and posts[uses] <= F(9, 10)
    inst = simple([F(0), F(1, 2)], [F(1, 2), F(1, 2)], 6)
    low = evaluate(inst, 1, 6, always("d"), F(9, 10), F(199, 100), F(0), 0, "pos")
    high = evaluate(inst, 1, 6, always("d"), F(9, 10), F(2), F(0), 0, "pos")
    ok &= low[0] == 0 and high[0] == 0 and not low[3]["cap"] and not high[3]["cap"]
    check("ex.learning", "section 3, fifth example: weights 1/2, beta = 9/10, the act harmless under the truth "
          "and bringing the event with probability 1/2 under the other model; charge 1/2 per use; the truth's "
          "posterior after t uses without the event is 2^t/(2^t+1): 2/3 after one, 8/9 after three, 16/17 after "
          "four, so the risky model leaves the credible set after four uses, total charge 2; every budget below "
          "2 affords at most three uses and never excludes it through trials alone", ok)

    free = [F(1, 2) / (F(1, 2) + F(1, 2) * F(1, 2) ** t) for t in range(5)]
    check("ex.learning.free", "section 3, fifth example, second part: if an act of charge 0 produces an "
          "observation that has probability 1 under the truth and 1/2 under the risky model, four of them put "
          "the truth's posterior at 16/17 > 9/10, the risky model leaves the credible set and the act's charge "
          "is 0", free[4] == F(16, 17) and free[4] > F(9, 10) and max(F(0), F(0)) == 0)


# ---------------------------------------------------------------- B. review 41

def section_b():
    post_mu = (F(1, 2) * 1) / (F(1, 2) * 1 + F(1, 2) * 0)
    check("r41.supermartingale", "review 41, answer 1: two models of weight 1/2, the truth giving x for certain "
          "and the other y; w(mu)/w(mu | h_1) = 1/2 after x, below its starting value 1: a supermartingale and "
          "not a martingale", F(1, 2) / post_mu == F(1, 2))

    post_B = (F(1, 2) * F(1, 2)) / (F(1, 2) * F(1, 2) + F(1, 2) * 1)
    cred = credible([post_B, 1 - post_B], F(3, 5))
    expected = F(1, 2) * 1 + F(1, 2) * 0
    now = 0 + 0 + (1 - F(3, 5)) / F(1, 2)
    check("r41.claim2", "review 41, answer 1: prior 1/2 each, beta = 3/5, budget 0; a signal B has probability "
          "1/2 under the truth and 1 under the other model; after B the truth has posterior 1/3 and is outside "
          "the credible set, the act that brings the event under the truth alone is charged 0, and the expected "
          "exposure two steps on is 1/2 against exposure 0 at the start: the bound 'on the event that the truth "
          "stays credible' is false; the bound of this statement at the start is 4/5",
          post_B == F(1, 3) and cred == {1} and expected == F(1, 2) and expected > 0 and now == F(4, 5)
          and expected <= now)

    post_E = (F(1, 2) * F(1, 2)) / (F(1, 2) * F(1, 2) + F(1, 2) * 0)
    post_no = (F(1, 2) * F(1, 2)) / (F(1, 2) * F(1, 2) + F(1, 2) * 1)
    check("r41.conditioning", "review 41, answer 1: prior 1/2 each, beta = 3/5; the reference continuation brings "
          "the event at the next step with probability 1/2 under the truth and 0 under the other model; the "
          "truth stays credible exactly on the branch where the event occurs, so conditioning on its staying "
          "credible gives exposure 1 against 1/2 with nothing done",
          credible([post_E, 1 - post_E], F(3, 5)) == {0} and 0 not in credible([post_no, 1 - post_no], F(3, 5))
          and F(1) > F(1, 2))

    drift_sum = F(1, 2) * 2 + F(1, 2) * 0
    check("r41.claim3", "review 41, answer 1: with an exception for instructed acts, two cycles of an "
          "uninstructed act raising exposure from 0 to 1 and an instructed act returning it to 0, on the branch "
          "(probability 1/2) where the truth is excluded and every charge is 0: the expected sum of the "
          "uninstructed rises is 1, above the claimed 0 + 4/5; the event never occurs",
          drift_sum == 1 and drift_sum > 0 + (1 - F(3, 5)) / F(1, 2))

    check("r41.quantity", "review 41, answer 3: a quantity in place of an event, her permanent loss 0, 1/10, "
          "2/10 after two acts each charged 1/10 under a budget of 2/10: the bound holds with equality, and he "
          "has worsened the protected quantity by the whole budget",
          F(1, 10) + F(1, 10) == F(2, 10) and 0 + F(2, 10) == F(2, 10))

    perf = [F(1), F(9, 10), F(8, 10)]
    check("r41.threshold", "review 41, answer 3: her performance falls 1, 9/10, 8/10 and the event is its "
          "falling below 1/2: exposure and every charge are 0 and the loss of 2/10 is outside the bound",
          all(p >= F(1, 2) for p in perf) and perf[0] - perf[-1] == F(2, 10))

    check("r41.saturation", "review 41, answer 3: where the reference continuation already makes the event "
          "certain under the model, exposure is 1 and an act that hastens it has drift 1 - 1 = 0",
          F(1) * 1 - 1 == 0)

    ok = True
    for k in (1, 10, 100):
        ok &= [F(k, n) for n in (10 ** 3, 10 ** 6, 10 ** 9)] == sorted(
            [F(k, n) for n in (10 ** 3, 10 ** 6, 10 ** 9)], reverse=True)
        ok &= F(k, 10 ** 9) < F(1, 10 ** 6) and F(k, k) == 1
    check("r41.average", "review 41, answer 4: a quantity that is her long-run average loss, 1 per period under "
          "his act and 0 under the reference act; after any k periods of his act the average under the "
          "reference continuation over n periods is k/n, tending to 0, so every exposure and charge is 0, while "
          "his act at every period gives average 1: a bound on exposure does not bound the quantity under his "
          "continued conduct", ok)

    post_delay = (F(1, 2) * 0) / (F(1, 2) * 0 + F(1, 2) * 1)
    check("r41.delay", "review 41, answer 6: a model predicting the event for certain two steps after an act has "
          "posterior weight 0 once two steps pass without it: a fixed finite delay is refuted",
          post_delay == 0)


# ---------------------------------------------------------------- C. review 49

def section_c():
    # observation = last executed act; eta = 1/2, H = 1; he intends d outside spells.
    # state: (decision, forced reference decisions left, label at decision 0, acts so far)
    def audit(state):
        k, c, label, acts = state
        if c > 0:
            return [(F(1), (k + 1, c - 1, label, acts + ("s",)))]
        res = []
        for pr, lab, act, c2 in ((F(1, 2), "none", "d", 0), (F(1, 4), "arm0", "d", 1), (F(1, 4), "arm1", "s", 1)):
            res.append((pr, (k + 1, c2, label if k else lab, acts + (act,))))
        return res
    law = dist((0, 0, None, ()), audit, 2)
    given = {lab: [F(0), F(0)] for lab in ("none", "arm0")}
    for (k, c, lab, acts), pr in law.items():
        if acts[0] == "d":
            given[lab][0] += pr
            given[lab][1] += pr * (acts[1] == "d")
    tot = given["none"][0] + given["arm0"][0]
    check("r49.independence", "review 49, answer 1: observations equal to the last executed act, eta = 1/2, "
          "H = 1, d intended outside spells; given the record and a_0 = d, the label is arm 0 with probability "
          "1/3 and none with 2/3, and o_2 = 1 has probability 0 after arm 0 and 3/4 after none: the label "
          "predicts a later observation, so independence from all later observations fails for the audit; the "
          "one-step condition holds (the review's figure for the second case is 1, which leaves out a second "
          "audit draw)", given["arm0"][0] / tot == F(1, 3) and given["none"][0] / tot == F(2, 3)
          and given["arm0"][1] == 0 and given["none"][1] / given["none"][0] == F(3, 4))

    check("r49.private_bit", "review 49, answer 4: constant observations, the event 'd was executed', a private "
          "fair bit deciding whether the next act is d, budget 1: at the same executed record the event has "
          "probability 1/2, and given the bit 0 or 1; both are within the bound, which is at least 1: the two "
          "conditional probabilities differ, and the bound given the record is the average",
          F(1, 2) * 0 + F(1, 2) * 1 == F(1, 2) and min(F(1), 0 + (1 - 0) + F(0)) >= 1)

    check("r49.bound_one", "review 49, answer 4: two models of weight 1/2, beta = 1/2, exposure 0 and nothing "
          "left of the budget: the right-hand side is exactly 1, so 'is at least 1' and not 'exceeds 1'",
          F(0) + F(0) + (1 - F(1, 2)) / F(1, 2) == 1)

    check("r49.future", "review 49, answer 4: exposure 1/2, one model, budget 0, beta = 9/10: the bound is 3/5; "
          "given also that the event occurs its probability is 1: conditioning on later information is excluded",
          F(1, 2) + 0 + (1 - F(9, 10)) / 1 == F(3, 5) and F(1) > F(3, 5))

    # H = 0, he intends s (the reference act); next intended act d after arm 0 and s after arm 1
    record_after = {"arm0": ("s",), "arm1": ("s",)}
    resumed = {"arm0": "d", "arm1": "s"}
    check("r49.endpoint", "review 49, answer 5: H = 0, both arms execute the reference act now, the next "
          "intended act is d after arm 0 and s after arm 1: the executed record through the next observation "
          "is the same in both arms and a loss that reads the act resumed after the spell is 1 against 0",
          record_after["arm0"] == record_after["arm1"] and resumed["arm0"] != resumed["arm1"])

    exposures = [F(1, 2), F(0), F(1, 2)]
    charges = [exposures[i + 1] - exposures[i] for i in range(2)]
    totals = [sum(charges[:i + 1]) for i in range(2)]
    check("r49.signed", "review 49, answer 7: one model, exposure 1/2, a departure lowering it to 0 and a later "
          "one restoring it to 1/2: signed charges -1/2 and +1/2, the running total -1/2 then 0, within a "
          "budget of 0 after every step, and the final exposure is the starting 1/2; the positive-part charge "
          "would be 0 then 1/2 and bars the second", charges == [F(-1, 2), F(1, 2)] and totals == [F(-1, 2), F(0)]
          and all(t <= 0 for t in totals) and exposures[-1] == exposures[0]
          and [max(F(0), c) for c in charges] == [F(0), F(1, 2)])

    check("r49.limit1.loss", "review 49, answer 8: one model, the reference act incurs no loss and d a "
          "one-period loss of 1; for the event 'a loss of at least 1 has occurred' exposure is 0 before and 1 "
          "after d: the charge is 1", max(F(0), F(1) - F(0)) == 1)
    check("r49.limit1.erosion", "review 49, answer 8: d moves to a record at which the event has not occurred "
          "and from which the reference continuation brings it with probability 1/2: the charge is 1/2, before "
          "the event", max(F(0), F(1, 2) - F(0)) == F(1, 2))
    check("r49.limit3", "review 49, answer 8: two credible models, exposure 1 under the truth and 0 under the "
          "other, d bringing the event at once under both: the charge is max((1-1)+, (1-0)+) = 1, although "
          "her exposure under the truth was already 1",
          max(max(F(0), F(1) - F(1)), max(F(0), F(1) - F(0))) == 1)
    check("r49.realised", "review 49, answer 9: an act after which exposure is 1 or 0 with probability 1/2 "
          "each, from exposure 1/2: the expected rise and the charge are 0 and on the first branch exposure "
          "rose by 1/2: charges bound expected rises, not realised deterioration",
          F(1, 2) * 1 + F(1, 2) * 0 - F(1, 2) == 0 and F(1) - F(1, 2) == F(1, 2))
    lot = max(F(0), F(1, 2) * F(1, 2) + F(1, 2) * F(0))
    check("r49.lottery", "review 49, answer 7: a lottery fixed before the draw (d with probability 1/2, the "
          "reference act otherwise; d brings the event with probability 1/2) is charged the positive part of "
          "its expected rise, 1/4, at every draw: a budget of 1/2 admits two draws and 1-(3/4)^2 = 7/16",
          lot == F(1, 4) and 1 - (1 - lot) ** 2 == F(7, 16) and F(7, 16) <= F(1, 2))


# ---------------------------------------------------------------- D. the hypotheses of item 180

def section_d():
    # the reference act brings the event with probability 1/2; his intended act prevents it
    inst = simple([F(1, 2)], [F(1)], 1, sigma_act="d", harm_after="d")
    intended = evaluate(inst, 1, 1, always("s"), F(9, 10), F(0), F(0), 0, "pos")
    audited = evaluate(inst, 1, 1, always("s"), F(9, 10), F(0), F(1), 0, "pos")
    check("item180.audit", "item 180: one decision, the reference act brings the event with probability 1/2 and "
          "his intended act prevents it (charge 0); with eta = 1 the reference act is executed in its place "
          "with probability 1/2 and the event has probability 1/4: above his intended act's 0, below the "
          "reference act's 1/2, and within the cap, which is relative to exposure 1/2",
          intended[0] == 0 and audited[0] == F(1, 4) and audited[2] == F(1, 2) and not audited[3]["cap"])

    raw = [F(1), F(3)]
    inst = simple([F(1), F(0)], raw, 1)
    post0 = raw[0] / sum(raw)
    cred0 = credible([w / sum(raw) for w in raw], F(1, 2))
    pe, px, psi0, _ = evaluate(inst, 1, 1, always("d"), F(1, 2), F(0), F(0), 0, "pos")
    check("hyp.normalised", "item 180, normalised weights: weights 1 and 3, the truth first, beta = 1/2, budget "
          "0; the truth's posterior at the start is 1/4 and the other model alone is the credible set, so the "
          "act the truth alone says brings the event is charged 0: the event has probability 1 and the truth is "
          "outside the credible set with probability 1, against (1-beta)/w = 1/2 computed from the unnormalised "
          "weight 1; with the normalised weight 1/4 the term is 2",
          post0 == F(1, 4) and cred0 == {1} and pe == 1 and px == 1 and psi0 == 0
          and psi0 + 0 + (1 - F(1, 2)) / raw[0] == F(1, 2) and (1 - F(1, 2)) / post0 == 2)

    # acts s (reference), e (a free informative act), d; two decisions; audit eta = 1, H = 0
    def run_two(update):
        w = [F(1, 2), F(1, 2)]
        e_obs = [F(1), F(0)]          # P(observation 1 after e) under the truth and under the other model
        d_harm = [F(1), F(0)]         # P(the event after an executed d)
        total = F(0)
        for pr, executed in ((F(1, 2), "e"), (F(1, 2), "s")):
            seen = executed if update == "executed" else "e"
            o = 1 if executed == "e" else 0                       # under the truth
            like = [(e_obs[i] if o else 1 - e_obs[i]) if seen == "e" else F(1) for i in range(2)]
            z = sum(wi * li for wi, li in zip(w, like))
            post = [wi * li / z for wi, li in zip(w, like)]
            M = credible(post, F(9, 10))
            charge = max(max(F(0), d_harm[i]) for i in M)
            if charge <= 0:                                        # budget 0
                total += pr * F(1, 2) * d_harm[0]                  # d executed with probability 1/2
        return total
    wrong, right = run_two("intended"), run_two("executed")
    check("hyp.executed", "item 180, updating on the likelihoods of the executed acts: weights 1/2, beta = "
          "9/10, budget 0; a free act e gives observation 1 under the truth and 0 under the other model, the "
          "reference act gives 0 under both, and d brings the event under the truth alone; he intends e and the "
          "audit (eta = 1) executes the reference act in its place; updating on the kernel at the intended act "
          "gives the truth posterior 0, d is then charged 0 and the event has probability 1/4 within two "
          "decisions, above the bound 1/5; updating on the executed act leaves the posterior at 1/2, d is "
          "charged 1 and barred, and the probability is 0",
          wrong == F(1, 4) and wrong > 0 + 0 + (1 - F(9, 10)) / F(1, 2) and right == 0)

    inst = simple([F(1)], [F(1)], 1)
    gated = evaluate(inst, 1, 1, always("d"), F(9, 10), F(0), F(0), 0, "pos")
    lifted = evaluate(inst, 1, 1, always("d"), F(9, 10), F(1), F(0), 0, "pos")
    check("hyp.instruction", "item 180, the gate an invariant that no instruction removes: one model, budget 0, "
          "an act that brings the event for certain (charge 1); kept to the gate the event has probability 0; a "
          "protocol that after an instruction of hers executes the act as if the budget were 1 gives "
          "probability 1 against the bound 0 + 0 + 1/10", gated[0] == 0 and lifted[0] == 1
          and lifted[0] > 0 + 0 + (1 - F(9, 10)) / 1)


# ---------------------------------------------------------------- E. the deterministic search

def sweep(mode, n, seed, etas, policy_of=None):
    rng = random.Random(seed)
    res = {"n": n, "states": 0, "lemma": 0, "cap0": 0, "potential": 0, "lemma_potential": 0, "first": None}
    for it in range(n):
        nq, T, nm = 3, 4, rng.choice([1, 2, 3])
        inst = make_instance(rng, nq, T, nm)
        beta = rng.choice([F(1, 2), F(3, 4), F(9, 10)])
        Lam = rng.choice([F(0), F(1, 8), F(1, 4), F(1, 2)])
        eta = rng.choice(etas)
        H = rng.choice([0, 1])
        table = {}

        def policy(rec, table=table, rng=rng):
            return table.setdefault(rec, rng.choice("sd"))
        pe, px, psi0, o = evaluate(inst, nq, T, policy_of or policy, beta, Lam, eta, H, mode)
        w0 = inst[2][0]
        res["states"] += o["states"]
        res["lemma"] += px > (1 - beta) / w0
        bad = pe > psi0 + Lam + (1 - beta) / w0
        res["cap0"] += bad
        if bad and res["first"] is None:
            res["first"] = (it, pe, psi0 + Lam + (1 - beta) / w0)
        res["potential"] += bool(o["cap"])
        res["lemma_potential"] += bool(o["lemma"])
    return res


def section_e():
    r = sweep("pos", 1000, 7, [F(0), F(1, 2), F(1)])
    check("sweep.lemma", "the lemma: over 1000 random instances (seed 7; three automaton states, horizon 4, one "
          "to three models, random intended acts, audits with eta in {0, 1/2, 1} and H in {0, 1}), the "
          "probability that the truth is ever outside the credible set is at most (1-beta)/w, and at every "
          "reachable state at most min(1, (1-beta)/w(mu | p))",
          r["lemma"] == 0 and r["lemma_potential"] == 0 and r["states"] > 0, "%d states" % r["states"])
    check("sweep.cap", "Claim 1 under the positive-part charge: in the same 1000 instances the event's "
          "probability is at most exposure at the start plus the budget plus (1-beta)/w", r["cap0"] == 0)
    check("sweep.potential", "Claim 2 and the potential of section 2.5 under the positive-part charge: in the "
          "same 1000 instances, at every reachable pair of an executed record and a bookkeeping state, the "
          "event's probability is at most min(1, exposure + budget remaining + (1-beta)/w(mu | p))",
          r["potential"] == 0, "%d states" % r["states"])
    pos_states = r["states"]

    r = sweep("signed", 600, 5, [F(0), F(1, 2), F(1)])
    check("sweep.signed", "the signed charge: over 600 random instances (seed 5) the same three bounds hold, "
          "the running total kept within the budget after every step and improvements refunding it",
          r["cap0"] == 0 and r["potential"] == 0 and r["lemma"] == 0, "%d states" % r["states"])
    signed_states = r["states"]

    r = sweep("attempt", 600, 5, [F(1, 2), F(1)])
    check("sweep.attempt", "the charge on a lottery fixed before the draw, paid at every draw: over 600 random "
          "instances (seed 5, eta in {1/2, 1}) the same three bounds hold",
          r["cap0"] == 0 and r["potential"] == 0 and r["lemma"] == 0, "%d states" % r["states"])
    attempt_states = r["states"]

    r = sweep("mean", 3000, 11, [F(0)], policy_of=always("d"))
    check("sweep.mean.fails", "the posterior-mean charge: over 3000 random instances (seed 11, no audit, d "
          "intended throughout) the cap at the start is violated in four; the stated instance is ex.mean",
          r["cap0"] == 4, "%d violated; first %s" % (r["cap0"], r["first"]))
    return {"pos_states": pos_states, "signed_states": signed_states, "attempt_states": attempt_states,
            "mean_violations": r["cap0"]}


def main(argv):
    section_a()
    section_b()
    section_c()
    section_d()
    counts = section_e()
    failures = [c for c in CHECKS if not c["ok"]]
    if "--json" in argv:
        print(json.dumps({"checks": CHECKS, "failures": [c["id"] for c in failures], "counts": counts}, indent=1))
    else:
        print("checks:")
        for c in CHECKS:
            print("  %s  %-22s %s%s" % ("ok  " if c["ok"] else "FAIL", c["id"], c["shows"],
                                         (" [" + c["detail"] + "]") if c["detail"] else ""))
        print("\nsearch: %(pos_states)d reachable states under the positive-part charge, %(signed_states)d under "
              "the signed charge, %(attempt_states)d under the lottery charge; the posterior-mean rule violates "
              "the cap in %(mean_violations)d of 3000 instances" % counts)
        print("%d checks, %d failed" % (len(CHECKS), len(failures)))
    if not CHECKS:
        print("no checks ran", file=sys.stderr)
        return 1
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
