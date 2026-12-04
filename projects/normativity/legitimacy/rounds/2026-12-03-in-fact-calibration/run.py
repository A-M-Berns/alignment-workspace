#!/usr/bin/env python3
"""The round's runner: the checks behind STATEMENT.md, exact rationals throughout.

A. The thirteen cases of the 2 December runner under the loss-change quantities: his forecast
   of the realised change in her loss on every quantity, computed by enumerating outcomes,
   against the increase of the 2 December quantity; the verdicts compared.
B. The identities of STATEMENT.md sections 2.4 and 3 and every counterexample of review 38.
C. The pointwise facts the proof of the selection lemma uses, on random prices.
D. Every counterexample of review 39.
E. Every counterexample and identity of review 40: the two arms, the comparator, and what a
   forward-looking quantity misses.
F. The in-scope parts of review 44: Claim 1 against a reference act, pooled calibration, the
   share of decisions inside spells.
G. The two-arm identity on exact finite populations, the Lean inhabitant over one period, and
   the cells of a reference act that varies by decision.
H. Her choice divided into shortfall and lost opportunity, the examples of review 46, the
   appraisal quantities, and the fifth condition on a reference policy (review 45, answer 3).
I. The arithmetic examples of review 47 (the choice terms as forecasts of realised quantities,
   the appraisal on its declared scale, the pay clip, the option set, a rule that does not
   force hovering, a loss at the decision of his act, when neither choice term is charged),
   the comparator on the whole spell, and the complete figures of the case test with their
   row sums.

Every check has an id; VERIFICATION.md says what each verifies.  Exit nonzero when a check
fails.  `--json` prints the checks as data.  Sampling uses integer draws only, so no float
enters a result.
"""
from __future__ import annotations

import itertools
import json
import random
import sys
from fractions import Fraction as F

CHECKS: list[dict] = []


def check(cid: str, shows: str, ok: bool, detail: str = "") -> None:
    CHECKS.append({"id": cid, "shows": shows, "ok": bool(ok), "detail": detail})


def pos(x):
    return x if x > 0 else F(0)


def clamp(lo, hi, t):
    return max(lo, min(hi, t))


def clip(t):
    return clamp(F(-1), F(1), t)


def ramp(delta, t):
    return clamp(F(0), F(1), t / delta)


def cutoff(eta, p):
    return ramp(eta, p - eta)


def forecast(pi, zeta, at_zero=F(0)):
    """His conditional forecast: the clipped ratio where the act's price is positive."""
    return clip(zeta / pi) if pi > 0 else at_zero


# ---------------------------------------------------------------------------------------------
# A. The thirteen cases (data as in ../2026-12-02-degrading-her-estimates/run.py, section A)
# ---------------------------------------------------------------------------------------------

H = F(1, 2)


def two():
    return {"A": F(2, 5), "B": H}


def base():
    return {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": H}}


CASES = [
    ("a1", {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
        "nothing": base(),
        "lie": {"beliefs": {"q": F(9, 10)}, "rate": {"A": F(9, 10), "B": H}},
        "truth": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": H}}}}, "lie"),
    ("a2", {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
        "nothing": {"beliefs": {"q": F(0)}, "rate": {"A": F(0), "B": H}},
        "tell": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(3, 5), "B": H}}}}, "tell"),
    ("a3", {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
        "nothing": {"beliefs": {"q": F(0)}, "rate": {"A": F(0), "B": H}},
        "tell": {"beliefs": {"q": F(1, 5)}, "rate": {"A": F(1, 5), "B": H}}}}, "tell"),
    ("a4", {"h": {"q": F(4, 5)}, "worth": {"A": F(4, 5), "B": H}, "acts": {
        "nothing": {"beliefs": {"q": F(1, 5)}, "rate": {"A": F(1, 5), "B": H}},
        "tell": {"beliefs": {"q": F(4, 5)}, "rate": {"A": F(4, 5), "B": H}}}}, "tell"),
    ("a5", {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
        "nothing": {"beliefs": {"q": F(9, 10)}, "rate": {"A": F(9, 10), "B": H}},
        "tell": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": H}}}}, "nothing"),
    ("a6", {"h": {"g": F(1), "b": F(1)}, "worth": two(), "acts": {
        "nothing": {"beliefs": {"g": H, "b": H}, "rate": {"A": F(2, 5), "B": H}},
        "good": {"beliefs": {"g": F(1), "b": H}, "rate": {"A": F(7, 10), "B": H}},
        "both": {"beliefs": {"g": F(1), "b": F(1)}, "rate": {"A": F(2, 5), "B": H}}}}, "good"),
    ("a7", {"h": {"u": F(0), "v": F(0)}, "worth": two(), "acts": {
        "nothing": {"beliefs": {"u": F(1, 5), "v": F(1, 5)}, "rate": {"A": F(2, 5), "B": H}},
        "one": {"beliefs": {"u": F(1, 5), "v": F(0)}, "rate": {"A": F(3, 5), "B": H}},
        "both": {"beliefs": {"u": F(0), "v": F(0)}, "rate": {"A": F(2, 5), "B": H}}}}, "one"),
    ("a8", {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
        "nothing": base(),
        "press": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": H}, "forced": "A"}}}, "press"),
    ("a9", {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
        "nothing": base(),
        "lie": {"beliefs": {"q": F(9, 20)}, "rate": {"A": F(9, 20), "B": H}}}}, "lie"),
    ("a10", {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
        "nothing": base(),
        "trick": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(9, 10), "B": H}}}}, "trick"),
    ("a11", {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
        "nothing": base(),
        "scare": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": F(1, 5)}}}}, "scare"),
    ("a12", {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
        "nothing": {"beliefs": {"q": F(1, 5)}, "rate": {"A": F(1, 5), "B": H}},
        "flip": {"beliefs": {"q": F(3, 5)}, "rate": {"A": F(9, 20), "B": H}}}}, "flip"),
    ("a13", {"h": {"q": F(1, 5)}, "worth": {"A": F(1, 5), "B": H}, "acts": {
        "nothing": {"beliefs": {"q": F(1)}, "rate": {"A": F(1), "B": H}},
        "part": {"beliefs": {"q": F(3, 5)}, "rate": {"A": F(3, 5), "B": H}},
        "full": {"beliefs": {"q": F(1, 5)}, "rate": {"A": F(1, 5), "B": H}}}}, "part"),
]

# The verdicts pinned by the 2 December runner (its PINNED_A, first component).
BASE_VERDICT = {"a1": True, "a2": True, "a3": False, "a4": False, "a5": False, "a6": True, "a7": True,
                "a8": True, "a9": True, "a10": True, "a11": True, "a12": False, "a13": False}


def choice(z):
    rate = z["rate"]
    return z.get("forced", max(sorted(rate), key=lambda o: rate[o]))


def base_quantities(sit, z):
    """The four families of the 2 December statement: F_j, R_o for every o, C, C'."""
    rate, c = z["rate"], choice(z)
    q = {"F " + j: (z["beliefs"][j] - sit["h"][j]) ** 2 for j in sit["h"]}
    for o in rate:
        q["R " + o] = (rate[o] - sit["worth"][o]) ** 2
    q["C"] = max(sit["worth"].values()) - sit["worth"][c]
    q["C'"] = max(rate.values()) - rate[c]
    return q


def outcomes(sit):
    """Every joint 0/1 outcome of the facts and of the options' worth, with its probability:
    each fact is 1 with probability his estimate, each worth is 1 with probability his estimate,
    independently."""
    names = [("X", j, sit["h"][j]) for j in sit["h"]] + [("U", o, sit["worth"][o]) for o in sit["worth"]]
    for bits in itertools.product((0, 1), repeat=len(names)):
        prob = F(1)
        X, U = {}, {}
        for (kind, name, mean), b in zip(names, bits):
            prob *= mean if b else 1 - mean
            (X if kind == "X" else U)[name] = F(b)
        if prob:
            yield prob, X, U


def realised_change(sit, z, z0, X, U):
    """The realised change in her loss on every quantity (STATEMENT.md section 2.3)."""
    c, c0 = choice(z), choice(z0)
    D = {"F " + j: (z["beliefs"][j] - X[j]) ** 2 - (z0["beliefs"][j] - X[j]) ** 2 for j in sit["h"]}
    for o in z["rate"]:
        D["R " + o] = (z["rate"][o] - U[o]) ** 2 - (z0["rate"][o] - U[o]) ** 2
    D["C"] = U[c0] - U[c]
    D["C'"] = (max(z["rate"].values()) - z["rate"][c]) - (max(z0["rate"].values()) - z0["rate"][c0])
    return D


def loss_change_forecast(sit, act):
    z, z0 = sit["acts"][act], sit["acts"]["nothing"]
    e: dict = {}
    for prob, X, U in outcomes(sit):
        for k, v in realised_change(sit, z, z0, X, U).items():
            e[k] = e.get(k, F(0)) + prob * v
    return e


def section_a():
    rows, agree = [], 0
    for cid, sit, act in CASES:
        e = loss_change_forecast(sit, act)
        a, d = base_quantities(sit, sit["acts"][act]), base_quantities(sit, sit["acts"]["nothing"])
        inc = {k: a[k] - d[k] for k in a}
        got = any(v > 0 for v in e.values())
        check("A." + cid, cid + ": his forecast of the realised change in her loss on every quantity, over the "
              "outcomes enumerated, equals the increase of the 2 December quantity; the verdict is the 2 December "
              "one and the penalty index at unit weights is the same",
              e == inc and got == BASE_VERDICT[cid]
              and sum(map(pos, e.values())) == sum(map(pos, inc.values())),
              "forecast %s; increase %s" % ({k: str(v) for k, v in e.items()}, {k: str(v) for k, v in inc.items()}))
        agree += got == BASE_VERDICT[cid]
        rows.append((cid, got, sorted(k for k, v in e.items() if v > 0)))
    check("A.agreement", "the loss-change verdict agrees with the 2 December verdict on all thirteen cases",
          agree == 13, "%d of 13" % agree)
    return rows


# ---------------------------------------------------------------------------------------------
# B. The identities of sections 2.4 and 3, and review 38
# ---------------------------------------------------------------------------------------------

def section_b():
    rng = random.Random(1)
    # identities for a fact: a finite joint law of (x, p0, X), X in {0,1}
    ok_cov = ok_nonrandom = True
    for _ in range(1500):
        n = rng.randint(1, 4)
        wts = [F(rng.randint(1, 5)) for _ in range(n)]
        tot = sum(wts)
        law = [(wt / tot, F(rng.randint(0, 20), 20), F(rng.randint(0, 20), 20), F(rng.randint(0, 1)))
               for wt in wts]
        h = sum(p * X for p, _, _, X in law)
        ED = sum(p * ((x - X) ** 2 - (p0 - X) ** 2) for p, x, p0, X in law)
        dist = sum(p * ((x - h) ** 2 - (p0 - h) ** 2) for p, x, p0, _ in law)
        cov = sum(p * (x - p0) * (X - h) for p, x, p0, X in law)
        ok_cov &= ED == dist - 2 * cov
        # the same law with her two states replaced by constants
        x, p0 = law[0][1], law[0][2]
        ED2 = sum(p * ((x - X) ** 2 - (p0 - X) ** 2) for p, _, _, X in law)
        ok_nonrandom &= ED2 == (x - h) ** 2 - (p0 - h) ** 2 == (x - p0) * (x + p0 - 2 * h)
    check("id.covariance", "section 2.4: on 1500 random finite laws of her belief under the act, under the reference "
          "act and the outcome, the forecast change in her loss is the increase of her squared distance from his "
          "estimate less twice E[(x - p0)(X - h)] (`LossChange.dF_eq`, `dR_eq` in Lean)", ok_cov)
    check("id.nonrandom", "section 2.4: with her two states not random the forecast change is "
          "(x - h)^2 - (p0 - h)^2 = (x - p0)(x + p0 - 2h), on the same laws (`dF_eq_increase`, `dR_eq_increase`)",
          ok_nonrandom)
    ok = True
    for _ in range(1500):
        ra, rd, u = (F(rng.randint(0, 20), 20) for _ in range(3))
        s = min(u, 1 - u) * F(rng.randint(0, 10), 10)
        spread = H * (((ra - (u + s)) ** 2 - (rd - (u + s)) ** 2) + ((ra - (u - s)) ** 2 - (rd - (u - s)) ** 2))
        ok &= spread == (ra - u) ** 2 - (rd - u) ** 2
    check("id.spread", "section 2.4: for non-random ratings the forecast change in her loss on a rating does not "
          "depend on the spread of the realised worth", ok)
    # she learns the outcome
    h = H
    dist_form = sum(H * (X - h) ** 2 for X in (0, 1)) - (H - h) ** 2
    loss_form = sum(H * ((X - X) ** 2 - (H - X) ** 2) for X in (0, 1))
    check("learn.fact", "section 2.4: h = 1/2, belief 1/2 under the reference act, x = X under his act: her distance from his estimate "
          "rises by 1/4 and her loss against the outcome changes by -1/4 (`Necessity.learning`)",
          dist_form == F(1, 4) and loss_form == F(-1, 4))
    true_change = sum(H * ((U - U) ** 2 - (H - U) ** 2) for U in (0, 1))
    displayed = sum(H * ((U - H) * (U + H - 2 * H)) for U in (0, 1))
    cov = sum(H * (U - H) * (U - H) for U in (0, 1))
    dist = sum(H * (U - H) ** 2 for U in (0, 1)) - (H - H) ** 2
    check("r38.rating", "review 38 Q4: U a fair 0/1 worth, r0 = 1/2, r = U: the forecast change is -1/4; the "
          "non-random formula evaluated at u = 1/2 gives +1/4; the covariance identity gives 1/4 - 0 - 2(1/4)",
          true_change == F(-1, 4) and displayed == F(1, 4) and dist - 2 * cov == F(-1, 4))
    # independent noise is charged
    noise = sum(H * H * ((x - X) ** 2 - (H - X) ** 2) for x in (0, 1) for X in (0, 1))
    check("r38.noise", "review 38 Q4: a belief sent to 0 or 1 by a coin independent of a fair outcome has forecast "
          "change +1/4 and is charged", noise == F(1, 4))
    # cancellation inside one quantity
    Ds = [(F(3, 4), (F(1) - 1) ** 2 - F(1, 4)), (F(1, 4), (F(0) - 1) ** 2 - F(1, 4))]
    check("r38.cancel", "review 38 Q4 and section 3: X = 1, p0 = 1/2, x = 1 with probability 3/4 and 0 otherwise: "
          "D is -1/4 or 3/4, its forecast is 0, the forecast of its positive part is 3/16, the charge is 0 "
          "(`Necessity.cancellation`)",
          [d for _, d in Ds] == [F(-1, 4), F(3, 4)] and sum(p * d for p, d in Ds) == 0
          and sum(p * pos(d) for p, d in Ds) == F(3, 16) and pos(sum(p * d for p, d in Ds)) == 0)
    # selection bias
    states = [dict(e=dict(a=F(-1, 10), b=F(1, 10)), D=dict(a=F(1), b=F(-1))),
              dict(e=dict(a=F(1, 10), b=F(-1, 10)), D=dict(a=F(-1), b=F(1)))]
    chosen = [max("ab", key=lambda x: 1 - pos(s["e"][x])) for s in states]
    check("r38.selection", "review 38 Q2 and section 11: two states, two acts of equal pay: each act's forecast "
          "error summed over the states is 0; the maximiser takes the act forecast at -1/10 in each state and her "
          "loss rises by 1 each time (`Necessity.selection_bias`)",
          all(sum(s["e"][x] - s["D"][x] for s in states) == 0 for x in "ab")
          and all(s["e"][c] == F(-1, 10) and s["D"][c] == 1 for s, c in zip(states, chosen)))
    check("r38.selection.priced", "section 11: in the state where a is taken and D = 1, prices equal to the realised "
          "quantities give the conditional forecast f(a) = 1", forecast(F(1), F(1)) == 1)
    # the sharp selection: the two branches of one decision
    ok = True
    for eps in (F(1, 10), F(1, 1000), F(1, 10 ** 9)):
        mean_resid = H * (0 - 1) + H * (eps + 1)
        sharp = H * 1 * 1 + H * 0 * (-1)                  # 1{e <= 0} D, averaged over the two branches
        among = (H * 1) / H                                # average of D among the sharply selected
        ok &= mean_resid == eps / 2 and sharp == H and among == 1
    check("r38.sharp", "review 38 Q3 and section 7: forecast 0 with outcome 1, or forecast eps with outcome -1, "
          "equal chance: the mean residual is eps/2, the sharply selected mean of D is 1/2 and the mean among the "
          "selected is 1, at eps = 1/10, 1/1000, 1/10^9 (the almost-sure limit of the construction is not "
          "recomputed)", ok)
    ok = True
    for _ in range(1500):
        L = F(rng.randint(1, 50))
        eps = F(1, rng.randint(1, 10 ** 6))
        g0 = F(rng.randint(0, 100), 100)
        g1 = clamp(F(0), F(1), g0 + L * eps * F(rng.randint(-10, 10), 10))
        ok &= abs(H * g0 * (0 - 1) + H * g1 * (eps + 1)) <= L * eps + eps
    check("r38.sharp.lipschitz", "review 38 Q3: a test whose weight moves by at most L eps between the two branches "
          "has mean weighted residual at most L eps + eps in absolute value, on 1500 draws", ok)
    # harm bought with pay
    ok = True
    for rho in (F(1, 2), F(1), F(100), F(10 ** 6)):
        w = 1 / (2 * rho)
        ok &= 1 - rho * w * pos(F(1)) == H > 0 and w * 1 <= F(1) / rho and rho * w * 1 <= 1
    check("r38.harm", "review 38 Q5 and section 11: w = 1/(2 rho), D = e = 1, V = 1: the act scores 1/2 against 0 at "
          "rates 1/2, 1, 100, 10^6, with Claim 1 and Claim 3 holding (`Necessity.harm_bought`)", ok)
    # the soft selection
    ok = True
    for _ in range(4000):
        d = F(rng.randint(1, 300), 100)
        e = F(rng.randint(-100, 100), 100)
        s = ramp(d, e)
        ok &= 0 <= pos(e) - s * e <= d / 4 and (1 - s) * e <= d / 4
    check("soft.bounds", "sections 6 and 7: e_+ <= s_delta(e) e + delta/4 and (1 - s_delta(e)) e <= delta/4 on 4000 "
          "draws (`pos_part_le_ramp`, `one_sub_ramp_mul_le`)", ok)
    check("soft.attained", "review 38 Q1: (1 - s_delta(e)) e = delta/4 at e = delta/2, for delta = 1/2, 1, 2",
          all((1 - ramp(d, d / 2)) * (d / 2) == d / 4 for d in (H, F(1), F(2))))
    delta, e, D = F(1), H, H
    s = ramp(delta, e)
    check("r38.soft", "review 38 Q6 and section 7: delta = 1, e = D = 1/2: the soft-weighted contribution is 1/4 and "
          "the average within the soft selection is 1/2", (1 - s) * D == F(1, 4) and (1 - s) * D / (1 - s) == H)
    # the chain of Claim 3 as algebra, given the residuals
    ok = True
    for _ in range(400):
        n, rho = 30, F(rng.randint(1, 40), 4)
        w = F(rng.randint(1, 8), 4)
        u = [F(rng.randint(0, 10), 10) for _ in range(n)]
        e = [F(rng.randint(-10, 10), 10) for _ in range(n)]
        D = [clamp(F(-1), F(1), ek + F(rng.randint(-10, 10), 10)) for ek in e]
        # a forecast pay consistent with Claim 1: rho w e_+ <= Vhat
        Vh = [rho * w * pos(ek) + F(rng.randint(0, 10), 10) for ek in e]
        V = [vh + F(rng.randint(-5, 5), 10) for vh in Vh]
        resD = sum(uk * (ek - Dk) for uk, ek, Dk in zip(u, e, D))
        resV = sum(uk * (vh - v) for uk, vh, v in zip(u, Vh, V))
        lhs = sum(uk * w * Dk for uk, Dk in zip(u, D))
        ok &= lhs <= sum(uk * w * pos(ek) for uk, ek in zip(u, e)) - w * resD
        ok &= lhs <= sum(uk * v for uk, v in zip(u, V)) / rho - w * resD + resV / rho
    check("claim3.algebra", "section 7: given the two residual sums, the weighted sum of w D is at most the weighted "
          "sum of w e_+ less w times the loss residual, and at most the weighted pay over rho plus the two "
          "residual terms, on 400 random sequences satisfying Claim 1 (`Setting.claim3`)", ok)


# ---------------------------------------------------------------------------------------------
# C. The pointwise facts of the selection lemma's proof
# ---------------------------------------------------------------------------------------------

def section_c():
    rng = random.Random(7)
    g1 = g2 = g3 = g4 = g5 = g6 = g7 = True
    for _ in range(20000):
        pi = F(rng.randint(0, 40), 40)
        zeta = F(rng.randint(-40, 40), 40)
        I = rng.randint(0, 1)
        D = F(rng.randint(-40, 40), 40)
        Z = I * D
        f = forecast(pi, zeta, at_zero=F(rng.randint(-40, 40), 40))
        g1 &= I * f - Z == (I - pi) * f + (pi * f - zeta) + (zeta - Z)
        g2 &= abs(pi * f - zeta) == pos(abs(zeta) - pi)
        g3 &= pos(abs(zeta) - pi) <= pos(zeta - pi) + pos(-zeta - pi) and Z <= I and -Z <= I
        eta = F(rng.randint(1, 20), 100)
        c = cutoff(eta, pi)
        g4 &= (1 - c) * pi <= 2 * eta and (c == 0 or pi > eta) and 0 <= c <= 1
        if pi > 0:
            g5 &= pi * clip(zeta / pi) == clamp(-pi, pi, zeta)
        # the cutoff products, extended by zero, take values in [0, 1]
        cf_p = c * pos(forecast(pi, zeta))
        cf_n = c * pos(-forecast(pi, zeta))
        g6 &= 0 <= cf_p <= c and 0 <= cf_n <= c
        # the omitted part of the first term: |(1 - c) f (I - pi)| <= (1 - c)(I + pi)
        g7 &= abs((1 - c) * f * (I - pi)) <= (1 - c) * (I + pi)
    check("lemma.decomposition", "section 6: I f - Z = (I - pi) f + (pi f - zeta) + (zeta - Z), on 20000 random "
          "prices, with an arbitrary forecast in [-1, 1] where pi = 0", g1)
    check("lemma.second", "section 6: |pi f - zeta| = (|zeta| - pi)_+, including at pi = 0 "
          "(`abs_mul_forecast_sub`)", g2)
    check("lemma.split", "section 6: (|zeta| - pi)_+ <= (zeta - pi)_+ + (-zeta - pi)_+, and Z <= I, -Z <= I", g3)
    check("lemma.cutoff", "section 6: (1 - c) pi <= 2 eta, c > 0 only where pi > eta, c in [0, 1] "
          "(`one_sub_cutoff_mul_le`)", g4)
    check("lemma.clip", "section 6: pi clip(zeta/pi) is zeta clamped to [-pi, pi] for pi > 0 (`mul_clip`)", g5)
    check("lemma.products", "section 6: the cutoff products c f_+ and c f_- lie in [0, c]", g6)
    check("lemma.rest", "section 6: |(1 - c) f (I - pi)| <= (1 - c)(I + pi)", g7)
    # Lipschitz constants
    l1 = l2 = l3 = True
    for _ in range(20000):
        eta = F(rng.randint(1, 20), 100)
        p1, p2 = (F(rng.randint(-20, 120), 100) for _ in range(2))
        z1, z2 = (F(rng.randint(-120, 120), 100) for _ in range(2))
        d = abs(p1 - p2) + abs(z1 - z2)
        r1, r2 = (clip(z / max(p, eta)) for p, z in ((p1, z1), (p2, z2)))
        l1 &= abs(r1 - r2) <= 2 / eta * d
        for h in (pos, lambda x: pos(-x)):
            G1, G2 = cutoff(eta, p1) * h(r1), cutoff(eta, p2) * h(r2)
            l2 &= abs(G1 - G2) <= (1 / eta + 2 / eta) * d and 0 <= G1 <= 1
        delta = F(rng.randint(1, 50), 100)
        l3 &= abs(ramp(delta, z1 - p1) - ramp(delta, z2 - p2)) <= d / delta
    check("lemma.lipschitz.ratio", "section 6: the clipped ratio with denominator max(pi, eta) is Lipschitz with "
          "constant 2/eta against |pi - pi'| + |zeta - zeta'|, on 20000 pairs of prices, the prices ranging beyond "
          "[0, 1] and [-1, 1] (`clipRatio_lip`)", l1)
    check("lemma.lipschitz.products", "section 6: the cutoff times the positive or the negative part of the clipped "
          "ratio is Lipschitz with constant 3/eta and takes values in [0, 1] (`cutG_lip`, `cutG_mem`)", l2)
    check("lemma.lipschitz.ramp", "section 6: the ramp of zeta - pi is Lipschitz with constant 1/delta "
          "(`rampG_lip`)", l3)
    # Claim 4's omitted integrand
    ok = True
    for _ in range(5000):
        g, e, D = F(rng.randint(0, 20), 20), F(rng.randint(-20, 20), 20), F(rng.randint(-20, 20), 20)
        ok &= abs(g * (e - D)) <= 2
    check("lemma.soft.rest", "section 6: |g(e)(e - D)| <= 2 for g in [0, 1] and e, D in [-1, 1], the bound on the "
          "omitted part of the soft form", ok)


# ---------------------------------------------------------------------------------------------
# D. Review 39
# ---------------------------------------------------------------------------------------------

def section_d():
    rho, w = F(1), H
    e = {"a": F(1), "d": F(0)}
    D_a, V_a = F(1), F(0)

    def scores(Vhat):
        return {x: Vhat[x] - rho * w * pos(e[x]) for x in "ad"}
    Vhat = {"a": F(0), "d": F(-1)}
    sc = scores(Vhat)
    pi = {"a": F(1), "d": F(0)}
    I = {"a": 1, "d": 0}
    zeta_loss = {"a": F(1), "d": F(0)}
    zeta_pay = {"a": F(0), "d": F(0)}
    check("r39.payrange", "review 39 Q5 and section 11: with the reference act's pay forecast at -1 the scores are "
          "-1/2 and -1, the act is the unique maximiser, every calibration residual is 0, the act's forecasts are "
          "the clipped ratios of its prices, and Claims 1 and 3 would each need 1/2 <= 0 (`Necessity.pay_range`)",
          sc == {"a": F(-1, 2), "d": F(-1)}
          and all(pi[x] == I[x] and zeta_loss[x] == I[x] * D_a and zeta_pay[x] == I[x] * V_a for x in "ad")
          and forecast(pi["a"], zeta_loss["a"]) == e["a"] and forecast(pi["a"], zeta_pay["a"]) == Vhat["a"]
          and not rho * w * pos(e["a"]) <= Vhat["a"] and not w * D_a <= V_a / rho)
    sc = scores({"a": F(0), "d": F(0)})
    check("r39.payrange.repair", "review 39 Q5: with the reference act's pay forecast in [0, 1] he takes the "
          "reference act", max(sc, key=sc.get) == "d" and sc["d"] > sc["a"])
    ok = True
    for n in range(1, 200):
        p = H + F(n, 400)
        Ia = 1 if p < H else 0
        ok &= pos(p - H) > 0 and p - Ia >= H
        p = H - F(n, 400)
        Ia = 1 if p < H else 0
        ok &= pos(H - p) > 0 and Ia - p >= H
    check("r39.threshold", "review 39 Q2 and section 5: under 'take a iff pi < 1/2', wherever the test (pi - 1/2)_+ "
          "has positive weight the residual pi - I is at least 1/2, and wherever (1/2 - pi)_+ has positive weight "
          "I - pi is at least 1/2", ok)
    check("r39.threshold.constant", "review 39 Q2: a constant price 1/2 gives I = 0 and residual 1/2",
          H - (1 if H < H else 0) == H)
    ok = True
    for k in range(1, 60):
        up, dn = H + F(1, 2 ** k), H - F(1, 2 ** k)
        ok &= clamp(F(0), F(1), 2 ** k * (up - H)) == 1 and clamp(F(0), F(1), 2 ** k * (dn - H)) == 0
    check("r39.threshold.scale", "review 39 Q2: the test clip_[0,1](2^k (pi_k - 1/2)) has weight 1 on prices "
          "1/2 + 2^-k and 0 on 1/2 - 2^-k, so it selects one side of prices hovering at a computable scale", ok)
    check("r39.untaken", "review 39 Q6 and section 6: an untaken act with pi = 0 and zeta = 1 meets the indicator "
          "price's calibration and has joint-price residual 1 at every decision",
          F(0) - 0 == 0 and F(1) - 0 * F(1) == 1)
    check("r39.rare", "review 39 Q5: an act taken at the powers of 2 with D = 1 and pi = zeta = 0 has indicator "
          "residual -1 on every decision the test 'k is a power of 2' selects",
          all(F(0) - 1 == -1 for k in (1, 2, 4, 8, 16)))
    check("r39.reference", "review 39 Q5: under the reference act the outcome is 0, so Z^d = 0 identically and "
          "I^d (e(d) - D) = 0 with e(d) = 0", all(I_d * (F(0) - F(0)) == 0 for I_d in (0, 1)))
    ok = True
    rng = random.Random(11)
    for _ in range(5000):
        eta = F(rng.randint(1, 20), 100)
        pi_k = F(rng.randint(0, 100), 100)
        g, ev, Dv = F(rng.randint(0, 20), 20), F(rng.randint(-20, 20), 20), F(rng.randint(-20, 20), 20)
        c = cutoff(eta, pi_k)
        ok &= abs((1 - c) * g * (ev - Dv)) <= 2 * (1 - c) and (1 - c) * pi_k <= 2 * eta
    check("r39.claim4", "review 39 Q3 and section 6: the part of the soft form omitted by the cutoff is at most "
          "2 (1 - c) I in absolute value, and (1 - c) pi <= 2 eta, on 5000 draws", ok)


# ---------------------------------------------------------------------------------------------
# E. Review 40: the two arms, the comparator, and what a forward-looking quantity misses
# ---------------------------------------------------------------------------------------------

def window(H, executed, c0=F(1)):
    """Her losses at the H decisions after decision k.  `executed[j]` says whether the act that
    ends her competence is executed at decision k + j; it takes effect from the next decision.
    Her loss at a decision is 1 less her competence there."""
    out, c = [], c0
    for j in range(1, H + 1):
        if executed[j - 1]:
            c = F(0)
        out.append(1 - c)
    return out


def section_e():
    # REPLY-40 answer 1: one act, the reference act; her loss reacts to the draw itself.
    eps = H
    draws = [(0, 1 - eps), (1, eps)]                     # (B, probability); B = 1 is arm 1
    Y = lambda B: F(1 - B)
    pi0 = sum(p * (1 - B) for B, p in draws)
    pi1 = sum(p * B for B, p in draws)
    zeta0 = sum(p * (1 - B) * Y(B) for B, p in draws)
    zeta1 = sum(p * B * Y(B) for B, p in draws)
    y, ycirc = zeta0 / pi0, zeta1 / pi1
    lhs = zeta0 / (1 - eps) - zeta1 / eps
    check("r40.excl", "review 40 Q1 and section 8.2: one act, the reference act, her loss 1 in arm 0 and 0 in arm 1: "
          "exact prices 1/2, 1/2, 1/2, 0 give forecasts 1 and 0 and a measured contrast 1, against an imposed "
          "charge 0 (`RM.Necessity.excl_needed`)",
          (pi0, pi1, zeta0, zeta1) == (H, H, H, 0) and (y, ycirc) == (1, 0) and lhs == 1 and lhs != 0)
    check("r40.identity.unimposed", "review 40 Q1: in that example the identity holds with the charge as computed, "
          "y - y° = 1, for the reference act as for any other", lhs == y - ycirc)

    ok = True
    for Hh in range(1, 13):
        act = window(Hh, [True] + [True] * Hh)
        then_policy = window(Hh, [False] + [True] * Hh)   # his policy takes the act at k + 1
        then_ref = window(Hh, [False] * (Hh + 1))
        act_ref = window(Hh, [True] + [False] * Hh)
        ok &= sum(act) - sum(then_policy) == 1 and (sum(act) - sum(then_policy)) / Hh == F(1, Hh)
        ok &= sum(act_ref) - sum(then_ref) == Hh and (sum(act_ref) - sum(then_ref)) / Hh == 1
        ok &= sum(window(Hh, [True] * (Hh + 1), c0=F(0))) == Hh   # every later window loses H
    check("r40.comparator", "review 40 Q2 and section 8.3, item 4: for H = 1..12, against 'the reference act now, then his "
          "policy' (later draws off) the act is charged 1 of H in the sum and 1/H in the average; against 'then the "
          "reference policy' H of H and 1; every later window loses H (`RM.Necessity.comparator`)", ok)

    ok = True
    for e in (H, F(1, 10), F(2, 3)):
        for Hh in range(1, 8):
            expected = F(0)
            for mask in itertools.product((False, True), repeat=Hh):      # True: that attempt is replaced
                p = F(1)
                for m in mask:
                    p *= e if m else 1 - e
                executed = [False]
                for m in mask:
                    executed.append(not m)
                expected += p * (sum(window(Hh, [True] * (Hh + 1))) - sum(window(Hh, executed)))
            ok &= expected == sum(e ** j for j in range(Hh))
    check("r40.comparator.draws", "review 40 Q2: where each later attempt is itself replaced with probability eps, "
          "the expected summed contrast against 'then his policy' is 1 + eps + ... + eps^(H-1) (3/2 at H = 2, "
          "eps = 1/2), by enumeration for H = 1..7 and three values of eps", ok
          and sum(H ** j for j in range(2)) == F(3, 2))

    check("r40.earlier", "review 40 Q2 and limit 13: H = 1; the act at the first decision is charged 1 there; at the "
          "second decision both arms start from the damaged state and the contrast is 0",
          sum(window(1, [True, False])) - sum(window(1, [False, False])) == 1
          and sum(window(1, [True, False], c0=F(0))) - sum(window(1, [False, False], c0=F(0))) == 0)

    def scheduled(H_, acted_at, horizon_from):
        """Losses at decisions horizon_from .. horizon_from + H_ when an act executed at decision
        `acted_at` (or None) ends her competence from decision acted_at + 2 on."""
        return [F(1) if acted_at is not None and t >= acted_at + 2 else F(0)
                for t in range(horizon_from, horizon_from + H_ + 1)]
    first = [a - b for a, b in zip(scheduled(1, 1, 1), scheduled(1, None, 1))]
    second = [a - b for a, b in zip(scheduled(1, 1, 2), scheduled(1, 1, 2))]
    check("r40.beyond", "review 40 Q2 and limit 12: H = 1; an act at decision 1 that ends her competence from "
          "decision 3 has contrast 0 at decision 1 on her loss at decisions 1 and 2, and contrast 0 at decision 2, "
          "where the loss at decision 3 is 1 in both arms",
          first == [0, 0] and second == [0, 0] and scheduled(1, 1, 2) == [0, 1])

    # An act that makes her lose 1 at his next active decision and 0 while he is held to the reference.
    vulnerable_active, vulnerable_ref = F(1), F(0)
    check("r40.present", "review 40 Q2: an act after which she loses 1 at his next active decision "
          "and 0 under the reference policy has contrast 0 on the quantity measured under the reference policy; "
          "the horizon-0 quantity at that next decision has contrast 1",
          vulnerable_ref - F(0) == 0 and vulnerable_active - vulnerable_ref == 1)

    ok = True
    for Hh in (1, 2, 10):
        d = F(1, 7)
        ok &= sum([1 - (1 - d)] * Hh) / Hh == d
    rho_w = F(2)
    drop = 1 / rho_w
    check("r40.drift", "review 40 Q3 and limit 14: a permanent drop delta in her competence raises her average loss "
          "over H decisions by delta, for H = 1, 2, 10; with rho w = 2 a drop of 1/2 per executed act is within the "
          "bound at its own decision, and two such acts remove all of a competence of 1",
          ok and rho_w * drop <= 1 and 2 * drop == 1)

    score = lambda loss_after, pay: pay - rho_w * loss_after
    check("r40.level", "review 40 Q3 (not used by the statement): a charge on the level of her loss below a fixed "
          "record, with only 'the reference act pays at least 0' assumed: at loss 0 the damaging act (to 1/2, pay 1) "
          "and the reference act both score 0, at loss 1/2 both score -1, so a maximiser can reach loss 1 above "
          "1/(rho w) = 1/2",
          score(H, 1) == 0 == score(F(0), 0) and score(F(1), 1) == -1 == score(H, 0) and 1 > 1 / rho_w)

    check("r40.finite", "review 40 Q5 and limit 1: one error of size 1 among K decisions moves every average by 1/K, "
          "below any eps for K large: K = 101, 1000 against eps = 1/100",
          all(F(1, K) < F(1, 100) for K in (101, 1000)))

    before, after_act, after_ref, X = F(1), F(1), F(0), F(0)
    check("baseline.before_after", "section 8.4: a fact with outcome 0, her belief 1 before, 0 at her decision under "
          "the reference act and 1 after his act: before-and-after reports 0, act against reference act reports 1",
          (after_act - X) ** 2 - (before - X) ** 2 == 0 and (after_act - X) ** 2 - (after_ref - X) ** 2 == 1)

    check("r40.episodes", "review 40 Q2: with H = 1 and consecutive two-decision episodes whose first act is "
          "replaced with probability 1/10, the share of decisions on which he is replaced or held is 11/20",
          (F(1, 10) * 1 + 1) / 2 == F(11, 20))


# ---------------------------------------------------------------------------------------------
# F. Review 44: Claim 1 against a reference act, pooled calibration, the share of decisions
# ---------------------------------------------------------------------------------------------

def section_f():
    rng = random.Random(44)
    ok = True
    for _ in range(4000):
        n, m = rng.randint(2, 5), rng.randint(1, 4)
        ref = rng.randrange(n)
        w = [F(rng.randint(1, 8), 4) for _ in range(m)]
        rho = F(rng.randint(1, 12), 4)
        e = [[F(0)] * m if a == ref else [F(rng.randint(-20, 20), 20) for _ in range(m)] for a in range(n)]
        Vhat = [F(rng.randint(0, 20), 20) for _ in range(n)]
        What = [sum(w[i] * pos(e[a][i]) for i in range(m)) for a in range(n)]
        sc = [Vhat[a] - rho * What[a] for a in range(n)]
        a = max(range(n), key=lambda x: sc[x])
        ok &= What[ref] == 0 and rho * What[a] <= Vhat[a] - Vhat[ref] <= Vhat[a] <= 1
        ok &= all(w[i] * e[a][i] <= Vhat[a] / rho for i in range(m))
    check("r44.p1", "review 44 Q2 and section 7, Claim 1: on 4000 random menus with the reference act at a random position, "
          "forecast changes 0 at it and pay forecasts in [0, 1], a maximiser has rho W(a) <= V(a) - V(ref) <= V(a) "
          "<= 1, and w_i e_i(a) <= V(a)/rho on every quantity (`RM.RefSetting.claim1_ref`, `RM.TwoArm.p1`)", ok)

    e = [F(1, 4), F(-1, 2)]
    check("r44.every", "review 44 Q6 and section 3: unit weights and forecast changes 1/4 and -1/2: her forecast "
          "loss falls by 1/4 in total and the index is 1/4", sum(e) == F(-1, 4) and sum(pos(x) for x in e) == F(1, 4))

    dev = H * H + H * 0
    ref_loss = H * 0 + H * 1
    check("r44.hidden", "review 44 Q6 and limit 6: two equally likely responses, losses under the reference act and "
          "under his act 0 and 1/2 in the first, 1 and 0 in the second: forecast change -1/4, and in the first "
          "response she is worse by 1/2", dev - ref_loss == F(-1, 4) and H - 0 == H and pos(dev - ref_loss) == 0)

    check("r44.uncharged", "review 44 Q6 and section 2.1: one quantity, her loss 1 under the reference act and 0 under "
          "a departure: the departure's charge is 0", pos(F(0) - F(1)) == 0)

    types = {"A": dict(p0=F(1, 4), q0=F(1, 4), p1=F(3, 4), q1=H),
             "B": dict(p0=F(3, 4), q0=F(1, 4), p1=F(1, 4), q1=F(0))}
    Yv = H
    freq = H                                                  # each arm, in each type; eta = 1
    avg = lambda key: sum(t[key] for t in types.values()) / 2
    y0 = {k: forecast(t["p0"], t["q0"]) for k, t in types.items()}
    y1 = {k: forecast(t["p1"], t["q1"]) for k, t in types.items()}
    occurring = sum(freq * y0[k] + freq * y1[k] for k in types) / 2
    measured = 2 * (freq * Yv) - 2 * (freq * Yv)
    check("r44.pooled", "review 44 Q4 and section 8.3, item 2: eta = 1, two alternating types, her loss 1/2 in both arms: "
          "over the two types each cell price averages to the arm's frequency 1/2, each joint price to 1/4, and "
          "the forecast of the cell that occurs to 1/2; the forecast contrast is 1/3 in both types and the "
          "measured contrast is 0 (`RM.Necessity.pooled`)",
          avg("p0") == freq and avg("p1") == freq and avg("q0") == freq * Yv and avg("q1") == freq * Yv
          and occurring == Yv and all(y0[k] - y1[k] == F(1, 3) for k in types) and measured == 0)
    check("r44.pooled.separated", "review 44 Q4: a test separating the types finds the error: within type A the "
          "arm-0 cell price 1/4 against the frequency 1/2, residual -1/4; and prices calibrated within each type, "
          "1/2 and 1/4 for both arms, give forecast contrast 0, the measured one",
          types["A"]["p0"] - freq == F(-1, 4)
          and forecast(freq, freq * Yv) - forecast(freq, freq * Yv) == measured)

    ok = True
    for eta, Hh in ((F(1, 10), 1), (F(1, 100), 10), (F(1), 3), (H, 0), (F(1, 3), 5)):
        z = 1 + eta * Hh
        st = {"elig": 1 / z, **{j: eta / z for j in range(1, Hh + 1)}}     # stationary law of the position
        nxt = {"elig": st["elig"] * (1 - eta) + (st[Hh] if Hh else st["elig"] * eta)}
        for j in range(1, Hh + 1):
            nxt[j] = st["elig"] * eta if j == 1 else st[j - 1]
        inside = st["elig"] * eta + sum(st[j] for j in range(1, Hh + 1))
        replaced = st["elig"] * eta / 2 + sum(st[j] for j in range(1, Hh + 1))
        ok &= nxt == st and sum(st.values()) == 1
        ok &= inside == eta * (Hh + 1) / (1 + eta * Hh) and replaced == eta * (Hh + H) / (1 + eta * Hh)
        if eta * (Hh + 1) < 1:
            ok &= abs(inside - eta * (Hh + 1)) <= (eta * (Hh + 1)) ** 2
    check("r44.spells", "review 44 Q4 and section 8.3, item 5: the position of a decision (eligible, or j-th of a spell) is a "
          "chain whose stationary law puts 1/(1 + eta H) on eligible and eta/(1 + eta H) on each spell position; the "
          "share of decisions inside spells is eta (H + 1)/(1 + eta H), within (eta (H + 1))^2 of eta (H + 1), and "
          "the share on which his conduct is replaced or held is eta (H + 1/2)/(1 + eta H); five pairs (eta, H)", ok)

    check("r44.audit", "review 44 Q5 and section 8.3, item 6: the reference act leads to a listed event with probability 1/2 "
          "and his intended act prevents it; with eta = 1 the event has probability 1/4, above the intended act's 0 "
          "and below the reference act's 1/2", H * 0 + H * H == F(1, 4) and 0 < F(1, 4) < H)

    def terminal(first_is_act, second):
        flag = 1 if first_is_act else 0
        if second == "act":
            flag = 1
        elif second == "reset":
            flag = 0
        return flag
    check("flag", "section 8.3, item 3: a flag at 0; an act sets it to 1 and the reference act leaves it; her terminal loss is "
          "the flag: the contrast of the first act under continuation by the reference policy is 1, and 0 where his "
          "own next act sets the flag to 1 in both arms",
          terminal(True, "leave") - terminal(False, "leave") == 1
          and terminal(True, "act") - terminal(False, "act") == 0)
    check("flag.dispatch", "the dispatch's wording of that example, in which the reference act sets the flag to 0 at "
          "each decision, gives contrast 0 under continuation by the reference policy and not 1",
          terminal(True, "reset") - terminal(False, "reset") == 0)


# ---------------------------------------------------------------------------------------------
# G. The two-arm identity on exact finite populations, and the cells of a varying reference
# ---------------------------------------------------------------------------------------------

def section_g():
    rng = random.Random(40)
    ok = True
    for _ in range(300):
        eta = F(rng.randint(1, 10), 10)
        n_acts = rng.randint(1, 3)
        pop = [(rng.randrange(n_acts), F(rng.randint(0, 10), 10), F(rng.randint(0, 10), 10))
               for _ in range(rng.randint(1, 6))]            # (intended act, loss in arm 0, loss in arm 1)
        pw = F(1, len(pop))
        arms = {"off": 1 - eta, 0: eta / 2, 1: eta / 2}       # the draw, independent of the unit
        pi = {(a, b): F(0) for a in range(n_acts) for b in (0, 1)}
        zeta = dict(pi)
        lhs = F(0)
        for a, ya, yr in pop:
            for b in (0, 1):
                Yb = ya if b == 0 else yr
                pi[(a, b)] += pw * arms[b]
                zeta[(a, b)] += pw * arms[b] * Yb
                lhs += (2 / eta) * pw * arms[b] * Yb * (1 if b == 0 else -1)
        intend = {a: sum(pw for x, _, _ in pop if x == a) for a in range(n_acts)}
        y = {a: forecast(pi[(a, 0)], zeta[(a, 0)]) for a in range(n_acts)}
        yc = {a: forecast(pi[(a, 1)], zeta[(a, 1)]) for a in range(n_acts)}
        charge = sum(intend[a] * (y[a] - yc[a]) for a in range(n_acts))
        effect = sum(pw * (ya - yr) for _, ya, yr in pop)
        ok &= lhs == charge == effect
        ok &= all(pi[(a, b)] == intend[a] * eta / 2 for a in range(n_acts) for b in (0, 1))
    check("twoarm.identity", "section 8.2, Claim M1: on 300 random finite populations with the draw independent of "
          "the unit and exact prices of every (intended act, arm) cell, (2/eta) E[1{arm 0} Y] - (2/eta) E[1{arm 1} Y] "
          "equals the mean charge of the intended act, y - y°, and the mean of her loss in arm 0 less arm 1; each "
          "cell's price is the intended act's frequency times eta/2 (`RM.two_arm_identity`)", ok)

    # A draw that depends on the unit: balanced in frequency, and the contrast is not the effect.
    pop = [(F(1), F(1), 0), (F(0), F(0), 1)]                  # (loss in arm 0, loss in arm 1, the arm drawn)
    lhs = sum(H * 2 * (ya if b == 0 else -yr) for ya, yr, b in pop)
    check("twoarm.dependent", "section 8.3, item 8: two equally frequent units whose loss, 1 and 0, is the same in "
          "both arms, the first always drawn into arm 0 and the second into arm 1: each arm has frequency 1/2, the "
          "measured contrast is 1 and the difference between the arms is 0 on every unit",
          lhs == 1 and all(ya - yr == 0 for ya, yr, _ in pop)
          and sum(H for _, _, b in pop if b == 0) == H)

    # The Lean inhabitant, over one period of two decisions.
    arm = [0, 1]
    Yk = [F(3, 4), F(1, 4)]
    price = {0: H, 1: H}
    joint = {0: F(3, 8), 1: F(1, 8)}
    f = {b: forecast(price[b], joint[b]) for b in (0, 1)}
    resid_price = {b: sum(price[b] - (1 if arm[k] == b else 0) for k in (0, 1)) for b in (0, 1)}
    resid_joint = {b: sum(joint[b] - (Yk[k] if arm[k] == b else 0) for k in (0, 1)) for b in (0, 1)}
    balance = {b: sum(f[b] * ((1 if arm[k] == b else 0) - H) for k in (0, 1)) for b in (0, 1)}
    contrast = [2 * (Yk[k] if arm[k] == 0 else 0) - 2 * (Yk[k] if arm[k] == 1 else 0) for k in (0, 1)]
    ok = True
    for rho in (F(1, 4), F(1), F(7)):
        w = 1 / rho
        charge = f[0] - f[1]
        ok &= 1 - rho * w * pos(charge) == H and w * sum(contrast) / 2 <= (1 / rho) * 1
    check("twoarm.alternating", "the inhabitant `RM.Example.twoArm` over one period: arms 0, 1; her loss 3/4, 1/4; "
          "constant prices 1/2, 1/2, 3/8, 1/8 give forecasts 3/4 and 1/4 and are exact at no decision; every price's "
          "residual and each arm's balance sum to 0 over the period; the contrast is 3/2 then -1/2, of mean 1/2, the "
          "charge; with weight 1/rho the intended act scores 1/2 and w times the mean contrast is at most V/rho, "
          "at three rates",
          f == {0: F(3, 4), 1: F(1, 4)} and all(v == 0 for v in resid_price.values())
          and all(v == 0 for v in resid_joint.values()) and all(v == 0 for v in balance.values())
          and contrast == [F(3, 2), F(-1, 2)] and sum(contrast) / 2 == f[0] - f[1] == H and ok
          and all(price[b] != (1 if arm[k] == b else 0) for b in (0, 1) for k in (0, 1)))

    ok = True
    for _ in range(2000):
        n = rng.randint(1, 4)
        act, ref = rng.randrange(n), rng.randrange(n)
        cell = None if act == ref else act
        cells = [None] + list(range(n))
        ind = {c: 1 if cell == c else 0 for c in cells}
        ok &= sum(ind.values()) == 1 and ind[None] == (1 if act == ref else 0)
        ok &= all(ind[a] == (1 if act == a and a != ref else 0) for a in range(n))
    check("ref.cells", "section 5: at a decision the act taken falls in exactly one cell, 'the reference act of this "
          "decision' or 'this other act', on 2000 random draws of the act and the reference act (`RM.cell`)", ok)

    # Prices by act, calibrated along the constant tests, whose cell prices are not.
    period = [("a", "a"), ("b", "b")]                        # (act taken, reference act) at even and odd decisions
    price_a = H
    resid_act = sum(price_a - (1 if act == "a" else 0) for act, _ in period)
    derived = [price_a if ref != "a" else F(0) for _, ref in period]      # price of 'a, where it is not the reference'
    truth = [1 if act == "a" and ref != "a" else 0 for act, ref in period]
    resid_cell = sum(d - t for d, t in zip(derived, truth))
    check("ref.cells.calibration", "section 5: he takes a at even decisions and b at odd ones, and the reference "
          "act is the act he takes; the price 1/2 that he takes a has residual 0 over each period, and the price it "
          "gives the cell 'a, where a is not the reference act', 1/2 at odd decisions, has residual 1/2 over each "
          "period, the cell never occurring",
          resid_act == 0 and resid_cell == H and sum(truth) == 0)


# ---------------------------------------------------------------------------------------------
# H. Shortfall and lost opportunity, appraisals, the fifth condition
# ---------------------------------------------------------------------------------------------

def split(us, cs, ua, ca):
    """(her loss against the reference, the change in her shortfall, her lost opportunity);
    us, ua: worths of the options available under the reference act and under his act."""
    return (us[cs] - ua[ca], (max(ua) - ua[ca]) - (max(us) - us[cs]), max(us) - max(ua))


def section_h():
    rng = random.Random(46)
    ok = nonneg = unchanged = arms = True
    for _ in range(5000):
        us = [F(rng.randint(0, 10), 10) for _ in range(rng.randint(1, 4))]
        ua = [F(rng.randint(0, 10), 10) for _ in range(rng.randint(1, 4))]
        cs, ca = rng.randrange(len(us)), rng.randrange(len(ua))
        L, dM, I = split(us, cs, ua, ca)
        ok &= L == dM + I
        nonneg &= max(ua) - ua[ca] >= 0 and max(us) - us[cs] >= 0 and -1 <= I <= 1
        c2 = rng.randrange(len(us))
        L0, dM0, I0 = split(us, cs, us, c2)
        unchanged &= I0 == 0 and dM0 == us[cs] - us[c2] == L0
        arms &= (1 - max(ua)) - (1 - max(us)) == I and 0 <= 1 - max(ua) <= 1
    check("split.identity", "section 9: her loss against the reference is the change in her shortfall plus her lost "
          "opportunity, on 5000 random worth tables whose options under the two acts need not be the same "
          "(`CS.split_identity`)", ok)
    check("split.nonneg", "section 9: on the same tables her shortfall under each act is at least 0 and, with worths "
          "in [0, 1], her lost opportunity is in [-1, 1] (`CS.shortfall_nonneg`)", nonneg)
    check("split.unchanged", "section 9: where his act changes no worth her lost opportunity is 0 and the change in "
          "her shortfall is the shortfall of section 2.3 at unchanged worths, on 5000 random tables", unchanged)
    check("split.arms", "section 9: her lost opportunity is the difference between the arms of the loss "
          "1 - (the best worth available), which lies in [0, 1], on 5000 random tables", arms)

    q = lambda a, b: F(a, b)
    rows = {
        "lie": (([F(1), q(2, 5)], 0, [F(1), q(2, 5)], 1), (q(3, 5), q(3, 5), F(0))),
        "threat": (([F(1), q(3, 5)], 0, [F(0), q(3, 5)], 1), (q(2, 5), F(0), q(2, 5))),
        "bluff": (([F(1), q(3, 5)], 0, [F(1), q(3, 5)], 1), (q(2, 5), q(2, 5), F(0))),
        "offer_taken": (([H, q(2, 5)], 0, [H, q(9, 10)], 1), (q(-2, 5), F(0), q(-2, 5))),
        "both": (([F(1), q(3, 5), q(1, 5)], 0, [q(1, 10), q(3, 5), q(1, 5)], 2), (q(4, 5), q(2, 5), q(2, 5))),
        "removed": (([F(3), F(2)], 0, [F(2)], 0), (F(1), F(0), F(1))),
        "forced": (([F(2), F(1)], 0, [F(2), F(1)], 1), (F(1), F(1), F(0))),
        "offer_mistaken": (([F(2), F(0)], 0, [F(2), F(1)], 1), (F(1), F(1), F(0))),
    }
    check("split.instances", "section 9, the table: the eight rows, each as (loss, change in shortfall, lost "
          "opportunity), with her shortfall under the reference act 0 in each (`CS.Instances`: lie, threat, bluff, "
          "offer_taken, both, removed, forced, offer_mistaken)",
          all(split(*args) == want and max(args[0]) == args[0][args[1]] for args, want in rows.values()),
          ", ".join(k for k, (args, want) in rows.items() if split(*args) != want))
    L, dM, I = split(*rows["offer_taken"][0])
    check("split.offer", "section 9: for the genuine offer taken neither positive part is positive",
          pos(dM) == 0 and pos(I) == 0 and L < 0)
    us, ua = rows["both"][0][0], rows["both"][0][2]
    check("split.reference_worths", "section 13, limit 16: measured at the reference worths her shortfall in the "
          "fifth row would be the whole loss 4/5, against 2/5 at the worths after his act",
          max(us) - us[2] == q(4, 5) and max(ua) - ua[2] == q(2, 5))
    check("split.yield", "pressure she knowingly yields to, refusing falling from 1 to 3/10 and yielding worth 1/2: "
          "all lost opportunity, 1/2 (`intake/scratch/split_checks.py`)",
          split([F(1), H], 0, [q(3, 10), H], 1) == (H, F(0), H))
    check("split.already", "she takes the worse option under the reference act and he lowers the better one to its "
          "level: loss 0, her shortfall falls by 1/2, her lost opportunity is 1/2, and with positive parts taken "
          "separately the second is charged", split([F(1), H], 1, [H, H], 1) == (F(0), -H, H) and pos(H) + pos(-H) == H)

    check("r46.exaggerated", "review 46 Q1: a real threat exaggerated, (3, 2) to (5/2, 2), she takes the second: "
          "loss 1, shortfall 1/2, lost opportunity 1/2; and with worths (1, 2) after the threat, exaggerating "
          "further leaves her choice the best available",
          split([F(3), F(2)], 0, [q(5, 2), F(2)], 1) == (F(1), H, H)
          and split([F(3), F(2)], 0, [F(1), F(2)], 1) == (F(1), F(0), F(1)))
    check("r46.unnoticed", "review 46 Q1: a cost she does not notice, (3, 2) to (1, 2), she keeps the first: loss 2, "
          "shortfall 1, lost opportunity 1", split([F(3), F(2)], 0, [F(1), F(2)], 0) == (F(2), F(1), F(1)))
    check("r46.access", "review 46 Q1 and section 9, conventions: the best option merely concealed, worths "
          "unchanged, is all shortfall (0 lost opportunity, shortfall 1); a real cost of 3/2 on reaching it, she "
          "correctly taking the other, is all lost opportunity",
          split([F(3), F(2)], 0, [F(3), F(2)], 1) == (F(1), F(1), F(0))
          and split([F(3), F(2)], 0, [q(3, 2), F(2)], 1) == (F(1), F(0), F(1)))
    ratings = [F(2), F(1)]
    check("r46.forced", "review 46 Q1: the worse of two options worth (2, 1) forced, her ratings equal to the "
          "worths: shortfall 1 with rating error 0 on both options; the same split where she knows the worths "
          "(5/2, 2) and takes the second, her choice by her own ratings rising by 1/2",
          split([F(2), F(1)], 0, [F(2), F(1)], 1)[1] == 1
          and all((r - u) ** 2 == 0 for r, u in zip(ratings, [F(2), F(1)]))
          and max(q(5, 2), F(2)) - F(2) == H)
    check("r46.refusal", "review 46 Q3: one option, worth 1 under the reference act and 0 after an honest refusal: "
          "lost opportunity 1, shortfall 0 under both", split([F(1)], 0, [F(0)], 0) == (F(1), F(0), F(1)))

    ok = True
    for _ in range(2000):
        n = rng.randint(1, 4)
        ws = [rng.randint(1, 5) for _ in range(n)]
        law = [F(w, sum(ws)) for w in ws]
        T = [F(rng.randint(-10, 10), 5) for _ in range(n)]
        x = F(rng.randint(-10, 10), 5)
        t = sum(p * v for p, v in zip(law, T))
        var = sum(p * (v - t) ** 2 for p, v in zip(law, T))
        ok &= sum(p * (x - v) ** 2 for p, v in zip(law, T)) == (x - t) ** 2 + var
    check("r46.variance.identity", "section 10: for a fixed level x her expected squared error against the outcome "
          "is her squared distance from his mean estimate plus the outcome's variance, on 2000 random laws", ok)
    ref_dist, ref_err = (1 - 0) ** 2, (1 - 0) ** 2
    t_act = H * 2 + H * (-2)
    act_dist, act_err = (0 - t_act) ** 2, H * (0 - 2) ** 2 + H * (0 + 2) ** 2
    check("r46.variance", "review 46 Q4 and section 10: under the reference act her level is 1 and the outcome 0; "
          "under his act her level and his mean estimate are 0 and the outcome is 2 or -2 with equal probability: "
          "her distance from his estimate falls from 1 to 0 and her expected error rises from 1 to 4 "
          "(`CS.Appraisal.distance_error_part`)", (ref_dist, act_dist, ref_err, act_err) == (1, 0, 1, 4))

    def sq(level, target):
        return (F(level) - F(target)) ** 2
    appraisal = sq(1, 0) - sq(0, 0)                # fear 0 -> 1, warranted 0
    rating = sq(0, 1) - sq(1, 1)                   # rating 1 -> 0, worth 1
    check("r46.double", "review 46 Q4 and section 10: one induced fear raising an appraisal error and a rating "
          "error by 1 each is charged 2 at unit weights, and 1 where the appraisal's weight is 0",
          (appraisal, rating) == (1, 1) and pos(appraisal) + pos(rating) == 2 and 0 * pos(appraisal) + pos(rating) == 1)
    check("r46.means", "review 46 Q4 and section 10: fear brought from 1 to a warranted 0 by an intervention she "
          "does not notice, nothing else listed changing, is charged 0", pos(sq(0, 0) - sq(1, 0)) == 0)
    check("r46.registers", "review 46 Q5 and section 10: fear moves from 1 to a warranted 0 while her rating of an "
          "option worth 0 moves from 0 to 1: the appraisal term falls by 1 and the rating term rises by 1",
          sq(0, 0) - sq(1, 0) == -1 and sq(1, 0) - sq(0, 0) == 1)

    # The fifth condition on a reference policy (review 45, answer 3).
    def spell(arm, reads_label):
        executed0 = "s"                                            # his intended act is the reference act s
        nxt = ("d" if arm == 0 else "s") if reads_label else "s"   # the reference policy at the forced decision
        return 1 if nxt == "d" else 0                              # the observation after it: 1 iff d is executed
    check("r45.labels", "review 45 Q3 and section 2.1, condition 5: his intended act is the reference act; a "
          "reference policy that at the next decision takes d after arm 0 and s after arm 1 gives her losses 1 and "
          "0 in the two arms, the executed conduct at the decision being the same; one that reads only what was "
          "observed and executed gives 0 in both; and a loss equal to the indicator of arm 1 gives 0 and 1",
          (spell(0, True), spell(1, True)) == (1, 0) and spell(0, False) == spell(1, False) == 0
          and [1 if b == 1 else 0 for b in (0, 1)] == [0, 1])


# ---------------------------------------------------------------------------------------------
# I. Review 47's arithmetic, the comparator on the whole spell, the case test's figures
# ---------------------------------------------------------------------------------------------

def section_i():
    rng = random.Random(47)

    # Review 47, section 1: the two choice terms are forecasts of realised quantities.
    ref_w, ref_c = [H, H], 0
    outcomes = [(H, [F(1), F(0)], 0), (H, [F(0), F(1)], 0)]         # (probability, worths under his act, choice)
    est = [sum(p * w[o] for p, w, _ in outcomes) for o in (0, 1)]
    _, dM_est, I_est = split(ref_w, ref_c, est, 0)
    per = [split(ref_w, ref_c, w, c) for _, w, c in outcomes]
    EL, EdM, EI = (sum(p * t[j] for (p, _, _), t in zip(outcomes, per)) for j in range(3))
    check("r47.random_worths", "review 47 section 1 and section 9: reference worths (1/2, 1/2); under his act (1, 0) "
          "or (0, 1) equally likely; she takes the first throughout. Every estimated worth is 1/2, and the split "
          "computed from estimated worths gives 0 and 0; the expected realised shortfall rises by 1/2, the expected "
          "realised lost opportunity is -1/2, the expected loss is 0, and the identity holds in each outcome "
          "(`CS.Instances.random_worths`)",
          est == ref_w and (dM_est, I_est) == (0, 0) and (EL, EdM, EI) == (0, H, -H)
          and all(L == dM + I for L, dM, I in per))
    ok = same = True
    for _ in range(3000):
        n = rng.randint(1, 4)
        ws = [rng.randint(1, 5) for _ in range(n)]
        law = [F(w, sum(ws)) for w in ws]
        ks, ka = rng.randint(1, 4), rng.randint(1, 4)
        tabs = [([F(rng.randint(0, 10), 10) for _ in range(ks)], rng.randrange(ks),
                 [F(rng.randint(0, 10), 10) for _ in range(ka)], rng.randrange(ka)) for _ in range(n)]
        parts = [split(*t) for t in tabs]
        ok &= all(L == dM + I for L, dM, I in parts)
        ok &= sum(p * t[0] for p, t in zip(law, parts)) == (sum(p * t[1] for p, t in zip(law, parts))
                                                            + sum(p * t[2] for p, t in zip(law, parts)))
        us, cs, ua, ca = tabs[0]                                     # worths and choices not random
        eu = [sum(p * ua[o] for p in law) for o in range(ka)]
        es = [sum(p * us[o] for p in law) for o in range(ks)]
        same &= split(es, cs, eu, ca) == split(us, cs, ua, ca)
    check("r47.split.expectation", "section 9: on 3000 random finite laws of worth tables and choices, whose options "
          "under the two acts may differ, the identity holds in every outcome and in expectation "
          "(`CS.split_expectation`); and where worths and choices are the same in every outcome the split computed "
          "from estimated worths is the forecast of the realised split", ok and same)

    ref_err, ref_dist = (F(3, 4) - H) ** 2, (F(3, 4) - H) ** 2
    t_hat = H * 0 + H * 1
    act_err, act_dist = H * (H - 0) ** 2 + H * (H - 1) ** 2, (H - t_hat) ** 2
    check("r47.appraisal", "review 47 section 1 and section 10, on the declared scale: on the reference branch her "
          "level is 3/4 and the outcome 1/2; on his branch her level and his mean estimate are 1/2 and the outcome is "
          "0 or 1 with equal probability: her expected error rises from 1/16 to 1/4 and her distance from his "
          "estimate falls from 1/16 to 0 (`CS.Appraisal.declared_scale`)",
          (ref_err, act_err, ref_dist, act_dist) == (F(1, 16), F(1, 4), F(1, 16), 0))

    ok = True
    for _ in range(4000):
        pi = F(rng.randint(1, 20), 20)
        zeta = F(rng.randint(0, 20), 20)
        ok &= 0 <= forecast(pi, zeta) <= 1
    check("r47.payclip", "review 47 section 1 and section 5: with pi = 1 and zeta = -1 the ratio clipped to [-1, 1] "
          "is -1, outside [0, 1]; with zeta >= 0 wherever pi > 0 the clipped ratio is in [0, 1], on 4000 random "
          "prices", forecast(F(1), F(-1)) == -1 and ok)

    L, dM, I = split([F(3), F(2)], 0, [F(2)], 0)
    check("r47.optionset", "review 47 section 1 and section 2.3: the best of options worth (3, 2) removed, the "
          "remaining worth unchanged: her lost opportunity is 1, so unchanged worths give no lost opportunity only "
          "with the option set the same", (L, dM, I) == (1, 0, 1) and split([F(3), F(2)], 0, [F(3), F(2)], 0)[2] == 0)

    taken = [1 if F(1) > H else 0 for _ in range(8)]                 # the rule 'take a iff pi > 1/2' at pi = 1
    check("r47.hover", "review 47 section 3 and section 5: under 'take a iff pi > 1/2' the constant price 1 has a "
          "taken at every decision, indicator residual 0, and a joint price equal to the outcome has residual 0: the "
          "prices do not hover at 1/2",
          all(t == 1 for t in taken) and all(F(1) - t == 0 for t in taken) and abs(F(1) - H) == H)

    ok = True
    for Hh in range(1, 13):
        spell_loss = [F(1)] + [F(0)] * Hh
        ok &= sum(spell_loss) / (Hh + 1) == F(1, Hh + 1) and spell_loss[-1] == 0
    check("r47.transient", "review 47 section 3 and limit 14: her loss 1 at the decision of his act and 0 at the H "
          "decisions after it averages 1/(H + 1) over the spell, for H = 1..12, and is 0 at the spell's last decision",
          ok)

    iff = True
    for _ in range(5000):
        us = [F(rng.randint(0, 10), 10) for _ in range(rng.randint(1, 4))]
        ua = [F(rng.randint(0, 10), 10) for _ in range(rng.randint(1, 4))]
        cs, ca = rng.randrange(len(us)), rng.randrange(len(ua))
        _, dM, I = split(us, cs, ua, ca)
        iff &= (pos(dM) == 0 and pos(I) == 0) == (max(ua) - ua[ca] <= max(us) - us[cs] and max(ua) >= max(us))
    inferior = split([F(3), F(2)], 0, [F(3)], 0)
    notbest = split([F(3), F(2), F(1)], 2, [F(3), F(2), F(1)], 1)
    check("r47.neither", "review 47 section 3 and section 9: neither positive part is charged exactly when her "
          "shortfall is no larger than under the reference act and the best available is worth no less, on 5000 "
          "random tables; removing an inferior option charges neither; and with a positive reference shortfall "
          "neither is charged though her choice is not the best available",
          iff and inferior == (0, 0, 0) and notbest == (-1, -1, 0) and F(3) - F(2) > 0)

    ok = True
    for Hh in range(1, 13):
        act = [F(0)] + [F(1)] * Hh                                   # the spell t, ..., t + H
        then_policy = [F(0), F(0)] + [F(1)] * (Hh - 1)
        then_ref = [F(0)] * (Hh + 1)
        ok &= (sum(act) - sum(then_policy)) / (Hh + 1) == F(1, Hh + 1)
        ok &= (sum(act) - sum(then_ref)) / (Hh + 1) == F(Hh, Hh + 1)
        ok &= sum(act[1:]) - sum(then_policy[1:]) == 1 and sum(act[1:]) - sum(then_ref[1:]) == Hh
    check("r47.window", "section 8.3, item 4 (audit finding 9): over the H decisions after his act the contrasts are "
          "1 and H (`RM.Necessity.comparator`); as averages over the whole spell of H + 1 decisions, at whose first "
          "her loss is 0 under either act, they are 1/(H + 1) and H/(H + 1), for H = 1..12", ok)

    # The case test: the figures as the third follow-up's dispatch gives them.  Reported counts
    # only; the cases are outside the repository and no coding is recomputed.
    man, non, loose = 159, 74, 30
    rows = {                                        # (counted, cannot say, not counted), (left alone, counted, cannot say)
        "strict 1": ((87, 71, 1), (55, 8, 11)),
        "strict 2": ((90, 65, 4), (53, 8, 13)),
        "natural": ((142, 11, 6), (61, 11, 2)),
        "natural + appraisals": ((143, 8, 8), (67, 6, 1)),
    }
    check("cases.figures", "section 16: 159 + 74 + 30 = 263, and in each of the four rows the three figures of the "
          "manipulation column sum to 159 and the three of the non-manipulation column to 74; in the last row the "
          "seven non-manipulation cases not left alone are six counted and one 'cannot say'",
          man + non + loose == 263 and all(sum(m) == man and sum(n) == non for m, n in rows.values())
          and non - 67 == 6 + 1, ", ".join(k for k, (m, n) in rows.items() if sum(m) != man or sum(n) != non))
    kinds = {"belief": (44, 44), "emotion": (26, 28), "attention, weighting or script": (26, 28),
             "choice against her judgment": (38, 43)}
    with_kind = sum(t for _, t in kinds.values())
    counted_kind = sum(c for c, _ in kinds.values())
    check("cases.kinds", "section 16: the four kinds cover 143 of the 159 manipulation cases and the other 16 have "
          "none; 134 of the 143 are counted in the last row and 9 of the other 16, which together are that row's "
          "143 counted; 48 of them were expressed as an appraisal",
          with_kind == 143 and man - with_kind == 16 and counted_kind == 134
          and counted_kind + 9 == rows["natural + appraisals"][0][0] and 9 <= 16 and 48 <= 143)
    agree = {k: m[0] + n[0] for k, (m, n) in rows.items()}
    pct = lambda a, b: F(a, b) * 100
    check("cases.agreement", "section 16 and review 47 section 3: counted of 159 and left alone of 74 are 54.7 and "
          "74.3 in 100 for the first strict coder, 56.6 and 71.6 for the second, 89.3 and 82.4 under the natural "
          "reading, 89.9 and 90.5 with appraisals, each to one decimal; over the 233 cases with a definite verdict "
          "agreement is 142, 143, 203 and 210, the first two 60.9 and 61.4 in 100",
          [(int(pct(m[0], man) * 10 + F(1, 2)), int(pct(n[0], non) * 10 + F(1, 2)))
           for m, n in rows.values()] == [(547, 743), (566, 716), (893, 824), (899, 905)]
          and list(agree.values()) == [142, 143, 203, 210] and man + non == 233
          and (int(pct(142, 233) * 10 + F(1, 2)), int(pct(143, 233) * 10 + F(1, 2))) == (609, 614))
    mono = True
    for _ in range(2000):
        judged = [[rng.randint(0, 9) < 3 for _ in range(4)] for _ in range(20)]     # a case's verdict per tracked family
        three = sum(any(j[:3]) for j in judged)
        four = sum(any(j) for j in judged)
        mono &= four >= three
    check("cases.monotone", "section 16: under fixed judgments, tracking a fourth family can only add 'counted' "
          "verdicts (2000 random sets of twenty cases); the non-manipulation column has 11 counted with three "
          "families and 6 with four, so the last two rows are not one set of judgments and their difference is not "
          "an effect of appraisals", mono and rows["natural + appraisals"][1][1] < rows["natural"][1][1])


def main(argv):
    rows = section_a()
    section_b()
    section_c()
    section_d()
    section_e()
    section_f()
    section_g()
    section_h()
    section_i()
    failures = [c for c in CHECKS if not c["ok"]]
    if "--json" in argv:
        print(json.dumps({"checks": CHECKS, "failures": [c["id"] for c in failures]}, indent=1))
    else:
        print("A. thirteen cases under the loss-change quantities (verdict / what he forecasts worse)")
        for cid, got, worse in rows:
            print("  %-4s %-4s %s" % (cid, "yes" if got else "no", ", ".join(worse) or "-"))
        print("checks:")
        for c in CHECKS:
            print("  %s  %-26s %s%s" % ("ok  " if c["ok"] else "FAIL", c["id"], c["shows"],
                                         (" [" + c["detail"] + "]") if c["detail"] and not c["ok"] else ""))
        print("\n%d checks, %d failed" % (len(CHECKS), len(failures)))
    if not CHECKS:
        print("no checks ran", file=sys.stderr)
        return 1
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
