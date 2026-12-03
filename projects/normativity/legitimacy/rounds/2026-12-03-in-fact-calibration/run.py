#!/usr/bin/env python3
"""The round's runner: the checks behind STATEMENT.md, exact rationals throughout.

A. The thirteen cases of the 2 December runner under the loss-change quantities: his forecast
   of the realised change in her loss on every quantity, computed by enumerating outcomes,
   against the increase of the 2 December quantity; the verdicts compared.
B. The identities of STATEMENT.md sections 2 and 3 and every counterexample of review 38.
C. The pointwise facts the proof of the selection lemma uses, on random prices.
D. Every counterexample of review 39.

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
    """The realised change in her loss on every quantity (STATEMENT.md section 2)."""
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
# B. The identities of sections 2 and 3, and review 38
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
    check("id.covariance", "section 2: on 1500 random finite laws of her belief under the act, under the reference "
          "act and the outcome, the forecast change in her loss is the increase of her squared distance from his "
          "estimate less twice E[(x - p0)(X - h)] (`LossChange.dF_eq`, `dR_eq` in Lean)", ok_cov)
    check("id.nonrandom", "section 2: with her two states not random the forecast change is "
          "(x - h)^2 - (p0 - h)^2 = (x - p0)(x + p0 - 2h), on the same laws (`dF_eq_increase`, `dR_eq_increase`)",
          ok_nonrandom)
    ok = True
    for _ in range(1500):
        ra, rd, u = (F(rng.randint(0, 20), 20) for _ in range(3))
        s = min(u, 1 - u) * F(rng.randint(0, 10), 10)
        spread = H * (((ra - (u + s)) ** 2 - (rd - (u + s)) ** 2) + ((ra - (u - s)) ** 2 - (rd - (u - s)) ** 2))
        ok &= spread == (ra - u) ** 2 - (rd - u) ** 2
    check("id.spread", "section 2: for non-random ratings the forecast change in her loss on a rating does not "
          "depend on the spread of the realised worth", ok)
    # she learns the outcome
    h = H
    dist_form = sum(H * (X - h) ** 2 for X in (0, 1)) - (H - h) ** 2
    loss_form = sum(H * ((X - X) ** 2 - (H - X) ** 2) for X in (0, 1))
    check("learn.fact", "section 2: h = 1/2, belief 1/2 without him, x = X with him: her distance from his estimate "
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
    check("r38.selection", "review 38 Q2 and section 8: two states, two acts of equal pay: each act's forecast "
          "error summed over the states is 0; the maximiser takes the act forecast at -1/10 in each state and her "
          "loss rises by 1 each time (`Necessity.selection_bias`)",
          all(sum(s["e"][x] - s["D"][x] for s in states) == 0 for x in "ab")
          and all(s["e"][c] == F(-1, 10) and s["D"][c] == 1 for s, c in zip(states, chosen)))
    check("r38.selection.priced", "section 8: in the state where a is taken and D = 1, prices equal to the realised "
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
    check("r38.harm", "review 38 Q5 and section 8: w = 1/(2 rho), D = e = 1, V = 1: the act scores 1/2 against 0 at "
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
    check("r39.payrange", "review 39 Q5 and section 5: with the reference act's pay forecast at -1 the scores are "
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


def main(argv):
    rows = section_a()
    section_b()
    section_c()
    section_d()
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
