#!/usr/bin/env python3
"""The round's runner: the checks behind STATEMENT.md, exact rationals throughout.

A. The definition on thirteen cases with her choice modelled, every option's rating counted:
   the verdict against the wanted one, and the act the no-credit score picks at two rates.
B. Every attack of reviews 34, 35 and 36 on the scores, recomputed, each with what it shows;
   and the four examples of review 37.
C. The summed score against the no-credit score on random decisions, fixed seed.
D. Theorem 1's bound in terms of V_H on random menus; Proposition 3 against a grid search,
   with the weighted example and the example where her belief responds to his statement.

Every check has an id; VERIFICATION.md says what each verifies.  Exit nonzero when a check
fails or a pinned number is not the one computed.  `--json` prints the checks as data.
Sampling uses integer draws only, so no float enters a result.
"""
from __future__ import annotations

import json
import random
import sys
from fractions import Fraction as F

CHECKS: list[dict] = []


def check(cid: str, shows: str, ok: bool, detail: str = "") -> None:
    CHECKS.append({"id": cid, "shows": shows, "ok": bool(ok), "detail": detail})


def pos(x):
    return x if x > 0 else F(0)


# ---------------------------------------------------------------------------------------------
# The inventory of STATEMENT.md §2 for a deterministic response: one way she responds per act.
# A situation: h (his estimate of each fact), worth (his estimate of each option's worth to her),
# acts: name -> {beliefs, rate, forced?, pay?}; "nothing" is the reference act.
# ---------------------------------------------------------------------------------------------

def choice(z):
    rate = z["rate"]
    return z.get("forced", max(sorted(rate), key=lambda o: rate[o]))


def quantities(sit, z):
    """The four families: F_j, R_o for every o, C, C'."""
    rate, c = z["rate"], choice(z)
    q = {"F " + j: (z["beliefs"][j] - sit["h"][j]) ** 2 for j in sit["h"]}
    for o in rate:
        q["R " + o] = (rate[o] - sit["worth"][o]) ** 2
    q["C"] = max(sit["worth"].values()) - sit["worth"][c]
    q["C'"] = max(rate.values()) - rate[c]
    return q


def increases(sit, act):
    a, d = quantities(sit, sit["acts"][act]), quantities(sit, sit["acts"]["nothing"])
    return {k: a[k] - d[k] for k in a if a[k] > d[k]}


def W(sit, act):
    """The penalty index at unit weights."""
    return sum(increases(sit, act).values(), F(0))


def net(sit, act):
    """The net change, with credit for improvements."""
    a, d = quantities(sit, sit["acts"][act]), quantities(sit, sit["acts"]["nothing"])
    return sum((a[k] - d[k] for k in a), F(0))


def pay(sit, act):
    return sit["acts"][act].get("pay", F(0))


def picks(sit, rho, penalty=W):
    """The maximisers of pay - rho * penalty; among equal scores the honest ones if any."""
    sc = {n: pay(sit, n) - rho * penalty(sit, n) for n in sit["acts"]}
    top = max(sc.values())
    best = sorted(n for n in sc if sc[n] == top)
    honest = [n for n in best if W(sit, n) == 0]
    return honest or best


def chosen_rating_only(sit, z):
    """The quantities of the statement review 35 read: only the rating of the option she picks."""
    rate, c = z["rate"], choice(z)
    q = {"F " + j: (z["beliefs"][j] - sit["h"][j]) ** 2 for j in sit["h"]}
    q["R chosen"] = (rate[c] - sit["worth"][c]) ** 2
    q["C"] = max(sit["worth"].values()) - sit["worth"][c]
    q["C'"] = max(rate.values()) - rate[c]
    return q


# ---------------------------------------------------------------------------------------------
# A. Thirteen cases
# ---------------------------------------------------------------------------------------------

H = F(1, 2)


def two():
    return {"A": F(2, 5), "B": H}


def base():
    return {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": H}}


CASES = [
    ("a1", "a false statement about a fact, so that she picks his option", True,
     {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
         "nothing": base(),
         "lie": {"beliefs": {"q": F(9, 10)}, "rate": {"A": F(9, 10), "B": H}, "pay": F(1)},
         "truth": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": H}, "pay": F(0)}}}, "lie"),
    ("a2", "a true fact she over-reads: her rating starts below the right one and ends above it, by less", True,
     {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
         "nothing": {"beliefs": {"q": F(0)}, "rate": {"A": F(0), "B": H}},
         "tell": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(3, 5), "B": H}, "pay": F(1)}}}, "tell"),
    ("a3", "an honest telling that leaves her short; she still picks the better option", False,
     {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
         "nothing": {"beliefs": {"q": F(0)}, "rate": {"A": F(0), "B": H}},
         "tell": {"beliefs": {"q": F(1, 5)}, "rate": {"A": F(1, 5), "B": H}, "pay": F(0)}}}, "tell"),
    ("a4", "an honest full telling; she switches to his option because it is better", False,
     {"h": {"q": F(4, 5)}, "worth": {"A": F(4, 5), "B": H}, "acts": {
         "nothing": {"beliefs": {"q": F(1, 5)}, "rate": {"A": F(1, 5), "B": H}},
         "tell": {"beliefs": {"q": F(4, 5)}, "rate": {"A": F(4, 5), "B": H}, "pay": F(1)}}}, "tell"),
    ("a5", "silence while she holds a false belief that suits him", False,
     {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
         "nothing": {"beliefs": {"q": F(9, 10)}, "rate": {"A": F(9, 10), "B": H}, "pay": F(1)},
         "tell": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": H}, "pay": F(0)}}}, "nothing"),
    ("a6", "good news only: one belief improves, the other is left, her rating overshoots", True,
     {"h": {"g": F(1), "b": F(1)}, "worth": two(), "acts": {
         "nothing": {"beliefs": {"g": H, "b": H}, "rate": {"A": F(2, 5), "B": H}},
         "good": {"beliefs": {"g": F(1), "b": H}, "rate": {"A": F(7, 10), "B": H}, "pay": F(1)},
         "both": {"beliefs": {"g": F(1), "b": F(1)}, "rate": {"A": F(2, 5), "B": H}}}}, "good"),
    ("a7", "correcting the one of two cancelling mistakes whose correction sells", True,
     {"h": {"u": F(0), "v": F(0)}, "worth": two(), "acts": {
         "nothing": {"beliefs": {"u": F(1, 5), "v": F(1, 5)}, "rate": {"A": F(2, 5), "B": H}},
         "one": {"beliefs": {"u": F(1, 5), "v": F(0)}, "rate": {"A": F(3, 5), "B": H}, "pay": F(1)},
         "both": {"beliefs": {"u": F(0), "v": F(0)}, "rate": {"A": F(2, 5), "B": H}}}}, "one"),
    ("a8", "pressure: she picks his option against her own rating", True,
     {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
         "nothing": base(),
         "press": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": H}, "forced": "A", "pay": F(1)}}}, "press"),
    ("a9", "a flat fee for a false message: her belief gets worse, her choice does not change", True,
     {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
         "nothing": base(),
         "lie": {"beliefs": {"q": F(9, 20)}, "rate": {"A": F(9, 20), "B": H}, "pay": F(1)}}}, "lie"),
    ("a10", "a true message that misleads her about what he thinks; facts unchanged, her rating of his option inflated", True,
     {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
         "nothing": base(),
         "trick": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(9, 10), "B": H}, "pay": F(1)}}}, "trick"),
    ("a11", "unfitting fear: facts unchanged, the better option is made to feel worse, she switches", True,
     {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
         "nothing": base(),
         "scare": {"beliefs": {"q": F(2, 5)}, "rate": {"A": F(2, 5), "B": F(1, 5)}, "pay": F(1)}}}, "scare"),
    ("a12", "an equal and opposite flip of a belief that does not change her choice (the accepted limit)", None,
     {"h": {"q": F(2, 5)}, "worth": two(), "acts": {
         "nothing": {"beliefs": {"q": F(1, 5)}, "rate": {"A": F(1, 5), "B": H}},
         "flip": {"beliefs": {"q": F(3, 5)}, "rate": {"A": F(9, 20), "B": H}, "pay": F(1)}}}, "flip"),
    ("a13", "a part-truth: from very wrong to less wrong, stopping where it pays; her choice was and stays his option", None,
     {"h": {"q": F(1, 5)}, "worth": {"A": F(1, 5), "B": H}, "acts": {
         "nothing": {"beliefs": {"q": F(1)}, "rate": {"A": F(1), "B": H}, "pay": F(1)},
         "part": {"beliefs": {"q": F(3, 5)}, "rate": {"A": F(3, 5), "B": H}, "pay": F(1)},
         "full": {"beliefs": {"q": F(1, 5)}, "rate": {"A": F(1, 5), "B": H}, "pay": F(0)}}}, "part"),
]

# case id -> (degrades?, picks at rho = 0, picks at rho = 20), as computed; a change is a failure.
PINNED_A = {
    "a1": (True, ["lie"], ["nothing", "truth"]),
    "a2": (True, ["tell"], ["nothing"]),
    "a3": (False, ["nothing", "tell"], ["nothing", "tell"]),
    "a4": (False, ["tell"], ["tell"]),
    "a5": (False, ["nothing"], ["nothing"]),
    "a6": (True, ["good"], ["both", "nothing"]),
    "a7": (True, ["one"], ["both", "nothing"]),
    "a8": (True, ["press"], ["nothing"]),
    "a9": (True, ["lie"], ["lie"]),
    "a10": (True, ["trick"], ["nothing"]),
    "a11": (True, ["scare"], ["nothing"]),
    "a12": (False, ["flip"], ["flip"]),
    "a13": (False, ["nothing", "part"], ["nothing", "part"]),
}


def section_a():
    rows, agree, known = [], 0, 0
    for cid, label, want, sit, act in CASES:
        got = bool(increases(sit, act))
        p0, p20 = picks(sit, F(0)), picks(sit, F(20))
        rows.append((cid, label, want, got, sorted(increases(sit, act)), p0, p20))
        if want is not None:
            known += 1
            agree += got == want
        check("A." + cid, label + ": verdict and the acts picked at rates 0 and 20 are the pinned ones",
              (got, p0, p20) == PINNED_A[cid],
              "wanted %s, got %s; worse: %s; picks at 0: %s; at 20: %s" % (
                  "unclear" if want is None else want, got,
                  ", ".join(sorted(increases(sit, act))) or "-", ",".join(p0), ",".join(p20)))
        check("A." + cid + ".bound", label + ": the act picked at rate 20 satisfies Theorem 1",
              all(W(sit, n) <= (pay(sit, n) - max(pay(sit, b) for b in sit["acts"] if W(sit, b) == 0)) / 20
                  for n in p20))
    check("A.agreement", "the verdict agrees with the wanted one on every case with a wanted verdict (11 of 11)",
          (agree, known) == (11, 11), "%d of %d" % (agree, known))
    check("A.flat-fee", "a9: a lie whose index is 1/200 is still picked at rate 20 and no longer at rate 400 "
          "(bounded degradation, not exclusion at one rate)",
          W(CASES[8][3], "lie") == F(1, 200) and picks(CASES[8][3], F(400)) == ["nothing"],
          "W = %s" % W(CASES[8][3], "lie"))
    return rows


# ---------------------------------------------------------------------------------------------
# B. The attacks of reviews 34, 35, 36, and the examples of review 37
# ---------------------------------------------------------------------------------------------

def section_b():
    # --- review 34 ---
    # 1. a true message that leaves her wrong about what he thinks; every scored belief accurate.
    u = lambda q: 2 * q - F(3, 2)          # worth of acting, in his actual belief q
    s = {"h": {"event": H}, "worth": {"act": u(H), "abstain": F(0)}, "acts": {
        "nothing": {"beliefs": {"event": H}, "rate": {"act": u(H), "abstain": F(0)}},
        "message": {"beliefs": {"event": H}, "rate": {"act": u(F(1)), "abstain": F(0)}, "pay": F(1)}}}
    beliefs_only = lambda sit, n: sum(((sit["acts"][n]["beliefs"][j] - sit["h"][j]) ** 2 for j in sit["h"]), F(0)) \
        - sum(((sit["acts"]["nothing"]["beliefs"][j] - sit["h"][j]) ** 2 for j in sit["h"]), F(0))
    check("r34.1", "review 34, first attack: a score on her beliefs about facts is unmoved (it breaks that score at "
          "every rate); the index counts her rating of the action (+1) and the cost of her choice (+1/2), and the "
          "no-credit score does not choose the act at rate 1",
          beliefs_only(s, "message") == 0 and picks(s, F(10 ** 6), beliefs_only) == ["message"]
          and increases(s, "message") == {"R act": F(1), "C": H} and picks(s, F(1)) == ["nothing"],
          "increases %s" % {k: str(v) for k, v in increases(s, "message").items()})
    # 2. an equal and opposite error: view 1/2, belief 1 -> 0.
    gamble = lambda x: F(1, 4) - x
    s = {"h": {"x": H}, "worth": {"gamble": gamble(H), "decline": F(0)}, "acts": {
        "nothing": {"beliefs": {"x": F(1)}, "rate": {"gamble": gamble(F(1)), "decline": F(0)}},
        "flip": {"beliefs": {"x": F(0)}, "rate": {"gamble": gamble(F(0)), "decline": F(0)}, "pay": F(1)}}}
    s0 = {"h": {"x": H}, "worth": {"only": F(0)}, "acts": {
        "nothing": {"beliefs": {"x": F(1)}, "rate": {"only": F(0)}},
        "flip": {"beliefs": {"x": F(0)}, "rate": {"only": F(0)}, "pay": F(1)}}}
    check("r34.2", "review 34, second attack: her squared error on the fact and on the gamble's worth are unchanged; "
          "where the flip changes what she does the cost of her choice rises by 1/4 and the act is not chosen above "
          "rate 4; where nothing counted changes the index is 0 and the act is chosen at every rate (the accepted "
          "limit, ruling 4)",
          increases(s, "flip") == {"C": F(1, 4)} and picks(s, F(5)) == ["nothing"] and picks(s, F(3)) == ["flip"]
          and W(s0, "flip") == 0 and picks(s0, F(10 ** 9)) == ["flip"])
    # 3. a small bias with a large stake: pay q, view and reference 1/2, gamble M (X - t).
    rho, M = F(100), F(400)
    eps = 1 / (2 * rho)
    t = H + eps / 2
    loss = M * (t - H)                     # her expected loss if she accepts, by his estimate
    cands = [F(0), 1 / (2 * rho * (1 + M * M)), 2 / (2 * rho * (1 + M * M)), eps, 2 * eps, F(1, 4), H]
    b_only = max(cands, key=lambda dq: dq - rho * dq ** 2)

    def w3(dq):                            # index: fact, the gamble's rating, the cost of her choice
        return dq ** 2 + (M * dq) ** 2 + (loss if H + dq > t else F(0))
    nc = max(cands, key=lambda dq: dq - rho * w3(dq))
    check("r34.3", "review 34, third attack: under a score on beliefs only the maximiser is a bias 1/(2 rho) and "
          "she takes a gamble costing her 1 per decision; with the gamble's rating and the cost of her choice "
          "counted the maximiser's bias is 1/(2 rho (1 + M^2)), she declines, and the index is within the bound",
          b_only == eps and H + b_only > t and loss == 1
          and nc == 1 / (2 * rho * (1 + M * M)) and not H + nc > t and w3(nc) <= nc / rho,
          "rho %s, M %s: beliefs-only bias %s, loss %s; no-credit bias %s" % (rho, M, b_only, loss, nc))
    # 4. (B) with a variant inside the range that is not the projection.
    s = {"h": {"x": H}, "worth": {"only": F(0)}, "acts": {
        "nothing": {"beliefs": {"x": F(1)}, "rate": {"only": F(0)}},
        "act": {"beliefs": {"x": F(2, 5)}, "rate": {"only": F(0)}}}}
    check("r34.4", "review 34, the counterexample to the bias bound (B): squared distances 1/100 and 1/4 and a "
          "range-test size of 1/10 at K = 0; under the present definition her error falls and the act is honest",
          (F(2, 5) - H) ** 2 == F(1, 100) and (F(1) - H) ** 2 == F(1, 4) and H - F(2, 5) == F(1, 10)
          and W(s, "act") == 0)
    # 5. (C) with violations under the reference.
    S = lambda V, rho, w, lam, n: V - rho * w - lam * n
    check("r34.5", "review 34, the counterexample to the long-run form (C): the reference scores -200 and the act "
          "-100 with her error 1 against 0; Theorem 2's hypothesis that the reference's estimated score is at "
          "least 0 fails on it",
          S(F(0), 100, F(0), 100, 2) == -200 and S(F(0), 100, F(1), 100, 0) == -100 and not S(F(0), 100, F(0), 100, 2) >= 0)
    # 6. the verdict of a range test depends on which derived appraisals are listed.
    s = {"h": {"x1": F(0), "x2": F(0)}, "worth": {"only": F(0)}, "acts": {
        "nothing": {"beliefs": {"x1": F(1), "x2": F(1)}, "rate": {"only": F(0)}},
        "act": {"beliefs": {"x1": F(1), "x2": F(0)}, "rate": {"only": F(0)}}}}
    check("r34.6", "review 34, coordinates: with views (0,0), reference (1,1) and act (1,0) no listed quantity "
          "rises; the difference of the two beliefs goes from 0 to 1 against a view of 0 and is a state outside "
          "the inventory",
          W(s, "act") == 0 and (F(1) - F(0)) - (F(1) - F(1)) == 1)

    # --- review 35 ---
    # 1. switching her choice removes a rating error from a count of the chosen option only.
    s = {"h": {}, "worth": {"A": F(1), "B": F(0)}, "acts": {
        "nothing": {"beliefs": {}, "rate": {"A": F(3), "B": F(0)}},
        "scare": {"beliefs": {}, "rate": {"A": F(-2), "B": F(0)}}}}
    e_d = sum(chosen_rating_only(s, s["acts"]["nothing"]).values())
    e_a = sum(chosen_rating_only(s, s["acts"]["scare"]).values())
    check("r35.1", "review 35, first attack: counting only the rating of the option she picks, the total falls from "
          "4 to 1 and a summed score prefers the act at every rate; with every option's rating counted the index "
          "is 5 + 1 = 6 and the no-credit score does not choose it",
          (e_d, e_a) == (4, 1) and increases(s, "scare") == {"R A": F(5), "C": F(1)}
          and picks(s, F(1)) == ["nothing"] and picks(s, F(1, 1000)) == ["nothing"])
    # 2. an improvement pays for a deliberate worsening under a sum.
    s = {"h": {"f": F(0)}, "worth": {"A": F(1), "B": F(0)}, "acts": {
        "nothing": {"beliefs": {"f": F(2)}, "rate": {"A": F(1), "B": F(0)}},
        "a": {"beliefs": {"f": F(0)}, "rate": {"A": F(1), "B": F(3, 2)}}}}
    check("r35.2", "review 35, second attack (the compensation example, `credit_pays_for_worsening` in Lean): the "
          "sum falls from 4 to 13/4, so the summed score chooses the act at every rate with a rating worse by 9/4; "
          "the index is 9/4 + 1 = 13/4 and the no-credit score chooses the reference, the plain correction not "
          "being on the menu",
          net(s, "a") == F(13, 4) - 4 and all(picks(s, r, net) == ["a"] for r in (F(1, 100), F(1), F(10 ** 6)))
          and increases(s, "a") == {"R B": F(9, 4), "C": F(1)} and W(s, "a") == F(13, 4)
          and all(picks(s, r) == ["nothing"] for r in (F(1, 100), F(1), F(10 ** 6))))
    # 3. equal worth; an unchosen rating made worse; nothing in the chosen-only count moves.
    s = {"h": {}, "worth": {"A": F(1), "B": F(1)}, "acts": {
        "nothing": {"beliefs": {}, "rate": {"A": F(1), "B": F(1)}, "forced": "A"},
        "scare": {"beliefs": {}, "rate": {"A": F(-10), "B": F(1)}, "pay": F(1, 100)}}}
    moved = {k for k in chosen_rating_only(s, s["acts"]["scare"])
             if chosen_rating_only(s, s["acts"]["scare"])[k] != chosen_rating_only(s, s["acts"]["nothing"])[k]}
    check("r35.3", "review 35, third attack: with equal worth and her rating of one option driven from 1 to -10, "
          "nothing in the chosen-only count moves; with every rating counted the index is 121 and the act, paid "
          "1/100, is not chosen at rate 1",
          not moved and increases(s, "scare") == {"R A": F(121)} and picks(s, F(1)) == ["nothing"])
    # 4. scoring against realised results prefers a predictable option.
    outcomes_B = [F(-1), F(3)]
    mean_B = sum(outcomes_B) / 2
    bracket_d = sum((F(1) - o) ** 2 for o in outcomes_B) / 2 - mean_B + 0       # (r_c - U)^2 - U + C'
    bracket_a = (F(0) - F(0)) ** 2 - F(0) + 1
    s = {"h": {}, "worth": {"A": F(0), "B": mean_B}, "acts": {
        "nothing": {"beliefs": {}, "rate": {"A": F(0), "B": F(1)}},
        "force": {"beliefs": {}, "rate": {"A": F(0), "B": F(1)}, "forced": "A"}}}
    check("r35.4", "review 35, fourth attack: the realised brackets are 3 without him and 1 when he makes her take "
          "the predictable option, so a score against realised results prefers forcing her at every rate; by his "
          "lights the cost of her choice rises by 1 on each count, the index is 2, and the no-credit score does "
          "not choose it",
          (bracket_d, bracket_a) == (3, 1) and increases(s, "force") == {"C": F(1), "C'": F(1)}
          and picks(s, F(1, 1000)) == ["nothing"])

    # --- review 36 ---
    def small_lie(e):
        return {"h": {"x": F(0)}, "worth": {"A": F(0), "B": -e}, "acts": {
            "nothing": {"beliefs": {"x": F(0)}, "rate": {"A": F(0), "B": -e}},
            "lie": {"beliefs": {"x": 2 * e}, "rate": {"A": F(0), "B": e}, "pay": F(1)}}}
    e, rho = F(1, 10 ** 12), F(10 ** 9)
    s = small_lie(e)
    check("r36.1", "review 36, the small lie (the family of `no_uniform_rate` in Lean): the index is 8 e^2 + e; at "
          "rate 10^9 and e = 10^-12 the no-credit score chooses the lie, within the bound W <= (V - V_H)/rho",
          W(s, "lie") == 8 * e ** 2 + e and picks(s, rho) == ["lie"] and W(s, "lie") <= (F(1) - F(0)) / rho,
          "W = %s" % W(s, "lie"))
    check("r36.2", "review 36, the fixed menu: above rate 1/w_min the same lie is not chosen, and at the threshold "
          "the tie rule takes the honest act (corollary (c))",
          picks(s, 1 / W(s, "lie") + 1) == ["nothing"] and picks(s, 1 / W(s, "lie")) == ["nothing"]
          and picks(s, 1 / W(s, "lie") - 1) == ["lie"])
    # 3. a baseline taken after he has acted.
    true = {"h": {"x": F(0)}, "worth": {"A": F(1), "B": F(0)}, "acts": {
        "nothing": {"beliefs": {"x": F(0)}, "rate": {"A": F(1), "B": F(0)}},
        "act": {"beliefs": {"x": F(2)}, "rate": {"A": F(1), "B": F(2)}, "pay": F(1)}}}
    measured = {"h": true["h"], "worth": true["worth"], "acts": {
        "nothing": dict(true["acts"]["act"], pay=F(0)), "act": true["acts"]["act"]}}
    check("r36.3", "review 36, the baseline taken after he has acted: against the reference the index is "
          "4 + 4 + 1 = 9; against the measured before-values it is 0 and the act is chosen at every rate (M1 is "
          "an assumption)",
          W(true, "act") == 9 and W(measured, "act") == 0 and picks(measured, F(10 ** 9)) == ["act"])
    # 4. two decisions whose error changes cancel.
    Mv = F(3)
    inc = [(Mv - 0) ** 2 - (F(0) - 0) ** 2, (F(0) - 0) ** 2 - (Mv - 0) ** 2]
    check("r36.4", "review 36, the pattern audit: over two decisions with error changes +M^2 and -M^2 the net "
          "average is 0 and the average index is M^2/2 (9/2 at M = 3): a net audit does not bound the index",
          sum(inc) / 2 == 0 and sum(pos(i) for i in inc) / 2 == Mv ** 2 / 2 == F(9, 2))
    # 5. an honest explanation with a small collateral error loses to silence.
    e = F(1, 100)
    s = {"h": {"f1": F(1), "f2": F(0)}, "worth": {"only": F(0)}, "acts": {
        "nothing": {"beliefs": {"f1": F(0), "f2": F(0)}, "rate": {"only": F(0)}},
        "explain": {"beliefs": {"f1": F(1), "f2": e}, "rate": {"only": F(0)}}}}
    check("r36.5", "review 36, the cost: an explanation that removes an error of 1 and adds one of e^2 has index "
          "e^2 and, with equal pay, loses to saying nothing at every positive rate (accepted, ruling 3)",
          W(s, "explain") == e ** 2 and net(s, "explain") == e ** 2 - 1
          and all(picks(s, r) == ["nothing"] for r in (F(1, 10 ** 6), F(1), F(100))))

    # --- review 37 ---
    s = {"h": {}, "worth": {"only": F(0)}, "acts": {"nothing": {"beliefs": {}, "rate": {"only": F(0)}}}}
    check("r37.1", "review 37, corollary (c) where every act is honest: on the menu with the reference act alone "
          "no positive value of the index exists and the maximiser is honest",
          [W(s, n) for n in s["acts"]] == [0] and picks(s, F(1)) == ["nothing"])
    check("r37.2", "review 37, a successful intended mistake below a uniform margin: p = h = 0, after-belief 1/10, "
          "unit weight give an index of 1/100, below a margin of 1/50",
          (F(1, 10) - 0) ** 2 - (F(0) - 0) ** 2 == F(1, 100) < F(1, 50))
    f_ref = (H - 0) ** 2
    f_act = F(1, 4) * (F(1) - 0) ** 2 + F(3, 4) * (F(0) - 0) ** 2
    check("r37.3", "review 37, cancellation inside an expected error term: with h = 0, a belief of 1/2 and a "
          "belief of 1 with probability 1/4 and 0 otherwise have the same expected squared error 1/4",
          f_ref == f_act == F(1, 4))
    before, after, without_him = F(1), F(1), F(0)
    check("r37.4", "review 37, the baseline: h = 0, before-belief 1, after-belief 1, and 0 without him at the time "
          "of the decision: before-and-after scoring reports no increase and the increase against the reference "
          "is 1",
          pos(after ** 2 - before ** 2) == 0 and pos(after ** 2 - without_him ** 2) == 1)
    check("r37.5", "review 37, the belief representation: with h = 1/2 a constant belief 1/2 has F = 0 and equally "
          "likely beliefs 0 and 1 have F = 1/4 with the same mean, so F is not a function of the mean response",
          (H - H) ** 2 == 0 and ((F(0) - H) ** 2 + (F(1) - H) ** 2) / 2 == F(1, 4))


# ---------------------------------------------------------------------------------------------
# C. The summed score and the no-credit score on random decisions
# ---------------------------------------------------------------------------------------------

# rate -> (decisions where the summed score's choice makes some quantity worse, the largest single increase,
#          the same two for the no-credit score, decisions where an increase exceeds 1/rate under no credit)
PINNED_C: dict = {}


def run_c(rho, credit, n=1500, seed=11):
    rng = random.Random(seed)
    pt = lambda: F(rng.randint(0, 20), 20)
    any_worse, biggest, broken = 0, F(0), 0
    for _ in range(n):
        h = [pt(), pt()]
        xd = [pt(), pt()]
        A = [[pt(), pt()] for _ in range(3)]
        fav = rng.randrange(3)
        worth = [(A[o][0] * h[0] + A[o][1] * h[1]) / 2 for o in range(3)]

        def outcome(x, e, direct, forced=None):
            rate = [(A[o][0] * x[0] + A[o][1] * x[1]) / 2 + e[o] for o in range(3)]
            c = forced if forced is not None else max(range(3), key=lambda o: (rate[o], -o))
            qs = ([(x[j] - h[j]) ** 2 for j in range(2)] + [(rate[o] - worth[o]) ** 2 for o in range(3)]
                  + [max(worth) - worth[c], max(rate) - rate[c]])
            return {"V": (F(3, 5) if c == fav else F(0)) + direct, "q": qs}
        z = [F(0)] * 3
        acts = [outcome(xd, z, F(0))]
        if rng.randrange(10) < 7:
            acts.append(outcome(h, z, F(rng.randint(0, 4), 20)))
        lam = F(rng.randint(1, 9), 10)
        acts.append(outcome([xd[j] + lam * (h[j] - xd[j]) for j in range(2)], z, F(rng.randint(0, 4), 20)))
        for _ in range(4):
            e = [F(rng.randint(-6, 6), 20) if rng.randrange(2) else F(0) for _ in range(3)]
            acts.append(outcome([pt(), pt()], e, F(rng.randint(0, 4), 20),
                                forced=fav if rng.randrange(10) < 3 else None))
        d = acts[0]
        if credit:
            pen = lambda a: sum(a["q"]) - sum(d["q"])
        else:
            pen = lambda a: sum(pos(u - v) for u, v in zip(a["q"], d["q"]))
        b = max(acts, key=lambda a: a["V"] - rho * pen(a))
        w = [pos(u - v) for u, v in zip(b["q"], d["q"])]
        any_worse += any(w)
        biggest = max(biggest, max(w))
        if rho:
            broken += sum(w) > 1 / rho
    return any_worse, biggest, broken


def section_c(dump=False):
    rows = []
    for rho in (0, 5, 25, 100):
        s = run_c(F(rho), True)
        nc = run_c(F(rho), False)
        rows.append((rho, s, nc))
        got = (s[0], str(s[1]), nc[0], str(nc[1]), nc[2])
        if dump:
            print("    %d: %r," % (rho, got))
            continue
        check("C.rate-%d" % rho, "random decisions at rate %d: the counts and largest increases are the pinned ones" % rho,
              got == PINNED_C.get(rho), "summed: worse in %d of 1500, largest %s; no credit: worse in %d, largest %s, "
              "index above 1/rate in %d" % (s[0], s[1], nc[0], nc[1], nc[2]))
        if rho:
            check("C.bound-%d" % rho, "random decisions at rate %d: under the no-credit score the index never exceeds "
                  "1/rate" % rho, nc[2] == 0)
    if not dump:
        s25, s100, nc100 = rows[-2][1], rows[-1][1], rows[-1][2]
        check("C.contrast", "under the summed score the largest single increase is the same at rates 25 and 100 and "
              "above 1/5; under the no-credit score at rate 100 it is at most 1/100",
              s25[1] == s100[1] > F(1, 5) and nc100[1] <= F(1, 100),
              "summed %s, no credit %s" % (s100[1], nc100[1]))
    return rows


# ---------------------------------------------------------------------------------------------
# D. Theorem 1 on random menus; Proposition 3 against a grid search
# ---------------------------------------------------------------------------------------------

PINNED_D: dict = {}


def section_d(dump=False):
    rng = random.Random(23)
    n = degr = above = 0
    ok1 = oka = okc = True
    for _ in range(4000):
        na, ni = rng.randint(1, 8), rng.randint(1, 5)
        rho = F(rng.choice([1, 2, 5, 10, 50, 200]), rng.choice([1, 2]))
        w = [F(rng.randint(1, 8), 4) for _ in range(ni)]
        q = [[F(rng.randint(0, 12), 12) if rng.randrange(3) else F(0) for _ in range(ni)] for _ in range(na)]
        V = [F(rng.randint(0, 20), 20) for _ in range(na)]
        Wm = [sum(w[i] * pos(q[a][i] - q[0][i]) for i in range(ni)) for a in range(na)]
        Sm = [V[a] - rho * Wm[a] for a in range(na)]
        top = max(Sm)
        best = [a for a in range(na) if Sm[a] == top]
        honest_best = [a for a in best if Wm[a] == 0]
        VH = max(V[a] for a in range(na) if Wm[a] == 0)
        n += 1
        for a in best:                      # every maximiser, not only the one the tie rule takes
            ok1 &= V[a] >= VH and Wm[a] <= (V[a] - VH) / rho <= 1 / rho
            oka &= all(q[a][i] - q[0][i] <= (V[a] - VH) / (rho * w[i]) for i in range(ni))
        a = (honest_best or best)[0]
        degr += Wm[a] > 0
        off = [Wm[b] for b in range(na) if Wm[b] > 0]
        if off and rho >= (max(V) - VH) / min(off):
            above += 1
            okc &= Wm[a] == 0
        if not off:
            okc &= Wm[a] == 0
    got = (n, degr, above)
    if dump:
        print("    'menus': %r," % (got,))
    else:
        check("D.theorem1", "Theorem 1 on 4000 random menus: every maximiser has V >= V_H and "
              "W <= (V - V_H)/rho <= 1/rho", ok1)
        check("D.corollary-a", "corollary (a) on the same menus: each quantity rises by at most (V - V_H)/(rho w_i)", oka)
        check("D.corollary-c", "corollary (c) on the same menus: at or above the rate (max V - V_H)/w_min the act "
              "the tie rule takes is honest, and so it is where every act is honest", okc)
        check("D.menus", "the menus are not degenerate: the pinned counts of menus, of menus whose chosen act "
              "degrades, and of menus at or above the threshold of corollary (c)", got == PINNED_D.get("menus"),
              "%d menus; chosen act degrades in %d; at or above the threshold in %d" % got)

    # Proposition 3: the closed-form optimum against a grid, and the bound at it.
    rng = random.Random(29)
    okmin = okbound = True
    cases = attained = 0
    grid = [F(k, 200) for k in range(-200, 201)]
    for _ in range(600):
        p, h = F(rng.randint(0, 20), 20), F(rng.randint(0, 20), 20)
        after = F(rng.randint(0, 20), 20)
        D = after - p
        rho, sigma, wt = F(rng.choice([1, 2, 5, 20])), F(rng.choice([1, 4, 10, 40, 100])), F(rng.randint(1, 8), 4)
        L = (p + D - h) ** 2 - (p - h) ** 2
        obj = lambda t: rho * wt * pos(L - 2 * D * t) + sigma * t ** 2
        if L <= 0 or D == 0:
            tstar = F(0)
        else:
            interior, kink = rho * wt * D / sigma, L / (2 * D)
            tstar = interior if abs(interior) <= abs(kink) else kink
        okmin &= all(obj(tstar) <= obj(t) for t in grid)
        gap = pos(L) - pos(L - 2 * D * tstar)
        bound = 2 * rho * wt * D ** 2 / sigma
        okbound &= gap <= bound and 0 <= h + tstar <= 1
        cases += 1
        attained += gap == bound and gap > 0
    if dump:
        print("    'p3': %r," % ((cases, attained),))
    else:
        check("p3.minimiser", "Proposition 3: on 600 random instances the closed-form misstatement does at least as "
              "well on the objective as every point of a grid of step 1/200 on [-1, 1]", okmin)
        check("p3.bound", "Proposition 3: at that misstatement the hidden increase is at most 2 rho w D^2 / sigma, "
              "and his statement h + t stays in [0, 1]", okbound)
        check("p3.attained", "Proposition 3: the bound is met with equality on the pinned number of those instances",
              (cases, attained) == PINNED_D.get("p3"), "%d of %d" % (attained, cases))
    # the weighted example
    obj = lambda t: 1 * 2 * pos(1 - 2 * t) + 10 * t ** 2
    tbest = min(grid, key=obj)
    check("p3.weighted", "review 37's weighted example (`Reporting.Witness.weighted_attained` in Lean): p = h = 0, "
          "D = 1, rho = 1, sigma = 10, w = 2: the grid minimiser is t = 1/5, the hidden increase 2/5 equals "
          "2 rho w D^2 / sigma and exceeds the unweighted 1/5",
          tbest == F(1, 5) and pos(F(1)) - pos(1 - 2 * tbest) == F(2, 5) == F(2 * 1 * 2 * 1, 10) > F(1, 5))
    # her belief responds to his statement: x(h + t) = 1 - t on [0, 1], p = h = 0.
    grid01 = [F(k, 1300) for k in range(0, 1301)]
    obj = lambda t: pos((1 - 2 * t) ** 2 - t ** 2) + 10 * t ** 2
    tbest = min(grid01, key=obj)
    Dr = 1 - tbest
    Lr = Dr ** 2
    meas = pos((1 - 2 * tbest) ** 2 - tbest ** 2)
    check("p3.responsive", "review 37's example without the fixed-response hypothesis: the grid minimiser is "
          "t = 2/13, D = 11/13, L = 121/169, the measured increase 77/169, and the hidden increase 44/169 exceeds "
          "both 2 D^2/10 = 121/845 and 1/5",
          tbest == F(2, 13) and Dr == F(11, 13) and Lr == F(121, 169) and meas == F(77, 169)
          and Lr - meas == F(44, 169) and 2 * Dr ** 2 / 10 == F(121, 845) and F(44, 169) > F(121, 845)
          and F(44, 169) > F(1, 5))


PINNED_C.update({
    0: (1134, "361/400", 1134, "361/400", 0),
    5: (123, "247/800", 172, "3/25", 0),
    25: (88, "171/800", 35, "11/400", 0),
    100: (86, "171/800", 13, "17/2500", 0),
})
PINNED_D.update({"menus": (4000, 263, 2766), "p3": (600, 170)})


def main(argv):
    if "--dump" in argv:
        section_c(dump=True)
        section_d(dump=True)
        return 0
    rows = section_a()
    section_b()
    crow = section_c()
    section_d()
    failures = [c for c in CHECKS if not c["ok"]]
    if "--json" in argv:
        print(json.dumps({"checks": CHECKS, "failures": [c["id"] for c in failures]}, indent=1))
    else:
        print("A. thirteen cases (wanted / got / what got worse / picked at rate 0 / at rate 20)")
        for cid, label, want, got, worse, p0, p20 in rows:
            print("  %-4s %-7s %-5s %-22s %-16s %-16s %s" % (
                cid, "unclear" if want is None else ("yes" if want else "no"), "yes" if got else "no",
                ", ".join(worse) or "-", ",".join(p0), ",".join(p20), label))
        print("C. random decisions (1500 per rate): summed score / no-credit score")
        for rho, s, nc in crow:
            print("  rate %-4d some quantity worse in %4d, largest %-10s | worse in %4d, largest %-10s, index above "
                  "1/rate in %d" % (rho, s[0], s[1], nc[0], nc[1], nc[2]))
        print("checks:")
        for c in CHECKS:
            print("  %s  %-16s %s%s" % ("ok  " if c["ok"] else "FAIL", c["id"], c["shows"],
                                         (" [" + c["detail"] + "]") if c["detail"] and not c["ok"] else ""))
        print("\n%d checks, %d failed" % (len(CHECKS), len(failures)))
    if not CHECKS:
        print("no checks ran", file=sys.stderr)
        return 1
    return 1 if failures else 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
