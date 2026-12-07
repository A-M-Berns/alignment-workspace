# Corrections from outside review 65 (7 Dec 2026)

Source: `intake/reviews/REPLY-65.md` (brief `BRIEF65.md`): a reading of
`USEFULNESS.md` §§4A–4C and `NOCOVERAGE.md`. To go into the round directory's `intake/reviews/`
as `BRIEF-65.md`, `REPLY-65.md` and be applied as a first deliverable of the next follow-up.
Checked by the dispatching session with exact arithmetic.

**No hole found in a registered Lean-backed statement.** Every correction is to paper prose or to
what a statement is said to mean.

## Stood

The weighted lemma as sketched (the stake may depend on the forecast under test); Lemma T; the
label assigned after the score settles does give the label condition, indirect effects
included; Theorem U1; Proposition V in outline; the kernel surgery theorem, the class bound and
the forcing of the reference act for a deterministic rule; that being a market does not defeat
the argument; Theorem P (one certified charge shared by a family of laws: no exclusion term);
Proposition R under joint exchangeability; Proposition C in its finite-horizon setting.

## To correct in `USEFULNESS.md`

1. Lemma W's conclusions stated by side: upper-side hypotheses give `limsup A_n/n ≤ 0` and, where
   the mass diverges, `limsup A_n/M_n ≤ 0`; "both sums are o(n)" only with both sides.
2. Theorem U1 states `c0 > 0` and the bounds on `S_k` and `g_k(y)` in its statement; the sharper
   bound `(1 − p) ε̄ + p c0` (from `⟨S⟩^{E^x} − ⟨S⟩^{all} = (1−ρ)(⟨S⟩^{E^x} − ⟨S⟩^{O}) + ρ(⟨S⟩^{E^x} − ⟨S⟩^{E})`).
3. Lemma T, third application: take `𝒢_k = ℋ_k` and the tower property; do not assume the act is
   recorded by the next day.
4. The label construction stated exactly: draw `a_k` from `q_k`; after `S_k` is irrevocably
   determined draw a fresh uniform independent of everything generated so far; the episode is
   exploratory when it is at most `θ_k(a_k)`. The lag (G) must cover settlement and the label
   draw. Only equality of conditional means is needed, not full independence.
5. Probability qualifiers: the deterministic theorem holds on every run satisfying the record,
   weighted non-exploitation, balance, transfer and density hypotheses; under (D), (G), (LB) the
   last three hold outside one null set for all plans of the finite menu;
   `Pr(G_rec ∩ G_market ∩ {bound fails}) = 0`. "Surely" only for what the construction or the
   assumed market theorem supplies; the weighted traders' membership in the class is not an
   established unconditional fact.
6. One sentence of interpretation: the comparison is with the score of proposing `x` on sampled
   actual histories while he otherwise follows the deployed policy; it is not a comparison with
   the trajectory of always proposing `x`; the label is retrospective.
7. The example for the need of (LB) and the block example for a vanishing share are
   deterministic schedules and do not satisfy (D): keep them as arithmetic illustrations and
   add random constructions. For (LB): the mixture with `π = (1/2, 1/2)`, `x` scoring `1`
   exactly when its episode is exploratory, `z` scoring a constant, and the forecast of `x`
   equal to `θ = (p/m)/(p/m + (1−p)/2)` (the reviewer's figure `1/10` is the case `p = 1/10`,
   `m = 2`). For the vanishing share: a fixed tolerance in `(0, 1/10)` and `p_k = 2^{1−j}` on
   block `D_j`; tolerance `0` leaves `π_k` undefined.
8. Proposition U1′ begins "Under the mixed rule, the score bounds, the record hypotheses and the
   upper- and lower-side weighted non-exploitation hypotheses of U1, assume (D) and (G) but not
   (LB)". Keep it prominent: it separates calibration-and-choice from what (LB) adds.
9. Proposition V's full statement: finite fixed menu, `c0 > 0`, bounds; deterministic computable
   `p_k ∈ (0,1)`, `p_k → 0`, `P_n → ∞`, `ε_k > 0`; (D) with `p_k`, (LB), `Δ = 0`; both families
   of weights expressible and their traders in the class; `Σ p_k² = o(P_n)`; it compares limits
   superior, not the limit superior of the difference.
10. The odds as one expression for any finite menu: with `L_k = Σ_y ℓ_k(y)`,
    `θ_k(x) = (p/m) L_k / ((p/m) L_k + (1−p) ℓ_k(x))`, denominator at least `(p/m) ε_k`.

## To correct in `NOCOVERAGE.md`

1. **§3's claim about a difference of probabilities is wrong.** The surgery theorem bounds the
   MODIFIED probability from below by `q · hit`; the difference from the original can be zero
   (the original may already complete the event after the departure). Replace by: stages,
   prices and proposals agree until the first affected execution; in the modified environment
   the event occurs within the horizon with probability at least `q` times the original
   probability of reaching an affected execution; so a guarantee uniform over a class
   containing these surgeries constrains the probability of reaching them.
2. "Closed under no surgery" → "cannot contain the specified catastrophe-forcing surgery at a
   set reached with probability above `β/q`"; global restrictions (correlation, symmetry,
   reachability) can exclude it without a pointwise cap.
3. Do not say a market can only provide averages over infinitely many occasions; say that no
   property shared by the indistinguishable admissible constructions can exclude the
   catastrophic one. State the quantifier order of non-exploitation. Note that an absolute
   bound over all kernels fails even for the reference policy, so the class must make the
   reference plan a safe fallback.
4. The causal realisation needs three things, not one: logical admissibility (independence of
   the event's atom gives only this), causal admissibility of the altered environment, and
   semantic fidelity of the literal. Harmonise "observed when it occurs" with "added the day
   after execution". The factor `2^{-c}` needs `c` relevant independent fair draws.
5. The passage to a policy-independent kernel assumes an information interface: conditional on
   the recorded history and the executed act, the law of the next observation is the same for
   the protocols compared (fails if the record omits what he observes, or the world sees his
   private state by another channel). **Say that this is where a substantive embeddedness
   assumption enters.**
6. Randomised protocols: hazards are conditional departure probabilities given survival and the
   public history; a deterministic proposal rule need not give a deterministic executed act; a
   guarantee from a starting history forces later behaviour only through reach probability.
7. Proposition C: the start has not completed the event; the "second order" claim as
   `1 − ∏(1 − s_i) ≤ H` and `≥ 1 − e^{−H}`, so a risk bound `β < 1` gives
   `H ≤ −log(1 − β)`.
8. Foresight: "yields the bound if standing traders provide sound upper bounds on the drift and
   the rule budgets them; neither soundness nor persistent standing follows from
   non-exploitation". A threshold without a cumulative budget is insufficient.
9. Theorem P: potentials finite and integrable, charges non-negative; an EXPECTED cumulative
   budget suffices. Remove the over-strong prose: the theorem does not require computation to be
   causally inert, charges to stay fixed, or the certificate to come from outside all reasoning;
   it requires the common charge to upper-bound the drift for every covered law, effects of
   computation, disclosure and earlier acts included.
10. Precedent: exchangeability is a structural model assumption; the bound is EX ANTE (given
    clean precedents the conditional risk can be 1), so the safety claim starts before the
    precedents; "Theorem P does not apply" is too broad (a law-dependent potential represents
    it); selection of kinds and of positions must be covered by the assumption.
11. **(W) is not shown to be weakest; do not call it that.** State it with a fixed potential and
    soundness only at executed pairs; prove by stopping before the first unsound transition.
    Add the alternative: if `E Σ (d_k − c_k)_+ ≤ η` and expected cumulative charges are at most
    `Λ`, then `Pr(E ever) ≤ U(R_0) + Λ + η` (exact where the failure-probability form is
    vacuous); the two can be combined. With unrestricted potentials the conclusion itself can
    be encoded (`U_k = Pr(E ever | F_k)`, zero charges), so a minimality question must fix the
    admissible certificates and their source. Replace §5's claim by: two sufficient
    certificates; no weakest non-vacuous assumption established; necessity only for the
    surgery-closed and cap-defined classes.
12. Embeddedness: the certificate is relative to the actual interaction process; computation and
    communication may influence the world, and every such influence must be represented in the
    transition charged or covered by its drift bound. Reduced, not eliminated.

## Overall claim the reviewer would defend

Under the specified judgment protections and calibration hypotheses he achieves the stated
performance comparison on actual histories; uniform one-off bounds additionally require
restrictions on the interaction process, which bare market non-exploitation cannot supply;
common drift certificates, symmetry assumptions and controlled certification error are
sufficient examples, with necessity established only for the stated classes.
