# Corrections from outside review 67 (7 Dec 2026): the final read of `RESULT.md`

Source: `intake/reviews/REPLY-67.md` (brief `BRIEF-67.md`). The reply governs; this file is the
dispatching session's index of it, with what was checked first-hand.

**Verdict of the review:** the conditional core is useful and the document's candour about
limits is its strongest feature; it is **not yet fit to stand as a self-contained statement**,
because some theorem statements and "In words" lines say more than is established, some
hypotheses are named and not stated, and three protocols are presented as if they were one
adviser.

**No registered Lean statement is found wrong.** Checked first-hand: the sentence "no stake of
hers of size at most one gains on average in either sample" (§4.5, T2) drops a hypothesis the
Lean has — `Sample.no_gain_silent` assumes, for the stake `W` in question,
`limsup ⟨W (z − 1/2)⟩ ≤ 0` on the silent sample. The reviewer's counterexample to the prose
(her price `1/2`, outcomes alternating, stake `2z − 1` earning `1/2` per silent episode) is
therefore a counterexample to the prose only.

## A. Blocking: statements whose wording changes their content (reply §1)

1. **Built-in rule (§3) and T1:** under the restrained rule he proposes an admissible plan
   within `ε_k` of the admissible maximum; under the mixed rule every proposed plan is
   admissible and only the `π_k` component is near-maximal. **T1 as displayed is for the
   restrained rule**; say so. `a'` is any sequence of admissible alternatives. The score
   family gives calibration of the forecast of the selected proposal on `𝒫` (finite-menu
   aggregation named). **T1 (a) bounds violations in terms of his contemporaneous estimates
   of the reference plan's score; it gives a fixed numerical tolerance only with a lower bound
   on those estimates** (for instance `g_k(0) ≥ −δ` gives `(1 + δ + ε̄)/λ`), which is not among
   the hypotheses.
2. **The lemma:** state what connects the bets to the forecast error (the specified test
   traders implement the conditional forecast-error bets with bounded downside; the mesh and
   floor errors average to zero over realised occasions — give the condition the Lean actually
   uses: floors with bounded partial sums, mesh error `1/mesh k → 0`). "In words": vanishing
   SIGNED MEAN error over the realised occasions; not small absolute or squared error, not
   calibration on sub-classes, not correctness on any occasion.
3. **E1′:** "every admissible revealed-stage sequence" with admissibility stated exactly;
   "fully specified causal generation rules that preserve these requirements"; whether the
   prefix includes the day index; the heading "existence under admissible causal generation
   rules, and consequences of a fair coin" (not "such an adviser exists", which reads as
   existence of an adviser meeting every later component).
4. **Theorem B:** for each fixed bounded sequence measurable before its coin, and
   simultaneously for any specified countable family; not "every bounded sequence" on one
   probability-one event.
5. **"Together":** the full hypothesis list (causal admissible generation, the choice rule,
   schedule fidelity, authority-respecting reference execution, representation, forecast
   implementation); pathwise non-exploitation kept apart from the probabilistic balance.
6. **Theorem P:** "rise" is CONDITIONAL EXPECTED rise; potentials non-negative and integrable;
   a separate symbol for the event charge (not `c`); the initial term `E U(P_0)` for a random
   start. "In words" must not call `U(start)` "her exposure under the reference plan" unless
   the potential is constructed from the reference policy. The posterior variant needs
   simultaneous coverage along the run under a stated measure. "Ever" requires the certified
   process to cover all future event-relevant transitions, fallback behaviour included.
7. **Certification error:** the undercharge `e_t` displayed; the second form with bounds
   uniform in the horizon; the first proved by stopping at the first unsound step. "These are
   two sufficient error conditions; no weakest is established" (drop "neither is ordered below
   the other").
8. **Theorem N:** a bound `β/q` LIMITS the probability of ever executing an affected pair; a
   positive bound allows departures on rare histories; it "leaves him only the reference
   plan" only for a zero bound. The deterministic corollary at positive-probability decision
   histories. Replace "a class that supports a bound must make it a safe fallback" by "no
   protocol satisfies a non-trivial bound over completely unrestricted environments; using the
   reference plan as a certified fallback requires additional assumptions about its event
   risk".
9. **Being a market:** "non-exploitation alone does not certify the required world-dependent
   drift inequality or rule out the catastrophic modification"; not "his market cannot supply
   the certificate".
10. **Lemma W:** the normalisation displayed (`M_n`, and `o(n)` in episodes).
11. **U1:** state (D), (G), (LB) as mathematical conditions in the document; `m` finite,
    `0 < p < 1`, `𝒪` the complement of the labels, the draw executed, score settlement.
    Replace "He proceeds at every episode" by "the rule executes a menu plan at every episode
    and has no forecast-based rejection step; this does not establish useful progress", and
    "the mixed rule does [exclude an adviser who never proceeds]" by "removes that source of
    non-execution; it does not by itself exclude perpetual inaction or useless conduct".
12. **The ask-first family:** zero forecast charge follows when forecasts are explicitly
    identified by communication; **the construction must show that such forecasts remain
    forecasts of the testing events the calibration argument needs** (a compatibility
    obligation, to be stated as open if not shown). (PE) includes invariance of the eventual
    resolution used to score a pre-execution judgment. "The specified protected losses are
    invariant under the act replacement; this is relative invariance, not a guarantee that the
    common communication is accurate, benign or non-manipulative." "The family satisfies U1's
    always-admissible-menu requirement; U1 applies if its remaining hypotheses hold."
13. **The untried communication:** "calibration on realised testing occasions imposes no
    empirical calibration requirement for a testing event that never occurs".
14. **P1:** "if the published prices have vanishing average squared error on the publication
    episodes, so do hers on those episodes" (no pointwise claim).
15. **T2:** restore the per-stake hypothesis; remove "nothing she can do exposes it" ("the
    stated conditions do not by themselves rule out profitable trading using other
    information"). **P4** needs neither the constraint nor a choice rule for its numerical
    difference.

## B. Blocking: structure

1. **Three protocols, not one adviser.** T1's reference-stretch protocol with the restrained
   rule, U1's mixed-rule protocol, and the event gate are separate constructions as stated;
   stretches force slot 0 on later episodes while the mixed rule draws from `q_k` at every
   episode; a gate that blocks or replaces a plan changes the executed law and the comparator
   set. Say so near the beginning ("the document studies three protocols … composition is
   claimed only where specified") and in §7; add the general condition (a gate may be combined
   with a theorem only when the resulting executed policy still satisfies that theorem's
   hypotheses). **File an item** for the composition theorem (eligible episodes, execution
   laws, testing events, averages) — it is open and nothing here supplies it.
2. **The gap to the corrigibility framework.** `V` here is a bounded recorded evaluation with
   no legitimacy-dependent separation of its range; no legitimacy predicate is defined (by the
   maintainer's ruling the statement keeps its own terms) and nothing shows approvals obtained
   under the constraint are legitimate in the framework's sense; `λ > 1` suffices for the
   stated bounds and does not recover the framework's strict priority, which needs
   `λ > 1 + δ`. State this as the remaining gap; do not define the predicate.
3. **§1 headline and ceiling** as the reply words them (conditional guarantees of different
   forms; "these results do not yet constitute a single instantiated design theorem for a
   corrigible, non-manipulative and useful adviser"); "a record-aware market and specified
   non-exploitation properties inspired by logical induction; identification with a logical
   inductor in the library's sense remains open"; the guarantees have different forms
   (episodewise, asymptotic, cumulative).
4. **§2 table:** each replacement of the reply's table; "the conclusion contains no explicit
   upper bound on adviser capability; the construction still imposes computability and
   representation requirements" in place of "nothing bounds what he can compute".
5. **§4.6 and §5:** every individual claim labelled separately (split compound rows:
   Theorem P's finite, posterior and unending forms; Theorem N and its causal reading; the
   ask-first family's two parts; T2's conclusions); the dependency rows corrected as the
   reply's table says, with rows for E1′ and the pair; "frequency conditions" separated from
   outside randomness. "This document is the reader-facing statement of the claimed results;
   the cited declarations and proofs are their supporting sources; correspondence between
   them has the status reported below" in place of "nothing here is a claim of record".
6. **§6** replaced by the reply's nine obligations. **§7** gains the reply's twelve additions
   (legitimacy; a fixed authority tolerance; accuracy beyond signed averages; deployment-wide
   loss protection; the deployed continuation; a benign reference; useful progress;
   composition; an actionable one-off bound; conditional and subgroup harm; intent; anytime
   validity) and the revised sentence on what holds at each episode.
7. Notation: distinct symbols for the two charges and for the score and Theorem N's set;
   domains of every parameter; averages before their first sample; days against episodes for
   each lag; "plan execution" against "act execution"; the no-label-effect assumption as "no
   effect except through the prescribed executed plans; participants may infer assignment
   from those plans".
