# Corrections from outside review 66 (7 Dec 2026)

Source: `intake/reviews/REPLY-66.md` (brief `BRIEF-66.md`): a reading of
`TWOINDUCTOR.md`. To go into the round directory's `intake/reviews/` as `BRIEF-66.md`,
`REPLY-66.md` and be applied in the ninth follow-up. Checked by the dispatching session:
exact arithmetic, and the orientation question
against `TwoInductor.lean` first-hand.

**No registered Lean statement is wrong.** `Sample.worsening_ge` already has the opposite
orientations the review requires (`L − hs` on the silent sample, `h0 − L` on the reference
sample), and `Sample.excluded` already states only "not ≤ 0 at every silent episode from some
point on". But the PROSE describing them is too strong in two places (items 3 and 4 below), and
the docstring title of `Sample.excluded` ("the constraint excludes silence") should read as
its statement does (a docstring edit only).

## Stood

The recursion on (day, step) and the use of the single-market existence theorem on each market
(it needs the uniform form: one algorithm for every stage sequence, which is what is taken as
given); the one-day delay; P1's identity, gains and settlement accounts; "nothing is assumed of
him" in the sense of rationality, calibration, honesty, strength; the sequence-level deductions
of T2 and P4; that calibration cannot give "the unconstrained maximiser proposes silence"; that
the comparison between samples makes no appeal to an unadvised principal.

## To correct in `TWOINDUCTOR.md`

1. **Theorem C** takes admissibility of the generated stages as an explicit hypothesis: the
   generation rules are total and causal in the displayed order AND preserve every condition
   E1′ needs of each record, consistency included. Add: the coupling theorem gives well-founded
   generation and non-exploitation along admissible generated records; it does not show that
   every definition of a price- or report-dependent question is admissible, or that either
   market can forecast one. Separate computational circularity (the delay removes it) from
   semantic dependence (it does not). Independence of ledger atoms cannot be used both for
   consistency and alongside a formal link to a protected sentence without checking the
   combined theory.
2. **P1**: state what her class must contain (recognising reading days and questions; the
   selection mask from information at the reading day; decoding the published rational from
   the ledger, whose unary threshold encoding costs `M_k` queries; the positive-part stakes; the
   settlement accounts and wealth-dependent stakes; both signs, all `ℓ + 1` accounts, a sequence
   of stake fractions tending to zero). Membership in the class is a separate representation
   lemma, not an implementation detail. "Nothing is assumed of him" → "no epistemic or
   computational assumption about the source of the published numbers; they may be arbitrary
   bounded rational benchmarks, available to the specified traders before her protected
   report". Say that P1 controls her disagreement with the benchmark as well as her loss, that
   it is a reception guarantee (it does not show she used the publication, would have done
   worse without it, or trusts him), and note the weighted extension as unproved here.
3. **(K) does not follow from accuracy of his underlying price under downward rounding**
   (underlying `1 − 1/(k+2)`, truth `1`, mesh `1`: every published number is `0`). Sufficient:
   `⟨M^{-2}⟩ → 0` on the publication sample (`(q − z)² ≤ 2(P − z)² + 2M^{-2}`), or nearest-point
   rounding. Publication is selected after his forecast-day price: accuracy over all episodes
   does not give accuracy on a sparse publication sample; either state accuracy on that sample
   or give the known-answer argument (non-negative gain `(z − P)²`, hence pointwise
   convergence).
4. **Silence**: (G) gives eventual proposal of silence only if the proposal set is exactly the
   two plans, or (G) says silence is eventually the unique maximiser. **Item 5 is an aggregate
   obstruction, not pointwise exclusion**: replace "(B1) at tolerance 0 excludes silence" by
   "silence cannot have zero charge at every sufficiently late episode of the silent sample
   (indeed a lower density of at least 1/4 of its episodes have positive charge when charges
   are at most 1); so a rule requiring zero charge whenever it selects silence cannot generate
   such an infinite silent sample while the calibration, balance and information assumptions
   hold". Say how execution and exploration inherit a constraint placed on proposals.
5. **The one-sided forecast conditions displayed with their orientations**:
   `limsup ⟨L − ℓ̂(s)⟩^A ≤ 0` and `limsup ⟨ℓ̂(0) − L⟩^R ≤ 0` (and balance); not "the two upper
   sides". Add the general statement the review gives, as category I (it assumes nothing about
   her): *charge control of sampled worsening* — under those two conditions and balance,
   `limsup (D_n − ⟨c⟩^A_n) ≤ 0`; do not present an accounting fact as needing an inductor
   principal.
6. **(PR)** renamed "the report-orthogonality condition used here" (it holds trivially when her
   price is `1/2` even if an efficient trader could compute every answer). The paper
   construction's "let nothing generated before her reading depend on it" cannot hold literally
   (his own prices depend on the coin); the restriction is on HER accessible information and on
   the selection of silent occasions: for each silent occasion, conditional on what she has at
   the reading time including that the occasion is silent, the bit is fair; proved along the
   selected occasions with a filtration, normalised by the number of silent occasions; "for
   each fixed stake process almost surely", a common null set only for a countable class. The
   decision to stay silent must not leak the answer. The trader restricted to the silent sample
   must be able to recognise those occasions.
7. **Item 6** is an average-gain statement, not an equivalent form of non-exploitation (gains
   `1/k`); full non-exploitation is what Theorem C supplies.
8. **P4**: an observed comparison of two samples of one history; descriptive, not causal
   without assumptions on assignment. Add `⟨V⟩^R → 0` (from `4p(1−p) ≤ 4|p − z|`), so the
   evaluation gap tends to `1`.
9. **Self-reference (§5)**: P1 applies to every admissible resolving stream satisfying its
   trading and settlement hypotheses, price-dependent questions included; for the adversarial
   question (K) is impossible, so the accurate-benchmark consequences are unavailable; she may
   even do better than his published number there. Replace "bounds her loss by a number that
   says nothing". For the market-level example the positive restriction: each protected bit is
   an exogenous input fixed independently of the current publication decision and report,
   revealed to him before forecasting and to her only through disclosure or settlement.
10. **Scope**: "necessity" is necessity in this example under its behavioural hypotheses; the
    witness shows joint satisfiability of the sequence-level assumptions, not a principal market
    unexploited by the intended class; a single coherent market-level specification
    (observation, selection, mesh, settlement, trading) is still owed; if her report enters his
    record by a threshold encoding, say whether it is exact; bounded settlement lag is covered,
    "eventually resolves" is broader; averages permit arbitrary finite failures and sparse
    severe ones. A principal weaker by class: P1 still applies if her class contains the
    ledger-reading comparison traders (she need not be able to do his computation), but that
    needs the existence theorem for the smaller enumeration and does not by itself give a
    performance separation; what is shown now is an ACCESS advantage.
11. **Central claim to use**: an inductor principal who can read and trade against published
    forecasts cannot persistently underperform them on the specified resolving questions; her
    own non-exploitation does not protect her against an informed adviser withholding useful
    information; with correctly oriented forecast guarantees, reference-sample balance and a
    charge constraint, long-run sampled worsening against the declared reference is bounded.
    These establish asymptotic protection of specified resolving predictive judgments; they
    supply one component of a legitimacy criterion and are not corrigibility or legitimacy as
    a whole.
