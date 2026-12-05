# A design theorem for a corrigible, non-manipulative adviser: where it stands (2026-12-05)

`STATEMENT.md` is the statement. Paths are relative to this directory; `DT` is
`lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `DE` is `DesignExploration.lean`
beside it, and a result is what its declaration states and no more.

**Verdict of the round.** DESIGN-THEOREM-STANDS-AS-A-CONDITIONAL — a reference-relative restraint on forecast degradation
of her judgments, with long-run empirical support on sampled exploration stretches, a bound on
violations of her authority and approximate optimisation by his estimates. For an adviser who
proposes only plans whose forecast worsening of her protected judgments, over the types and lags
of a look-ahead window and against a declared reference plan continued to the end of the window,
is within a tolerance (B1); who chooses within tolerance of the best such plan by his own
estimates of her later evaluation less a penalty above one for each violation of her authority
(B2); whose reference plan commits no violation (B3); and who explores by running the reference
plan on sampled stretches, his forecasts for the reference plan balanced between the sampled
starts of the two kinds (B4): under three one-sided long-run conditions on his estimates,
normalised by the number of sampled occasions, assumed and not derived (L1 to L3), over the
episodes in which his proposal runs the long-run average number of violations is at most the
bound his score implies plus his optimism and slack over the penalty; his plans score at least
what he estimated of any permitted alternative; and among sampled stretch starts her average
recorded loss under his plan followed by the reference plan exceeds her average recorded loss
under the reference plan, coordinate by coordinate and beyond the allowances, by at most the
average tolerance. Kernel-checked: conclusions 1 to 4 in that form and for a window; the form
with a constant exploration probability and any non-negative weighting of episodes, with the
factor that relates the two normalisations; the setting as an instance of the corrigibility
framework's exploration under exact maximisation; the drift identity along a path and in
expectation over a finite process, and its failure without a common continuation; execution loss
and its range; the same constraint under certainty and for one decision; the conditions under
which telling is uncharged, a repair bound, monotonicity in the tolerance and three worked
instances; two inhabitants; finite tables in which a condition is removed. Registered:
conclusion 4 on sampled stretches, and conclusions 4 and 2 of the constant-probability form. It
does not implement strict priority of authority under uncertainty; conclusion 1 holds by
construction; conclusion 4 nets within a type and lag and is about sampled stretches; the drift
lemma is about true effects and does not follow from the constraint; and nothing shows a useful
adviser is admissible beyond the sufficient conditions and instances of section 12.

## 1. What is established

1. **Under certainty** (`STATEMENT.md` §4; `DT.Certain.certainty`, `exists_maximiser`) and **for
   one decision** (§5; `DT.OneShot.one_decision`, `DT.SmallRisk.small_risk`).
2. **The sequential theorem on sampled exploration stretches** (§§6, 7; `DE.Explore.conclusion1`
   to `conclusion4`, `conclusion4_one_sided`, `conclusion4_on`, `viol_only_on_proposals`;
   `DE.Window.conclusion4`). Conclusion 4 is registered `lean-proved` as
   `design.protected-judgments-on-sampled-stretches`.
3. **The form with a constant exploration probability** (§7.5; `DT.Design.conclusion1` to
   `conclusion4`, `conclusion2_his`, `conclusion3_his`, `avg_gap`, `u5`), registered as
   `design.protected-judgments-in-fact` and `design.bounded-authority-violations`, and what
   relates it to the sampled form (`DE.ofDesign`, `design_averages`,
   `design_conclusion4_counts`). Neither conclusion 4 is derived from the other.
4. **The setting as an instance of the corrigibility framework's exploration** (§8;
   `DE.Explore.toExploration`, `corollary_a_instance`, `corollary_b_instance`), under exact
   maximisation and estimates at most one.
5. **The drift lemma** (§9; `DE.Drift.Det.telescoping`, `drift_le`; `DE.Drift.Ker.drift_eq`,
   `drift_le`; `DE.Drift.without_common_tail`), for a deterministic system along a path and for
   a finite process in expectation.
6. **Execution loss** (§3; `DE.Exec.loss` and its range; `Exec.without_decision`).
7. **Usefulness** (§12; `DE.Explore.admissible_of_no_worse`, `floor`, `repair_bound`;
   `DE.Menu.opt_mono`; `DE.W1.w1`, `w1_increasing`, `DE.W2.w2`, `DE.W3.zero_tolerance`,
   `recovered`; `DT.Useful.*`).
8. **Two inhabitants** (§7.6; `DE.Good.package`, `conclusions`, `attained`;
   `DT.Witness.package`, `conclusions`, `attained`) and **counterexamples when a condition is
   removed** (§7.7; `DT.Removed.*`), as finite tables.
9. **Tests** (`run.py`, `VERIFICATION.md`).

Conclusion 0, (B5), (B6), (B7), the tiers and the settlement convention are in prose.

## 2. What it does not cover

By the statement's §13: non-manipulation without qualification; anything at a finite time;
strict priority of authority; her interests against an outside standard; effects beyond the
window, judgments not listed, outcomes that later conduct moves, and ordinary continuations;
tier 2 beyond agreement with her later evaluation; coercion; loss of her unaided skill with no
resulting mistake; influence that changes her ranking; tampering with the record; that a useful
plan is admissible. (L1) to (L3) and (B4) are assumed; no sampling scheme is in Lean. The drift
lemma is for a deterministic system and for a finite process, about true effects, and does not
follow from the constraint. The construction that gives (B4) under a probability law, the
remark on pending observations, the drift lemma with general conditional expectations and the
companion's bound with $T_{\rm bad}$ (§14) are on paper. That the two forms of conclusion 4
agree in the limit when the earlier form's balance holds at the constant sequence is not shown.
The statement in its present form has been read by no reviewer: review 59 read the brief's
earlier text.

## 3. Open

By `ATTENTION.md` item:

1. **(L1) to (L3) and (B4) for an adviser that is a logical inductor**, on sampled, lagged and
   late-settled occasions (item 187).
2. **Publication safety** (item 188) and **publication usefulness** (item 189).
3. **A one-off event by certificates** (item 190).
4. **Coercion** (item 191).
5. **Execution loss**: whether it captures influence that passes through no decision, and how
   her ranking is recorded (item 192).
6. **Effects beyond the window** (item 193).
7. **The record assumption** (item 194).
8. **Loss of her unaided skill with no resulting mistake**: whether it is a wrong at all
   (item 195).
9. **What a good reference plan contains** is queued in `DECISIONS.md`, *Awaiting the author*.
