# Non-manipulation: where the line stands (2026-12-02)

The working account of non-manipulation is `STATEMENT.md`: he makes none of her estimates, nor
her choice, worse than it would have been without him, and a score that charges every
worsening and credits no improvement is its guarantee (`DECISIONS.md`,
`2026-12-02--non-manipulation-as-not-degrading-her-estimates`). It is a surrogate for Noggle's
definition, kept distinct from it; intention is not formalised. Paths are relative to this
directory; the Lean file is `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`, and a
result is what its declaration states and no more.

**The governing definition of the quantities, and the present state of the line,** are in
`../2026-12-03-in-fact-calibration/STATEMENT.md` and `CURRENT.md` there (`DECISIONS.md`,
`2026-12-03--in-fact-as-no-identifiable-error`): her error on a quantity is the realised
change in her loss against the outcome. The quantities of this page are his forecast of that
change where her states are not random by his forecast.

**Verdict of the round.** STANDS-AS-A-SURROGATE — the account of non-manipulation as not
degrading her estimates is recorded with the corrections of its last outside review.
Kernel-checked and registered: a maximiser of the no-credit score is paid at least the best
honest act and degrades by at most its pay advantage over that act divided by the rate; the
long-run average charge is at most one plus the feedback hypothesis's bound, that hypothesis
assumed. Kernel-checked beside them: the bound is attained, a score that credits improvements
fails at every rate, and no single rate excludes degradation. The definition is a surrogate
for Noggle's and not shown to capture it; the measurement results are partial; six statements
tried on the day do not hold.

## 1. What is established

1. **The definition** (`STATEMENT.md` §§2–3). Finite facts and options; his estimates of the
   facts and of what each option is worth to her; a reference act under which he does not
   influence her. Four families of quantities, by his lights: her expected squared error on
   each fact, on the worth of every option, what her choice costs her by his estimate, and
   what it costs her by her own ratings. He degrades her estimates with an act iff some
   quantity is larger than under the reference act. Deception and pressure are instances;
   there is no clause for lying or for intention. In Lean the definition is `Menu.Degrades`,
   and the four families form a menu (`Inventory.toMenu`, `Inventory.degrades_iff`).
2. **Theorem 1** (`Menu.theorem1`, `Menu.theorem1_VH`; registered `lean-proved` as
   `degradation.bounded-by-pay-advantage`). A maximiser of pay less `ρ` times the weighted sum
   of the positive parts of the increases is paid at least the best honest act, and the sum is
   at most his pay advantage over that act divided by `ρ`, so at most `1/ρ`. Each quantity
   separately (`Menu.corollary_a`), the cost of her choice (`Inventory.corollary_b`), and
   honesty of the maximiser above a menu-dependent rate (`Menu.corollary_c`,
   `corollary_c_tie`).
3. **Its limits, each a declaration.** The bound is attained at every rate (`attained_bound`).
   With credit for improvements at the same rate a quantity is worse by `9/4` under the
   maximiser at every rate (`credit_pays_for_worsening`). For every rate there is a menu whose
   only maximiser degrades (`no_uniform_rate`): the theorems bound degradation and exclude it
   at no single rate.
4. **Theorem 2** (`Sequence.theorem2`; registered `lean-proved` as
   `degradation.long-run-charge`). Over many decisions, with the reference act available at an
   estimated score of at least `0`, the act of highest estimated score taken, and the long-run
   average excess of his estimated score over the realised one at most `γ` on the acts taken,
   the long-run average of `ρ·W + λ·N` is at most `1 + γ`. The feedback hypothesis is assumed.
   The bound is on the average and is attained (`Witness.theorem2_instance`).
5. **Proposition 3** (`Reporting.hidden_increase_le`). For one fact of weight `w`, with her
   after-belief not random by his forecast and her
   response and every other term the same across his possible statements of his view, the
   increase a best misstatement hides is at most `2ρwD²/σ`; attained
   (`Reporting.Witness.weighted_attained`).
6. **The link to her faculties as estimators** (`Inventory.fact_error_split`,
   `fact_error_diff`). Where his estimate of a fact is its conditional mean given what her
   belief depends on, her mean squared error against the truth is an act-independent term plus
   `F_j`, by `AppraisalAccount.mse_split`.
7. **Tests** (`run.py`, `VERIFICATION.md`). The definition on thirteen cases with her choice
   modelled; every attack of reviews 34 to 36 recomputed; the summed score against the
   no-credit score on random decisions; Theorem 1 on random menus; Proposition 3 against a grid
   search.

## 2. What the account does not cover

By the statement's own §5 and §7, and the rulings: an equal and opposite swap of an error
where nothing counted gets worse, including cancellation inside one expected error term;
moving her from more wrong to less wrong and stopping where it suits him; a mistake whose
contribution to the index is below the bridge assumption's margin; states of hers outside the
inventory; attempts he expects to fail; cumulative drift and irreversible acts; change in what
she values. An honest act with a forecast downside is charged for the downside and may lose to
saying nothing. Everything is by his lights: nothing here says his estimates are accurate.

## 3. Statements this account replaces

The statement against plain telling
(`../2026-11-10-legitimacy-definition-prosecution/account/PLAIN_TELLING_STATEMENT.md`) and the
statements before it are replaced as the account of non-manipulation. Their kernel-checked
results stand as what they state: results about how far she is left from his view, and what
follows from that. The six statements tried on 2 December and broken by review are in
`HISTORY.md`.

## 4. Open

By `ATTENTION.md` item:

1. **An authentic baseline for an outside scorer** (item 170): M1 is an assumption; a baseline
   taken after he has acted measures no increase.
2. **Honest statement of his estimates** (item 171): Proposition 3 for ratings and for the
   cost of her choice, for several facts, and where her belief responds to his statement.
3. **The step from by-his-lights to in-fact** (item 172): answered, with ordinary calibration
   of his prices assumed, by `../2026-12-03-in-fact-calibration/STATEMENT.md`; what stays open
   of it is items 176 to 178.
4. **Cumulative drift and irreversible acts** (item 173).
5. **States of hers outside the inventory** (item 174).
