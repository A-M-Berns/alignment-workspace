# Non-manipulation: where the line stands (2026-12-03)

The working account of non-manipulation is `STATEMENT.md`: he degrades her estimates with an
act iff he forecasts that her loss against the outcome rises on some listed quantity; the score
charges each forecast rise and credits no fall (`DECISIONS.md`,
`2026-12-03--in-fact-as-no-identifiable-error`, on the account of
`2026-12-02--non-manipulation-as-not-degrading-her-estimates`). It is a surrogate for Noggle's
definition, kept distinct from it; intention is not formalised. Paths are relative to this
directory; `CD` is `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`, `ED` is
`EstimateDegradation.lean` beside it, and a result is what its declaration states and no more.

**Verdict of the round.** STANDS-AS-A-SURROGATE — with ordinary calibration of his prices
assumed, her realised net change in loss in any recurring admissible class of decisions is at
most his realised pay there over the rate. Kernel-checked and registered: calibration of two
prices per act, for quantities that resolve whatever he does, gives calibration of his forecast
for the act he takes under any rule of choosing; and the bound on her realised net change.
Kernel-checked beside them: the feedback hypothesis of the long-run theorem of 2 December
holds; the soft-selected bound; the loss-change quantities and their covariance identities; five
necessity and sharpness instances. Ordinary calibration is an assumption and is not obtained
from a published theorem; the bounds are on net averages with no rate; the score bounds harm by
pay over price and does not exclude it.

## 1. What is established

1. **The quantities** (`STATEMENT.md` §2; `CD.LossChange`). Her error on a quantity is the
   realised change in her loss against the outcome, and what is charged is the positive part of
   his forecast of it. His forecast is the increase of the 2 December quantity less twice a
   covariance (`dF_eq`, `dR_eq`); where her states are not random by his forecast the two agree
   on all four families (`dF_eq_increase`, `dR_eq_increase`, `dC_eq_increase`,
   `dC'_eq_increase`), and on the thirteen cases of the 2 December runner the verdicts agree.
   Where she learns more than he knows they differ: `+1/4` against `−1/4`
   (`Necessity.learning`).
2. **The score and its two theorems** are those of 2 December (`ED.Menu.theorem1`,
   `ED.Sequence.theorem2`), which hold for any family of quantities.
3. **The selection lemma** (`CD.selection_act`, `CD.selection`, `CD.selection_soft`; registered
   `lean-proved` as `degradation.selection-lemma`). For each act, a price for whether he takes
   it and a price for the outcome times whether he takes it. If both are calibrated along a
   class of tests closed under multiplication by Lipschitz functions of those prices, the
   clipped ratio is calibrated on the act he takes, along every recurring test, for any sequence
   of chosen acts.
4. **In fact** (`CD.Setting`; Claim 3 registered `lean-proved` as
   `degradation.realised-net-change`). For a maximiser of the score over calibrated prices:
   the feedback hypothesis `ED.Sequence.FeedbackWithin 0` holds (`feedback`), so the long-run
   charge is at most his long-run pay (`claim2`, `claim2_pay`); her realised net change on each
   quantity and on the weighted sum, in each recurring class a test picks out, is at most his
   realised pay there over the rate (`claim3`, `claim3_sum`, `claim3_limsup`); the soft-selected
   net change is at most `δ/4` of the class's weight (`claim4`).
5. **Necessity and sharpness** (`CD.Necessity`). Forecasts each unbiased unconditionally with
   the chosen-act forecast wrong at every decision (`selection_bias`); the pay forecast's range
   (`pay_range`); cancellation inside one quantity (`cancellation`); harm bought with pay under
   every hypothesis (`harm_bought`).
6. **Tests** (`run.py`, `VERIFICATION.md`). Every identity and counterexample of reviews 38 and
   39; the pointwise facts of the lemma's proof; the thirteen cases under the loss-change
   quantities.

## 2. What the account does not cover

By the statement's §12 and §13: any individual decision or finite set of them; her realised
harm as against her net change; classes no admissible test picks out, the sharply selected
class among them; averages normalised by a rare act's own frequency; his forecasts for acts he
does not take; an act he forecasts to leave her expected loss unchanged; harm he pays for.
Ordinary calibration is assumed. The limits of 2 December stand: states of hers outside the
inventory, attempts he expects to fail, cumulative drift and irreversible acts, change in what
she values.

## 3. Open

By `ATTENTION.md` item:

1. **An authentic baseline for an outside scorer** (item 170) and **honest statement of his
   prices** (item 171): next in the order of work.
2. **The account composed with the corrigibility theorems** (item 150), after those.
3. **The hypotheses of the published unbiasedness-from-feedback theorems for this setting**
   (item 176): timing, observations in the deductive process, sentences about his own choice.
4. **An efficient forecaster meeting ordinary calibration under a discontinuous rule of
   choosing** (item 177).
5. **A bound on her realised harm, as against her net change** (item 178).
6. **Cumulative drift and irreversible acts** (item 173); **states outside the inventory**
   (item 174).
