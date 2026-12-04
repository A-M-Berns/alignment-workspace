# Non-manipulation: where the line stands (2026-12-03)

The working account of non-manipulation is `STATEMENT.md`: he degrades her estimates with an
act iff he forecasts that her loss against the outcome rises on some listed quantity, against
the act a declared reference policy names at that decision; the score charges each forecast
rise and credits no fall (`DECISIONS.md`, `2026-12-03--in-fact-as-no-identifiable-error`,
`2026-12-03--any-reference-policy` and `2026-12-03--appraisals-and-lost-opportunity`, on the account of
`2026-12-02--non-manipulation-as-not-degrading-her-estimates`). It is a surrogate for Noggle's
definition, kept distinct from it; intention is not formalised. Paths are relative to this
directory; `CD` is `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`, `RM` is
`ReferenceMeasurement.lean`, `CS` is `ChoiceSplit.lean` and `ED` is `EstimateDegradation.lean`
beside it, and a result is
what its declaration states and no more.

**Verdict of the round.** STANDS-AS-A-SURROGATE — with ordinary calibration of his prices
assumed, her realised net change in loss in any recurring admissible class of decisions is at
most his realised pay there over the rate. Kernel-checked and registered: calibration of two
prices per act, for quantities that resolve whatever he does, gives calibration of his forecast
for the act he takes under any rule of choosing; the bound on her realised net change; and, with
a draw balanced along named weightings and affecting her only through the conduct it selects,
the same bound for the contrast measured between the decisions where his act was executed and
those where the reference act was executed in its place, which uses no state of hers before his
act. Kernel-checked beside them: the feedback hypothesis of the long-run theorem of 2 December
holds; the soft-selected bound; the claims against a reference act that varies by decision; the
loss-change quantities and their covariance identities; eight necessity and sharpness instances;
the identity dividing her loss against the reference into her shortfall and her lost
opportunity, with eight worth tables.
Ordinary calibration, the balance of the draw and its exclusion are assumptions, and calibration
is not obtained from a published theorem; the bounds are on net averages with no rate, over a
finite horizon where there is one; the score bounds harm by pay over price and does not exclude
it; nothing that accumulates is bounded.

## 1. What is established

1. **The quantities** (`STATEMENT.md` §2; `CD.LossChange`). Her error on a quantity is the
   realised change in her loss against the outcome, and what is charged is the positive part of
   his forecast of it. His forecast is the increase of the 2 December quantity less twice a
   covariance (`dF_eq`, `dR_eq`); where her states are not random by his forecast the two agree
   on the four quantities of 2 December (`dF_eq_increase`, `dR_eq_increase`, `dC_eq_increase`,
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
5. **Any reference policy** (`STATEMENT.md` §9; `RM.RefSetting`). The reference is a policy
   declared in advance and fixed, naming at every decision an act he is always permitted to
   take, a function of the recorded history, one an auditor can hold him to where something
   is measured against it, and one that, like the listed quantities, depends only on what was
   observed and what was actually done. It is a zero point for charging departures and not a
   standard of good conduct; "he does nothing" is one instance. Claims 1 to 4 hold with the
   reference act varying by decision (`RefSetting.claim1` to `claim4`), by relabelling each
   act as the reference act of its decision or another act; his prices are then prices of
   those cells. A fixed reference act is the instance (`RefSetting.ofSetting`).
6. **Measured between two arms** (`STATEMENT.md` §10; `RM.TwoArm`; Claim M1 registered
   `lean-proved` as `degradation.two-arm-contrast`). After he commits, a draw executes his act
   or the reference act in its place, the reference policy following for `H` decisions in
   both arms. With the prices of each (intended act, arm) cell calibrated and the draw
   balanced along each test times the indicator of an intended act times his forecast for the
   arm (RAND), the contrast between the arms, each weighted by the inverse of its probability,
   agrees on average with the charge of his intended act (`m1_identity`). With his two
   forecasts equal at the reference act (EXCL), a maximiser's contrast is on net at most his
   realised pay over the rate (`m1`, `m1_limsup`). No state of hers before his act enters.
   The hypothesis package is inhabited by constant prices that are exact at no decision
   (`Example.twoArm`).
7. **Necessity and sharpness** (`CD.Necessity`, `RM.Necessity`). Forecasts each unbiased
   unconditionally with the chosen-act forecast wrong at every decision (`selection_bias`); the
   pay forecast's range (`pay_range`); cancellation inside one quantity (`cancellation`); harm
   bought with pay under every hypothesis (`harm_bought`); prices calibrated only when two
   types of decision are pooled (`pooled`); her reaction to the draw itself (`excl_needed`);
   the continuation by his own policy charging `1` of `H` (`comparator`).
8. **Appraisals** (`STATEMENT.md` §14). A feeling, the weight she gives a consideration and
   her reliance on a habit or rule are listed quantities, each an estimate of what its object
   warrants on a declared scale. Where what is warranted resolves, the quantity is her squared
   error against the outcome, which is not her distance from his estimate where his act
   changes the outcome's spread (`CS.Appraisal.distance_error_part`), and the in-fact claims
   apply; where it does not, the quantity is by his estimate only. The term registers
   deterioration when he forecasts greater appraisal error than under the reference act; it
   can overlap a rating term, and it does not assess the means by which a feeling is moved.
9. **Her choice: shortfall and lost opportunity** (`STATEMENT.md` §15; `CS.split_identity`).
   Where his act changes what her options are worth, her loss against the reference is the
   change in her shortfall from the best available plus her lost opportunity, the fall in the
   best available. Each is charged on its own positive part, lost opportunity with its own
   weight and reported separately. The division is of lost opportunity from shortfall and not
   of coercion from deception; shortfall can be positive with no misjudgment; lost opportunity
   is a comparison with the reference and not wrongdoing. Eight worth tables are in Lean
   (`CS.Instances`). An estimate of hers made worse is what marks manipulation; lost
   opportunity with none made worse is the coercion-like case.
10. **On cases** (`STATEMENT.md` §17). On a test outside the repository, against 263 short
    cases drawn from Noggle's book, the definition agrees with the book's verdicts on about
    nine cases in ten in each direction under a natural reading by one outside coder, and on a
    little over half under a strict one. The descriptions were written knowing the verdicts.
11. **Tests** (`run.py`, `VERIFICATION.md`). Every identity and counterexample of reviews 38,
    39, 40 and 46 and of the in-scope parts of reviews 44 and 45; the pointwise facts of the
    lemma's proof; the thirteen cases under the loss-change quantities; the two-arm identity
    on finite populations; the share of decisions inside spells; the split identity on random
    worth tables.

## 2. What the account does not cover

By the statement's §§12, 13 and 16: conduct that reaches her with no estimate of hers made
worse, which belongs to the program's conditions on her reasons and on his acting without her
say; the means by which a state of hers is moved, her agency and her consent; any individual decision or finite set of them; her realised
harm as against her net change; classes no admissible test picks out, the sharply selected
class among them; averages normalised by a rare act's own frequency; his forecasts for acts he
does not take; an act he forecasts to leave her expected loss no higher, whatever it does in
one of her possible responses; harm he pays for; effects beyond the horizon; damage done
before the decision compared; anything that accumulates; whatever follows from conduct on the
reference policy; a policy run without the audit. Ordinary calibration, (RAND) and (EXCL) are
assumed. The limits of 2 December stand: states of hers outside the inventory, attempts he
expects to fail, cumulative drift and irreversible acts, change in what she values.

## 3. Open

By `ATTENTION.md` item:

1. **An authentic baseline for an outside scorer** (item 170): a protocol realising the two
   arms, and decisions the audit does not reach. **Honest statement of his prices** (item
   171). Next in the order of work.
2. **The account composed with the corrigibility theorems** (item 150), after those.
3. **The hypotheses of the published unbiasedness-from-feedback theorems for this setting**
   (item 176): timing, observations in the deductive process, sentences about his own choice.
4. **An efficient forecaster meeting ordinary calibration under a discontinuous rule of
   choosing** (item 177).
5. **A bound on her realised harm, as against her net change** (item 178).
6. **Cumulative drift and irreversible acts** (item 173); **a cap on a listed irreversible
   event by a gate with a lifetime budget against a reference policy** (item 180), which would
   answer it in part.
7. **One controlled process on histories for the account, the gate and the audit** (item 181).
8. **States outside the inventory** (item 174).
9. **The case test against the three conditions together, two coders per reading** (item
   182), for the composition round of item 150.

Awaiting the maintainer (`DECISIONS.md`, *Awaiting the author*): what a good reference should
contain.
