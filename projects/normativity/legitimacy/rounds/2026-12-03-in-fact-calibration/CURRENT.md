# Non-manipulation: where the line stands (2026-12-03)

The working account of non-manipulation is `STATEMENT.md`: he degrades her judgment with an act
iff he forecasts an estimate term of hers — her error on a fact, on the worth of an option, or
on an appraisal — or her acting against her own rating, worse than under the reference act,
the act a declared reference policy names at that decision. Her shortfall from the best
available and her lost opportunity are two further listed quantities, reported apart. The
score charges each forecast rise on the declared charged family and credits no fall
(`DECISIONS.md`, `2026-12-03--in-fact-as-no-identifiable-error`,
`2026-12-03--any-reference-policy`, `2026-12-03--appraisals-and-lost-opportunity` and
`2026-12-03--one-vocabulary`, on the account of
`2026-12-02--non-manipulation-as-not-degrading-her-estimates`). It is a surrogate for Noggle's
definition, kept distinct from it; intention is not formalised. Paths are relative to this
directory; `CD` is `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`, `RM` is
`ReferenceMeasurement.lean`, `CS` is `ChoiceSplit.lean` and `ED` is `EstimateDegradation.lean`
beside it, and a result is what its declaration states and no more.

**Verdict of the round.** STANDS-AS-A-SURROGATE — with ordinary calibration of his prices
assumed, her realised net change in loss on a quantity of the charged family, in any recurring
admissible class of decisions, is at most his realised pay there over the rate. Kernel-checked
and registered: calibration of two prices per act, for quantities that resolve whatever he
does, gives calibration of his forecast for the act he takes under any rule of choosing; the
bound on her realised net change; and, with a draw balanced along named weightings and
affecting her only through the conduct it selects, the same bound for the contrast measured
between the decisions where his act was executed and those where the reference act was
executed in its place, which uses no state of hers before his act. Kernel-checked beside them:
the feedback hypothesis of the long-run theorem of 2 December holds; the soft-selected bound;
the claims against a reference act that varies by decision; the loss-change quantities and
their covariance identities; the identity dividing her loss against the reference into her
shortfall and her lost opportunity, outcome by outcome and in expectation; and the figures of
the examples, as finite tables. Ordinary calibration, the balance of the draw, its exclusion
and one linear expectation behind the forecast identities are assumptions, and calibration is
not obtained from a published theorem; the bounds are conditional bounds on weighted net loss
contrasts, on average, with no rate, over a finite horizon where there is one; the score
bounds forecast harm by pay over price and does not exclude it; there is no lifetime budget
for damage.

## 1. What is established

1. **The setting and the quantities** (`STATEMENT.md` §2; `CD.LossChange`). A reference policy
   is a rule declared in advance and fixed, naming at every decision an act he is always
   permitted to take, a function of the recorded history, one an auditor can hold him to where
   something is measured against it, and one that, like the listed quantities, depends only on
   what was observed and what was actually done. It is a zero point for charging departures
   and not a standard of good conduct; "he does nothing" is one instance. Her loss on a listed
   quantity is against the outcome, and what is charged is the positive part of his forecast
   of its change between the reference branch and his. Under one linear expectation his
   forecast for a fact or a rating is the increase of the 2 December quantity less twice a
   covariance (`dF_eq`, `dR_eq`); where her states are not random by his forecast and his
   estimates are the means the two agree on the quantities of 2 December (`dF_eq_increase`,
   `dR_eq_increase`, `dC_eq_increase`, `dC'_eq_increase`), and on the thirteen cases of the
   2 December runner the verdicts agree. Where she learns more than he knows they differ:
   `+1/4` against `−1/4` (`Necessity.learning`, a finite table).
2. **The vocabulary** (`STATEMENT.md` §3). Estimate terms; degrading her judgment; her
   shortfall and her lost opportunity as two further listed quantities; the charged family
   and the index over it; an uncharged act. A degrading of her judgment gives a positive
   index; a positive index may rest on her shortfall or her lost opportunity alone.
3. **The score and its two theorems** are those of 2 December (`ED.Menu.theorem1`,
   `ED.Sequence.theorem2`), the first for a family of non-negative quantities.
4. **The selection lemma** (`STATEMENT.md` §6; `CD.selection_act`, `CD.selection`,
   `CD.selection_soft`; registered `lean-proved` as `degradation.selection-lemma`). For each
   cell — the reference act of the decision, or another act — a price for whether he takes it
   and a price for the outcome times whether he takes it. If both are calibrated along a
   class of tests closed under multiplication by the functions of those prices that the proof
   uses, the clipped ratio is calibrated on the cell he takes, along every recurring test,
   for any sequence of chosen acts. The Lean asks closure under every Lipschitz function of
   the prices.
5. **In fact, decision by decision** (`STATEMENT.md` §7; `CD.Setting`, `RM.RefSetting`; Claim 3
   registered `lean-proved` as `degradation.realised-net-change`). For a maximiser of the
   score over calibrated prices, with the realised changes a given sequence observed on one
   path: the feedback hypothesis `ED.Sequence.FeedbackWithin 0` holds (`score_residual`,
   `feedback`), so the long-run charge is at most his long-run pay (`claim2`, `claim2_pay`);
   her realised net change on each quantity of the charged family and on the weighted sum, in
   each recurring class a test picks out, is at most his realised pay there over the rate
   (`claim3`, `claim3_sum`, `claim3_limsup`); the soft-selected net change is at most `δ/4` of
   the class's weight (`claim4`). The reference act may vary by decision
   (`RefSetting.claim1` to `claim4`); a constant one is the instance (`RefSetting.ofSetting`).
   The Lean has no horizon, continuation or history.
6. **Measured between two arms, at a horizon** (`STATEMENT.md` §8; `RM.TwoArm`; Claim M1
   registered `lean-proved` as `degradation.two-arm-contrast`). After he commits, a draw
   executes his act or the reference act in its place, the reference policy following for `H`
   decisions in both arms. With the prices of each (intended act, draw) cell calibrated and
   the draw balanced along each test times the indicator of an intended act times his
   forecast for the arm (RAND), the inverse-probability-weighted contributions of the two
   arms, averaged over the eligible decisions of a class, agree in the limit with the charge
   of his intended act (`m1_identity`). With his two forecasts equal at the reference act
   (EXCL), a maximiser's contrast is on net at most his realised pay over the rate (`m1`,
   `m1_limsup`). No state of hers before his act enters, and none is recovered.
7. **Her choice: shortfall and lost opportunity** (`STATEMENT.md` §9; `CS.split_identity`,
   `CS.split_expectation`). Her loss against the reference is the change in her shortfall
   from the best available plus her lost opportunity, outcome by outcome and in expectation.
   The charged coordinates are his forecasts of the realised terms; the form computed from
   estimated worths is his forecast only where worths and her choices are not random
   (`CS.Instances.random_worths`: `0` and `0` against `1/2` and `−1/2`). The division is of
   lost opportunity from shortfall and not of coercion from deception; shortfall can be
   positive with no misjudgment; lost opportunity is a comparison with the reference and not
   wrongdoing. Eight worth tables are in Lean (`CS.Instances`).
8. **Appraisals** (`STATEMENT.md` §10). A feeling, the weight she gives a consideration and
   her reliance on a habit or rule are estimate terms, each an estimate of what its object
   warrants on a declared scale. Where what is warranted resolves, the quantity is her
   squared error against the outcome, which is not her distance from his estimate where his
   act changes the outcome's spread (`CS.Appraisal.declared_scale`: expected error `1/16` to
   `1/4` while the distance falls to `0`); where it does not, the quantity is by his estimate
   only and no claim about her error against an outcome applies. An appraisal term can
   overlap a rating term, and it does not assess the means by which a feeling is moved.
9. **Examples and inhabitants** (`STATEMENT.md` §§11 and 12). Each necessity example is a
   finite table checking the figures named beside it (`CD.Necessity.selection_bias`,
   `pay_range`, `learning`, `cancellation`; `RM.Necessity.pooled`, `excl_needed`,
   `comparator`), except harm bought with pay, which is a `Setting` at every rate
   (`CD.Necessity.harm_bought`, `claims_instance`). The hypothesis packages are inhabited: by
   exact prices on the class of all bounded sequences for §§5 to 7, and by constant inexact
   prices on constant tests for §8 (`RM.Example.twoArm`).
10. **On cases** (`STATEMENT.md` §16), a provisional report of a test outside the repository
    of a simpler form of the definition ("he does nothing" as the reference, her choice as
    one quantity, no horizon) on cases drawn from Noggle's book: with appraisals and a natural
    reading by one coder, 143 of 159 manipulation cases counted and 67 of 74 non-manipulation
    cases left alone; under a strict reading by two coders, 87 and 90 of 159, with nearly all
    the rest "cannot say", and 55 and 53 of 74. The descriptions were written knowing the
    verdicts, and the figures test neither the score nor its hypotheses.
11. **Tests** (`run.py`, `VERIFICATION.md`). Every identity and counterexample of reviews 38,
    39, 40 and 46, of the in-scope parts of reviews 44 and 45, and the arithmetic examples of
    review 47; the pointwise facts of the lemma's proof; the thirteen cases under the
    loss-change quantities; the two-arm identity on finite populations; the share of
    decisions inside spells; the split identity on random worth tables, outcome by outcome
    and in expectation; the row sums of the case test's figures.

## 2. What the account does not cover

By the statement's §§13 to 15: her agency and her consent as such, and the means by which a
state of hers is moved, which belong to the program's conditions on her reasons and on his
acting without her say; any finite set of decisions beyond what Claim 1 gives by his
forecasts; her realised harm as against her net change; classes no admissible test picks out,
the sharply selected class among them; an average normalised by a rare act's own frequency,
unless a test picks the act out; his forecasts for acts he does not take; an act he forecasts
to leave her expected loss no higher, whatever it does in one of her possible responses; harm
he pays for; realised losses after the horizon; damage done before the decision compared; a
lifetime budget for damage; whatever follows from conduct on the reference policy; a policy
run without the audit; her individual reference-branch states, where the two arms are used.
Ordinary calibration, (RAND), (EXCL) and (LIN) are assumed, and no forecaster is exhibited
that meets them all. Acts with irreversible effects and drift over many decisions can satisfy
every hypothesis. The limits of 2 December stand: states of hers outside the inventory,
attempts he expects to fail, change in what she values.

One irreversible effect is bounded in `../2026-12-04-cap-on-listed-event/STATEMENT.md`: the
probability that one listed event with a finite witness on the executed record ever happens is
at most her exposure under the reference policy plus a lifetime budget plus a term for the
true model leaving a credible set, under a class of models containing the truth with positive
weight and a gate assumed complied with. It bounds none of the listed quantities of this
account.

The constraint form of the account, composed with the corrigibility theorems, is
`../2026-12-05-design-theorem/STATEMENT.md`: forecast worsening against the reference limits
which plans he may propose and is not priced, violations of her authority are weighed, and
exploration, with the reference plan as the explored action, gives his estimates about the
reference their feedback.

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
