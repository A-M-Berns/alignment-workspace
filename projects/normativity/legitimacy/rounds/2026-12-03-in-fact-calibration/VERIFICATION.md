# Verification

Two judges: the Lean kernel for the declarations of
`lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`, `ReferenceMeasurement.lean` and
`ChoiceSplit.lean` beside it, and `run.py` for the exact computations. Section numbers are
those of `STATEMENT.md`. Declaration names are relative to the namespace
`Workspace.Deference.Contrib.CalibratedDegradation`; those written `RM.` are relative to
`Workspace.Deference.Contrib.ReferenceMeasurement` and those written `CS.` to
`Workspace.Deference.Contrib.ChoiceSplit`.

## Rerun

    python3 run.py                    # 110 checks; exit nonzero on any failure
    python3 run.py --json             # the checks as data
    ~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.ReferenceMeasurement    # from lean/; builds it and CalibratedDegradation
    ~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.ChoiceSplit             # from lean/
    python3 tests/audit_axioms.py     # from the repository root: every declaration on the three axioms

`run.py` is standard library, exact rationals, integer draws from fixed seeds (1, 7, 11, 40,
44, 46, 47).
`python3 tests/run.py` at the repository root runs it through `tests/run.py` here.

## Lean: the claims and their hypotheses

Registered `lean-proved` in `projects/normativity/CLAIMS.md`:

| claim id | declaration | hypotheses | inhabited by |
|---|---|---|---|
| `degradation.selection-lemma` (section 6) | `selection` | `Tests T`: tests have values in `[0, 1]`. `ActPrices T act π`: each `π a ∈ [0, 1]` and `Calibrated T (π a) (ind act a)`. `Priced T act π Y`: `\|Y k\| ≤ 1`; joint prices `ζ a ∈ [−1, 1]` with `Calibrated T (ζ a) (ind act a · Y)`; `ClosedUnder T (π a) (ζ a)`; forecasts `f a ∈ [−1, 1]`, each act's either `clip (ζ a/π a)` where `π a > 0` or equal to `Y` whenever the act is taken. A test `u` with `Diverges u`. No hypothesis on `act : ℕ → A`. | the fields `prices`, `pay`, `loss`, `viol` of `Necessity.harm`; `Necessity.claims_instance` |
| `degradation.realised-net-change` (Claim 3) | `Setting.claim3` | a `Setting`: a test class containing the constant `1`; `ρ > 0`, `lam ≥ 0`, weights `> 0`; `V k ∈ [0, 1]`, `N k ≥ 0`; `ActPrices` and a `Priced` outcome for each quantity, for pay and for violations; `e i d k = 0`, `N̂ d k = 0`; pay and violation forecasts `≥ 0` at every act and decision. `Maximises`. A test `u` with `Diverges u`. | `Necessity.harm` at every `ρ > 0`, with `Necessity.harm_bought` its `Maximises`; `Necessity.claims_instance` |

| `degradation.two-arm-contrast` (Claim M1) | `RM.TwoArm.m1` | a `RM.TwoArm`: a test class; `0 < η ≤ 1`, `ρ > 0`, weights `> 0`; `V k ∈ [0, 1]`; `ActPrices` for the `(intended act, arm)` cells and a `Priced` loss `Y i` for each quantity, cell by cell, with forecasts `≥ 0` (calibration arm by arm); `ActPrices` and a `Priced` pay by intended act, pay forecasts `≥ 0`; `rand` (RAND): for each quantity, test `u`, intended act `a` and arm `b ≠ off`, `RM.Balanced η arm b (u · 1{int = a} · f (a, b))`; `excl` (EXCL): `f (ref k, zero) k = f (ref k, one) k`; the reference act available. `Maximises`. A test `u` with `Diverges u`. | `RM.Example.twoArm` at every `ρ > 0`, with constant prices exact at no decision; `RM.Example.twoArm_instance` |

Ordinary calibration is the fields `ActPrices.cal` and `Priced.cal`: hypotheses, derived from
nothing. (RAND) and (EXCL) are the fields `RM.TwoArm.rand` and `excl`: hypotheses.

Named and not registered:

| result | declaration | what it states |
|---|---|---|
| the consequence of calibration used throughout | `Calibrated.dominated`, `smallO_dominated` | for a test `q ≤ u` with `Diverges u` and bounded residuals, the residual sum is `o(psum u)` |
| the selection lemma, one act | `selection_act`, `Priced.selection_act` | `Σ v · I · (f − D) = o(psum u)` for a test `v ≤ u`; the reference act under its convention contributes `0` |
| the mass below the cutoff | `rare_mass` | `Σ v · (1 − c_η(π)) · I ≤ 2η · psum u + o(psum u)` |
| through a Lipschitz function of the forecast | `selection_soft`, `Priced.selection_soft_act` | `Σ u · h(f) · (f − Y) = o(psum u)` on the act taken |
| the functions of the prices are Lipschitz with values in `[0, 1]` | `rampG_lip`, `rampG'_lip`, `oneSubCut_lip`, `cutG_lip`, `clipRatio_lip`, and the `_mem` lemmas | the ramp of `ζ − π` and of `−ζ − π`; one minus the cutoff; the cutoff times a Lipschitz function of the clipped ratio |
| Claim 1 | `Setting.claim1`, `claim1_ref` | `ρ·Ŵ + lam·N̂ ≤ V̂ − V̂(b)` against an available act with index and forecast violations `0`; `≤ V̂ ≤ 1` against the reference act |
| Claim 2 | `Setting.feedback`, `claim2`, `claim2_pay`, `score_residual` | `Sequence.FeedbackWithin 0` for `Setting.toSequence`; `LimsupLE charge (1 + 0)` by `Sequence.theorem2`; the long-run average of `ρ·W + lam·N − V` is at most `0` |
| Claim 3, other forms | `claim3_bound`, `claim3_limsup`, `claim3_sum`, `claim3_sum_bound` | the bound `1/ρ`; as a `LimsupLE` of ratios; the weighted sum of the quantities |
| Claim 4 | `Setting.claim4`, `claim4_limsup` | `Σ u · (1 − s_δ(e i)) · D i ≤ (δ/4) · psum u + o(psum u)` |
| the covariance identities | `LossChange.dF_eq`, `dR_eq` | no hypothesis: the forecast change is the increase of `F j` (of `R o`) less twice `E[(x(a) − x(d))(X − h)]` |
| the identity with the base inventory | `LossChange.dF_eq_increase`, `dR_eq_increase`, `dC_eq_increase`, `dC'_eq_increase`, `lossChange_eq_increase`, `degrades_iff` | with her responses under the act and the reference act not random and his estimates the means of the outcomes, each loss-change forecast is the increase of the base quantity, and degrading is `Menu.Degrades` |
| unconditional unbiasedness is not enough | `Necessity.selection_bias` | the two-state table of section 11: each act's forecast error sums to `0` over the states, the act forecast at `−1/10` maximises in each, its realised change is `1`; no sequence of decisions, price or calibration |
| the pay forecast's range | `Necessity.pay_range` | the scores, the failed inequalities of Claims 1 and 3 (the second as literal arithmetic), and the repair; not that every residual is `0`, and not Claim 2 |
| letting her learn the outcome | `Necessity.learning` | `F` rises by `1/4`; `dF = −1/4`; his estimate is the mean of the outcome |
| cancellation inside one quantity | `Necessity.cancellation` | `D ∈ {−1/4, 3/4}`, forecast `0`, charge `0`, forecast of the positive part `3/16` |
| harm bought with pay | `Necessity.harm`, `harm_bought`, `claims_instance` | at every `ρ > 0` a `Setting` with `Maximises`, scores `1/2` and `0`, exact forecasts, `D = 1` at every decision; Claims 2 to 4 on it along the constant test with `δ = 1`; Claim 1 on it is not stated; `D` is a constant sequence, with no options |
| the relabelled setting (sections 5 and 7) | `RM.cell`, `RM.RefSetting`, `RM.RefSetting.toSetting`, `toSetting_maximises` | with `ref : ℕ → A`, the `Setting` over the cells `Option A` whose fixed reference act is `none`; a maximiser of the one is a maximiser of the other |
| Claims 1 to 4 against a reference act that varies by decision | `RM.RefSetting.claim1`, `claim1_ref`, `feedback`, `claim2`, `claim2_pay`, `claim3`, `claim3_bound`, `claim3_limsup`, `claim3_sum`, `claim3_sum_bound`, `claim4`, `claim4_limsup` | each is the claim of the same name applied to `toSetting`; `claim1_ref` is `ρ·Ŵ + lam·N̂ ≤ V̂ − V̂(ref k) ≤ V̂ ≤ 1` |
| a fixed reference act as the instance | `RM.RefSetting.ofSetting`, `ofSetting_Shat`, `ofSetting_maximises`, `RM.ref_instance` | a `Setting` with reference act `d` gives a `RefSetting` with `ref = fun _ => d` and the same scores; the inhabitant is `Necessity.harm` carried over, with Claim 3 applied |
| (RAND) along one weighting | `RM.Balanced` | where the weight of `q` diverges, `Σ q · (1{arm = b} − η/2) = o(Σ q)` |
| one arm; the two-arm identity | `RM.arm_mean`, `RM.two_arm_identity`, `RM.TwoArm.m1_identity` | `Σ u · ((2/η)·1{arm = b}·Y − f (int k, b)) = o(psum u)`; `Σ u · (contrast − e (int k)) = o(psum u)`; (EXCL) is not a hypothesis |
| Claim 1 in a `TwoArm` | `RM.TwoArm.e_ref`, `What_ref`, `p1` | by (EXCL) the charge and the index at the reference act are `0`; `ρ·Ŵ ≤ V̂ − V̂(ref k) ≤ V̂` at his intended act |
| Claim M1, other forms | `RM.TwoArm.m1_bound`, `m1_limsup` | the bound `1/ρ`; as a `LimsupLE` of ratios |
| the constant tests | `RM.Example.constTests`, `constTests_tests`, `constTests_closed` | the constant sequences in `[0, 1]`; closed in the sense of `ClosedUnder` for constant prices |
| the inhabitant with inexact prices | `RM.Example.twoArm`, `twoArm_instance` | `η = 1`, arms alternating, her loss `3/4` and `1/4`, prices `1/2`, `3/8`, `1/8`; `Maximises`; charge `1/2` at every decision; contrast `3/2` at even decisions and `−1/2` at odd ones; Claim M1 along the constant test |
| pooled calibration does not suffice | `RM.Necessity.pooled` | the two-type table of section 8.3: the averages of the four prices, the forecast of the cell that occurs, the forecast contrast `1/3`; the measured contrast `0` as literal arithmetic; no calibration along a class of tests |
| (EXCL) is needed for the bound | `RM.Necessity.excl_needed` | one act, her loss `1` in arm 0 and `0` in arm 1, over one draw of each arm: the two ratios `1` and `0`, the contrast `1`, the difference of the ratios not `0`; no limit |
| the comparator | `RM.Necessity.comparator` | over the `H ≥ 1` decisions after the act (the spell less its first decision), three loss sequences given as definitions: `1` against "then his policy" and `H` against "then the reference policy" |
| the split (section 9) | `CS.best`, `shortfall`, `lostOpportunity`, `loss`, `CS.split_identity`, `shortfall_nonneg`, `split_values` | for finite nonempty types of options under the reference act and under his act, which need not be the same: `loss = (shortfall ua ca − shortfall us cs) + lostOpportunity us ua`; `0 ≤ shortfall`; the three terms where a best option under each act is named. No other hypothesis; the instances inhabit it |
| the split in expectation (section 9) | `CS.split_expectation` | for a finite type of outcomes weighted by any `μ`, with worths and choices depending on the outcome: the expectation of her loss is the expectation of her shortfall under his act less that under the reference act, plus the expectation of her lost opportunity |
| the estimated-worth form against his forecast of the realised split (section 9) | `CS.Instances.fair`, `flipW`, `random_worths` | reference worths `(1/2, 1/2)`, worths `(1, 0)` or `(0, 1)` of equal weight under his act, the first option taken: every estimated worth `1/2`; estimated-worth shortfall change `0` and lost opportunity `0`; expected realised shortfall change `1/2`, expected realised lost opportunity `−1/2`, expected loss `0` |
| the worth tables of section 9 | `CS.Instances.lie`, `threat`, `bluff`, `offer_taken`, `both`, `removed`, `forced`, `offer_mistaken` | each row of the table: her loss, her shortfall under each act and her lost opportunity; for `offer_taken` both positive parts are `0`; for `removed` the options under his act are a one-element type; for `forced` her ratings equal the worths, as a hypothesis, and every rating error is `0`; no rating appears in the others, and the row names are labels |
| an appraisal's two measures (section 10) | `CS.Appraisal.scaleT`, `declared_scale`; `distance_error_part` | on the declared scale `[0, 1]`: his mean estimate under his act is `1/2`; her distance from it falls from `1/16` to `0`; her expected squared error against the outcome rises from `1/16` to `1/4`. `distance_error_part` is the same with outcome `±2`, outside the scale: `1` to `0` and `1` to `4` |

What the Lean does not say: section 5's efficient computability of tests, their timing and
their countability (a test class is any predicate closed under multiplication by every
Lipschitz `[0, 1]`-valued function of the two prices, which is more closure than section 5's
class has; that the proofs use only the multipliers section 5 lists is read from the proofs);
the assumption (LIN) of section 2.4 outside the finite weighting of `LossChange`; a horizon,
a continuation or a history (`RefSetting.D` is a given sequence); that any finite table is an
instance of a `Setting`, a `Priced` or a `TwoArm`; that ordinary calibration holds of any forecaster; the
failure of the sharp selection and the existence of hovering prices (probabilistic existence
arguments); the constraint on the prices of an act he does not take (section 6, last
paragraph); any link between the outcome sequences of a `Setting` and the loss-change
forecasts of an inventory; that a reference policy is declared in advance, is a function of the
recorded history and does not depend on his choice (`ref` is a sequence beside `act`); that the
sequences `Y i` of a `TwoArm` are her losses under the conduct the draw selects with the
reference policy following; the protocol's eligible decisions and spells (the index of a
`TwoArm` is the eligible decisions); a violations term in a `TwoArm`; any bound on what
accumulates; the fifth condition on a reference policy; any link between the definitions of
`CS` and the quantities of a `Setting` or a `TwoArm` (an appraisal, her shortfall and her lost
opportunity enter those as further indices `i`, with outcomes that are data); which worth
table is coercion and which deception.

## `run.py`: what each check verifies

**A. The thirteen cases (14 checks).** `A.a1` to `A.a13`: for each case of the 2 December
runner, each fact's outcome is `1` with probability his estimate and each option's realised
worth is `1` with probability his estimate, independently; his forecast of the realised change
in her loss on every quantity is computed by enumerating the outcomes and compared exactly
with the increase of the 2 December quantity; the verdict is compared with the one that runner
pins, and the index at unit weights with its index. `A.agreement`: 13 of 13. Her states in
these cases are not random, so agreement is what `lossChange_eq_increase` gives; the check is
that the cases were carried over and computed consistently, not independent evidence.

**B. Sections 2.4, 3, 7, 11 and review 38 (16 checks).** `id.covariance`, `id.nonrandom`,
`id.spread`: the two forecast identities and the independence from the spread of worth, on
1500 random laws each. `learn.fact`, `r38.rating`, `r38.noise`, `r38.cancel`: the examples of
sections 2.4 and 3 and of the reply's answer 4. `r38.selection`, `r38.selection.priced`: the
table of answer 2, and the forecast that prices equal to the realised quantities give in it.
`r38.sharp`, `r38.sharp.lipschitz`: the two branches of one decision of the construction of
answer 3 and the residual of a test continuous at that scale; the almost-sure limit is not
recomputed. `r38.harm`: answer 5 at four rates. `soft.bounds`, `soft.attained`, `r38.soft`: the
two inequalities for the ramp, attainment of `δ/4`, and the example of answer 6.
`claim3.algebra`: the chain of Claim 3 on random finite sequences with the residual sums
carried as explicit terms.

**C. The proof of the selection lemma (11 checks).** `lemma.decomposition`, `lemma.second`,
`lemma.split`, `lemma.cutoff`, `lemma.clip`, `lemma.products`, `lemma.rest`: each pointwise
fact, on 20000 random prices. `lemma.lipschitz.ratio`, `lemma.lipschitz.products`,
`lemma.lipschitz.ramp`: the Lipschitz constants the Lean file proves, on 20000 pairs of
prices. `lemma.soft.rest`: the bound on the omitted part of the soft form.

**D. Review 39 (9 checks).** `r39.payrange`, `r39.payrange.repair`: the counterexample of
answer 5 and its repair. `r39.threshold`, `r39.threshold.constant`, `r39.threshold.scale`: the
residuals of answer 2 under the rule "take `a` iff `π < 1/2`". `r39.claim4`: the bound on the
part of Claim 4 the cutoff omits. `r39.untaken`, `r39.rare`, `r39.reference`: the three
remaining numerical remarks of answers 5 and 6; each is one line of arithmetic restated, and
verifies no more than that the numbers are as written.

**E. Review 40 (12 checks).** `r40.excl`, `r40.identity.unimposed`: answer 1's example by
enumerating the two draws, with the charge imposed and as computed. `r40.comparator`,
`r40.comparator.draws`: the competence model of the brief's section 4 simulated for
`H = 1..12` under the two continuations, and with later attempts replaced at rate `ε` by
enumerating the draws for `H = 1..7`. `r40.earlier`, `r40.beyond`: the two limits of answer 2 on
the same model. `r40.drift`: answer 3's correction of the drift figure. `r40.level`: answer 3's
level charge, which the statement does not use. `baseline.before_after`: the example of
section 8.4. `r40.present`, `r40.finite`, `r40.episodes`: one line of arithmetic each, restated.

**F. Review 44, in scope (10 checks).** `r44.p1`: the chain of Claim 1 against a reference act
at a random position, on 4000 random menus. `r44.every`, `r44.hidden`, `r44.uncharged`: the
examples of answer 6. `r44.pooled`, `r44.pooled.separated`: the two-type table, and what a test
separating the types finds. `r44.spells`: the stationary law of a decision's position and the
two shares, for five pairs `(η, H)`. `r44.audit`: answer 5's example. `flag`, `flag.dispatch`:
the two-decision example of section 8.3 item 3, and the dispatch's wording of it, which gives
`0`. Out of scope and in no check: the gate (answer 3), the declared policy's queue and
instructions (answer 1), the gate's interaction with the audit beyond `r44.audit`.

**G. Two arms and cells (5 checks).** `twoarm.identity`: Claim M1's identity in expectation, on
300 random finite populations with an independent draw and exact cell prices.
`twoarm.dependent`: a draw balanced in frequency that depends on the unit. `twoarm.alternating`:
the numbers of `RM.Example.twoArm` over one period. `ref.cells`: the cells partition.
`ref.cells.calibration`: prices by act calibrated along the constant tests whose cell prices
are not.

**H. The split, appraisals, the fifth condition (20 checks).** `split.identity`,
`split.nonneg`, `split.unchanged`, `split.arms`: the identity, the ranges, the case of worths he
does not change, and lost opportunity as a difference between the arms of one loss, on 5000
random worth tables whose options under the two acts may differ. `split.instances`,
`split.offer`: the eight rows of section 9's table. `split.reference_worths`: limit 16.
`split.yield`, `split.already`: the two remaining examples of `intake/scratch/split_checks.py`.
`r46.exaggerated`, `r46.unnoticed`, `r46.access`, `r46.forced`, `r46.refusal`: the worth tables
of review 46's answers 1 to 3. `r46.variance.identity`, `r46.variance`: expected error as
distance plus variance on 2000 random laws, and the example in which the two part.
`r46.double`, `r46.means`, `r46.registers`: the three appraisal examples of section 10.
`r45.labels`: the two examples of section 2.1's condition 5.

**I. Review 47, the comparator's window, the case test (13 checks).** `r47.random_worths`: the
table of section 9 in which the split computed from estimated worths gives `0` and `0` and his
forecast of the realised split gives `1/2` and `−1/2`. `r47.split.expectation`: the identity in
every outcome and in expectation on 3000 random finite laws, and agreement of the two forms
where worths and choices are not random. `r47.appraisal`: section 10's example on the declared
scale. `r47.payclip`, `r47.optionset`, `r47.hover`, `r47.transient`, `r47.neither`: the
arithmetic examples of the reply's sections 1 and 3 (the pay clip at `π = 1`, `ζ = −1`; the
best option removed; a rule under which prices need not hover; a loss at the decision of his
act averaged over the spell; when neither choice term is charged). `r47.window`: the
comparator's figures over the `H` decisions after the act and as averages over the whole
spell. `cases.figures`, `cases.kinds`, `cases.agreement`, `cases.monotone`: the figures of
section 16 — the row sums, the kinds, the proportions and the agreement over the 233 cases
with a definite verdict, and that adding a tracked family cannot lower a count under fixed
judgments while the reported non-manipulation count falls from 11 to 6. They are arithmetic on
reported figures; the cases are outside the repository and no check recomputes a coding.

Not recomputed by any check: the limit of the sharp-selection construction; the existence of
prices meeting ordinary calibration under a discontinuous rule; any limit of Claim M1 along a
sequence (the checks of G are expectations over finite populations and sums over one period). The float simulation of
`intake/scratch/selection_lemma_checks.py` is exploration and is in no check.

## Not established

`STATEMENT.md` sections 13 and 16, and the report's sections on what was not shown.
