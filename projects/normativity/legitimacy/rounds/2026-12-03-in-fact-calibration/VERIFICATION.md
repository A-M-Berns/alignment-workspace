# Verification

Two judges: the Lean kernel for the declarations of
`lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`, and `run.py` for the exact
computations. Section numbers are those of `STATEMENT.md`. Declaration names are relative to
the namespace `Workspace.Deference.Contrib.CalibratedDegradation`.

## Rerun

    python3 run.py                    # 50 checks; exit nonzero on any failure
    python3 run.py --json             # the checks as data
    ~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.CalibratedDegradation   # from lean/
    python3 tests/audit_axioms.py     # from the repository root: every declaration on the three axioms

`run.py` is standard library, exact rationals, integer draws from fixed seeds (1, 7, 11).
`python3 tests/run.py` at the repository root runs it through `tests/run.py` here.

## Lean: the claims and their hypotheses

Registered `lean-proved` in `projects/normativity/CLAIMS.md`:

| claim id | declaration | hypotheses | inhabited by |
|---|---|---|---|
| `degradation.selection-lemma` (section 6) | `selection` | `Tests T`: tests have values in `[0, 1]`. `ActPrices T act π`: each `π a ∈ [0, 1]` and `Calibrated T (π a) (ind act a)`. `Priced T act π Y`: `\|Y k\| ≤ 1`; joint prices `ζ a ∈ [−1, 1]` with `Calibrated T (ζ a) (ind act a · Y)`; `ClosedUnder T (π a) (ζ a)`; forecasts `f a ∈ [−1, 1]`, each act's either `clip (ζ a/π a)` where `π a > 0` or equal to `Y` whenever the act is taken. A test `u` with `Diverges u`. No hypothesis on `act : ℕ → A`. | the fields `prices`, `pay`, `loss`, `viol` of `Necessity.harm`; `Necessity.claims_instance` |
| `degradation.realised-net-change` (Claim 3) | `Setting.claim3` | a `Setting`: a test class containing the constant `1`; `ρ > 0`, `lam ≥ 0`, weights `> 0`; `V k ∈ [0, 1]`, `N k ≥ 0`; `ActPrices` and a `Priced` outcome for each quantity, for pay and for violations; `e i d k = 0`, `N̂ d k = 0`; pay and violation forecasts `≥ 0` at every act and decision. `Maximises`. A test `u` with `Diverges u`. | `Necessity.harm` at every `ρ > 0`, with `Necessity.harm_bought` its `Maximises`; `Necessity.claims_instance` |

Ordinary calibration is the fields `ActPrices.cal` and `Priced.cal`: hypotheses, derived from
nothing.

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
| unconditional unbiasedness is not enough | `Necessity.selection_bias` | the two-state table of section 8 |
| the pay forecast's range | `Necessity.pay_range` | the scores, the two failed inequalities, and the repair |
| letting her learn the outcome | `Necessity.learning` | `F` rises by `1/4`; `dF = −1/4`; his estimate is the mean of the outcome |
| cancellation inside one quantity | `Necessity.cancellation` | `D ∈ {−1/4, 3/4}`, forecast `0`, charge `0`, forecast of the positive part `3/16` |
| harm bought with pay | `Necessity.harm`, `harm_bought` | at every `ρ > 0` a `Setting` with `Maximises`, scores `1/2` and `0`, exact forecasts, `D = 1` at every decision |

What the Lean does not say: section 5's efficient computability of tests (a test class is any
predicate with the closure properties); that ordinary calibration holds of any forecaster; the
failure of the sharp selection and the existence of hovering prices (probabilistic existence
arguments); the constraint on the prices of an act he does not take (section 6, last
paragraph); any link between the outcome sequences of a `Setting` and the loss-change
forecasts of an inventory.

## `run.py`: what each check verifies

**A. The thirteen cases (14 checks).** `A.a1` to `A.a13`: for each case of the 2 December
runner, each fact's outcome is `1` with probability his estimate and each option's realised
worth is `1` with probability his estimate, independently; his forecast of the realised change
in her loss on every quantity is computed by enumerating the outcomes and compared exactly
with the increase of the 2 December quantity; the verdict is compared with the one that runner
pins, and the index at unit weights with its index. `A.agreement`: 13 of 13. Her states in
these cases are not random, so agreement is what `lossChange_eq_increase` gives; the check is
that the cases were carried over and computed consistently, not independent evidence.

**B. Sections 2, 3, 7, 8 and review 38 (16 checks).** `id.covariance`, `id.nonrandom`,
`id.spread`: the two forecast identities and the independence from the spread of worth, on
1500 random laws each. `learn.fact`, `r38.rating`, `r38.noise`, `r38.cancel`: the examples of
section 2 and 3 and of the reply's answer 4. `r38.selection`, `r38.selection.priced`: the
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

Not recomputed by any check: the limit of the sharp-selection construction; the existence of
prices meeting ordinary calibration under a discontinuous rule. The float simulation of
`intake/scratch/selection_lemma_checks.py` is exploration and is in no check.

## Not established

`STATEMENT.md` section 12, and the report's section on what was not shown.
