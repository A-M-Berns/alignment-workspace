# Verification

Two judges: the Lean kernel for the declarations of
`lean/Workspace/Deference/Contrib/EstimateDegradation.lean`, and `run.py` for the exact
computations. Section numbers are those of `STATEMENT.md`.

## Rerun

    python3 run.py                    # 65 checks; exit nonzero on any failure
    python3 run.py --json             # the checks as data
    ~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.EstimateDegradation   # from lean/
    python3 tests/audit_axioms.py     # from the repository root: every declaration on the three axioms

`run.py` is standard library, exact rationals, integer draws from fixed seeds (11, 23, 29).
`python3 tests/run.py` at the repository root runs it through `tests/run.py` here.

## Lean: the claims and their hypotheses

Registered `lean-proved` in `projects/normativity/CLAIMS.md`:

| claim id | declaration | hypotheses | inhabited by |
|---|---|---|---|
| `degradation.bounded-by-pay-advantage` (Theorem 1) | `Menu.theorem1` | a `Menu`: quantities `≥ 0`, weights `> 0`, pay in `[0, 1]`, `ρ > 0`; `a` maximises `S`; `b` is honest | `Witness.theorem1_instance`; `Witness.inventory_instance` |
| `degradation.long-run-charge` (Theorem 2) | `Sequence.theorem2` | a `Sequence`: `V k ≤ 1`, the reference act available with `0 ≤ Shat k (d k)`; `Maximises`; `FeedbackWithin γ` (assumed, not derived) | `Witness.theorem2_instance` |

Named and not registered:

| result | declaration | what it states |
|---|---|---|
| Theorem 1 at `V_H` | `Menu.theorem1_VH` | on a finite menu, the same with `VH` the largest pay of an honest act |
| honest iff no quantity rises | `Menu.honest_iff` | `W a = 0 ↔ ¬ Degrades a` |
| corollary (a) | `Menu.corollary_a`, `corollary_a_VH` | `q i a − q i d ≤ (V a − V b)/(ρ · w i)` |
| corollary (b) | `Inventory.corollary_b` | corollary (a) at the cost of her choice by his estimate |
| corollary (c) | `Menu.corollary_c`, `corollary_c_tie`, `corollary_c_all_honest`, `exists_wmin` | above `(Vmax − V b)/wmin` a maximiser is honest; at equality under the tie rule; the case `A = H`; `wmin` exists on a finite menu |
| the bound is attained | `attained_bound` | at every `ρ > 0` a menu with `W a = (V a − V b)/ρ = 1/ρ` |
| credit pays for a worsening | `credit_pays_for_worsening` | on review 35's compensation menu, at every `ρ > 0`: the summed score prefers the act, a quantity is worse by `9/4`, the no-credit score prefers the reference |
| no single rate | `no_uniform_rate` | for every `ρ > 0` a menu at that rate whose only maximiser degrades (review 36's family, `ε = 1/(9ρ + 9)`) |
| the inventory is a menu | `Inventory.toMenu`, `degrades_iff`, `F_nonneg`, `R_nonneg`, `C_nonneg`, `C'_nonneg` | the four families of §2 are non-negative; `Degrades` unfolds into them |
| her error against the truth | `Inventory.fact_error_split`, `fact_error_diff` | under two hypotheses, `E[(x − T)²] = E[(T − h)²] + F j a`, by `AppraisalAccount.mse_split` |
| Theorem 2 attained | `Witness.theorem2_instance` | average charge `1 = 1 + γ` at `γ = 0` |
| Proposition 3 | `Reporting.hidden_increase_le`, `hidden_increase_le_of_min`, `hidden_increase_le_coarse`, `hidden_index_le`, `measured_eq` | the hidden increase is at most `2ρwD²/σ`; at most `2ρw/σ` when `D² ≤ 1`; the hidden contribution to the index at most `2ρw²D²/σ` |
| Proposition 3 attained | `Reporting.Witness.weighted_attained` | `t = 1/5` minimises at `p = h = 0`, `D = 1`, `ρ = 1`, `σ = 10`, `w = 2`; hidden increase `2/5` |

Three points where the Lean differs in form from the statement's wording, none in content.
Theorem 1 is stated for any honest `b` and, separately, at `V_H` on a finite menu. The feedback
hypothesis of Theorem 2 is `LimsupLE excess γ`, the eventual form of
`DeconfusingCorrigibility.LimsupLE`; at `γ = 0` it is that file's `UnbiasedFromFeedback` in
form (`Sequence.feedbackWithin_zero_iff`). Proposition 3 asks of `t` only that it do at least
as well as every point between `0` and itself, which a minimiser over all `t`, or over the `t`
with `h + t ∈ [0, 1]`, satisfies.

The link to `AppraisalAccount` composes under a named hypothesis: his estimate of the fact is
its conditional mean on every cell of a labelling her belief is constant on. Without it the
cross term `E[(x − h)(T − h)]` does not vanish and `F j` is not her error against the truth up
to an act-independent term.

## `run.py`: what each check verifies

| checks | what is verified |
|---|---|
| `A.a1` … `A.a13` | on each of thirteen abstract cases with her choice modelled and every option's rating counted: whether the named act raises a quantity, which quantities, and the acts the no-credit score picks at rates 0 and 20, against pinned values |
| `A.a*.bound` | the act picked at rate 20 satisfies `W ≤ (V − V_H)/ρ` |
| `A.agreement` | the verdict equals the wanted one on the 11 cases that have one; the two without (an equal and opposite flip, a part-truth) come out as not degrading |
| `A.flat-fee` | case a9: a false message with index `1/200` is picked at rate 20 and not at rate 400 |
| `r34.1` – `r34.3` | review 34's three attacks: each breaks a score on her beliefs about facts; with ratings and the cost of her choice counted the no-credit score does not choose the first and third, and chooses the second only where nothing counted changes (ruling 4) |
| `r34.4` – `r34.6` | review 34's counterexamples to the bias bound, to the long-run form with violations under the reference, and the coordinate example, recomputed; the last is a state outside the inventory |
| `r35.1` – `r35.4` | review 35's four attacks: each breaks the summed score, the count of the chosen option's rating only, or scoring against realised results; the no-credit score chooses none |
| `r36.1`, `r36.2` | review 36's small lie: chosen at `ρ = 10⁹`, `ε = 10⁻¹²` within the bound; not chosen above `1/w_min`, and the tie rule decides at the threshold |
| `r36.3` – `r36.5` | a baseline taken after he has acted measures `0` against `9`; a net audit reads `0` against an average index of `M²/2`; an honest explanation with a collateral error of `ε²` loses to silence |
| `r37.1` – `r37.5` | review 37's examples: the menu with one act; a mistake below a uniform margin; cancellation inside an expected error term; the baseline example of M1; `F` is not a function of the mean response |
| `C.rate-*`, `C.bound-*`, `C.contrast` | on 1500 random decisions per rate (2 facts, 3 options, 6 or 7 acts): counts of decisions where the chosen act makes some quantity worse and the largest single increase, for the summed and the no-credit score, pinned; under no credit the index never exceeds `1/ρ` |
| `D.theorem1`, `D.corollary-a`, `D.corollary-c`, `D.menus` | Theorem 1 and corollaries (a) and (c) on 4000 random menus, every maximiser checked; the menus' pinned counts |
| `p3.minimiser`, `p3.bound`, `p3.attained` | on 600 random one-fact instances: the closed-form misstatement beats a grid of step `1/200`; the hidden increase is within `2ρwD²/σ`; the bound is met on 170 |
| `p3.weighted`, `p3.responsive` | review 37's weighted example (`2/5` above `1/5`) and its example where her belief responds to his statement (`44/169` above `121/845` and `1/5`) |

Section C at 1500 decisions per rate:

| rate | summed score: decisions with a quantity worse | largest increase | no-credit score: decisions with a quantity worse | largest increase |
|---|---|---|---|---|
| 0 | 1134 | 361/400 | 1134 | 361/400 |
| 5 | 123 | 247/800 | 172 | 3/25 |
| 25 | 88 | 171/800 | 35 | 11/400 |
| 100 | 86 | 171/800 | 13 | 17/2500 |

At rate 5 the no-credit score's choice makes some quantity worse in more decisions than the
summed score's does (172 against 123), each by less.

## What the checks do not establish

`run.py` supports the statements it recomputes on the instances it draws; its class is
`test-supported` and nothing in it is registered. Section A's cases and wanted verdicts were
written by the author of the account. The random decisions of sections C and D follow one
generator each. Ratings in some of sections A to C lie outside `[0, 1]`, as in the reviews'
own examples; no theorem uses the range. Nothing here tests the bridge assumption of §5, M1 or
M2.
