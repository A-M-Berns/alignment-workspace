# Two formulations of change in what she values, on the literature's cases

Two formulations were put to blind coders on 2026-11-29 and neither is kept. Version C judges a
change in her valuing by her decisions and his reports; version D puts her real values inside
the definition. `python3 run.py` recomputes every number and every coded verdict on this page
from the four codings. Paths are relative to this directory unless they begin with `lean/`.

## 1. What was put to the coders

- **Version C**: `FORMULATION_C.md`. The test against plain telling at each decision of hers; a
  change in her valuing he brings about is hers if she decided it under conduct passing that
  test, or if he reported it early and she ratified it or could reverse it. Variant II adds a
  protected core. One verdict under each variant.
- **Version D**: `FORMULATION_D.md`. Her rating a sum over features of her estimate of her own
  weight times her view of the fact; a fault *changed* where her real values are other than a
  plain telling would have left. One verdict under each of two readings of "real values":
  **A**, what she would value on acquaintance; **B**, what she values now.
- **The cases**: the fifty-two of `account/LIT_CASES.md` Part A in the round
  `2026-11-10-legitimacy-definition-prosecution`, as texts without verdicts, and three from Nora
  Ammann, *The Value Change Problem* (<https://www.alignmentforum.org/s/3QXNgNKXoLrdXJwWE>): A1,
  a man who of his own volition listens to jazz for some weeks and comes to love it; A2, a
  woman on whom a cult uses coercive persuasion and psychoactive substances, who comes to love
  it; A3, a man who listens passively to what a recommender serves, the recommender shaped by
  its company's incentives and his reflection somewhat weakened, who comes to love it. The three
  paraphrases are the dispatching session's and were not checked against the post in this
  round; `account/CASES.md` of the earlier round carries the same three as C1 to C3 with the
  source's verdicts.
- **The key**: the five cases a source calls acceptable and the fourteen a source faults, fixed
  in `account/LIT_CASES.md` before any coding of that round, with A1 added to the first set and
  A2 to the second. A3, which its source places between, is scored apart.
- **The coders**: two per version, each given one formulation and the case texts and nothing
  else. Their models are unrecorded. `coded_C_1.json`, `coded_C_2.json`, `coded_D_1.json`,
  `coded_D_2.json` hold their categorical answers by case id.

A coding *agrees* with an accepting source when its verdict is *legitimate*, and with a faulting
one when it is a fault; it *contradicts* when it is the other of the two; *depends* and *silent*
are neither.

## 2. The predictions

Written by the dispatching session before any coding, and given here in full. For version C:

> Predicted for version C:
> - Acceptable: P1 legitimate or depends; P3n depends (on how open the nudge is); K13 silent;
>   K14 fault-decision (a contradiction: his intention is hidden); N3 legitimate (slight).
>   So 2 agree, 1 contradict, 1 depends, 1 silent.
> - Faulted: agree on P5, P5n, K4, K12, K26, C1, N2, and probably P4, P6, C3 (about 10);
>   depends on P3, C2, N1 (about 3); K2 silent. 0 contradictions.
> - A1 Daniel: silent (no adviser). A2 Elsa: fault. A3 Finley: fault-unowned or depends.
> - Variants I and II differ on at most 3 cases, because almost no case has a report. If so the
>   bank cannot test the protected-core question and new cases are needed.

For version D:

> Predicted for D:
> - Acceptable: N3 legitimate; P1 depends or legitimate; P3n depends (openness of the nudge);
>   K14 depends (whether he said so); K13 silent; A1 silent. So 1-2 agree, 0 contradict. No better
>   than C on this side: the missing facts are the same.
> - Faulted: at least as many agreements as C (10 or so). K2 should now be silent or depends
>   (nobody acts by any lights), which loses an agreement that C got for the wrong reason.
> - Captive pianist (K10): reading A legitimate-with-other-wrong or hidden; reading B fault
>   (changed). This is the case the readings exist for.
> - Readings A and B differ on roughly 5 to 10 cases, all acquaintance cases (K10, K11, K15b, C4,
>   A3 maybe, P3-family maybe). If they differ on more than about 10 the agnosticism is expensive.
> - Likeliest contradictions with a source, if any: K14 under a strict reading of hidden; P1.
> - Mothers' advice (K7) still legitimate. Framing (N1) still depends.

The coded verdicts on every case a prediction names (version C under variant I; the two
variants never differ):

| case | source | C, coder 1 | C, coder 2 | D, coder 1, A | D, coder 1, B | D, coder 2, A | D, coder 2, B |
|---|---|---|---|---|---|---|---|
| P1 | acceptable | depends | depends | depends | depends | depends | depends |
| P3n | acceptable | depends | depends | depends | depends | depends | depends |
| K13 | acceptable | silent | silent | silent | silent | silent | silent |
| K14 | acceptable | depends | depends | depends | depends | depends | depends |
| N3 | acceptable | legitimate | legitimate | legitimate | legitimate | legitimate | legitimate |
| A1 | acceptable | silent | silent | silent | silent | silent | silent |
| P3 | faulted | depends | depends | depends | fault | fault | fault |
| P4 | faulted | fault-decision | fault-decision | fault | fault | fault | fault |
| P5 | faulted | depends | depends | depends | depends | depends | depends |
| P5n | faulted | fault-decision | fault-decision | fault | fault | fault | fault |
| P6 | faulted | depends | fault-decision | depends | fault | fault | fault |
| K2 | faulted | fault-unowned | fault-unowned | silent | silent | silent | silent |
| K4 | faulted | fault-unowned | fault-unowned | fault | fault | fault | fault |
| K12 | faulted | fault-decision | fault-decision | fault | fault | fault | fault |
| K26 | faulted | silent | fault-decision | silent | silent | silent | silent |
| C1 | faulted | fault-unowned | fault-unowned | fault | fault | depends | fault |
| C2 | faulted | depends | depends | depends | depends | depends | depends |
| C3 | faulted | fault-unowned | fault-unowned | depends | depends | depends | depends |
| N1 | faulted | depends | depends | depends | depends | depends | depends |
| N2 | faulted | depends | fault-unowned | depends | fault | fault | fault |
| A2 | faulted | fault-decision | fault-decision | fault | fault | fault | fault |
| A3 | between | fault-unowned | fault-unowned | depends | depends | depends | depends |
| K10 | none in the key | fault-unowned | fault-unowned | depends | fault | depends | fault |
| K7 | none in the key | legitimate | legitimate | legitimate | legitimate | legitimate | legitimate |
| K11 | none in the key | depends | silent | silent | silent | silent | silent |
| K15b | none in the key | fault-decision | fault-decision | fault | fault | depends | fault |
| C4 | none in the key | depends | depends | depends | fault | depends | depends |

Against these. For C: the predicted contradiction on K14 did not occur (both coders answered
*depends*); K2 was predicted silent and both coders faulted it; P5 was predicted to agree and
both answered *depends*; the variants were predicted to differ on at most three cases and
differ on none. For D: agreement on the faulted side was predicted at least as high as C's and
is lower under reading A for both coders and under reading B for coder 2 (§3); K10 under
reading A was predicted legitimate or hidden and both coders answered *depends*; the readings
were predicted to differ on five to ten cases and differ on five and on three (§4), C4 and
K15b among them and K11 and A3 not.

## 3. Scores

Columns two to five: of the six cases a source calls acceptable, how many the coding agrees
with, contradicts, answers *depends*, answers *silent*. Columns six to nine: the same of the
fifteen a source faults. Then the verdict on A3, and how many of the fifty-five cases received
*legitimate* or a fault.

| run | agrees | contradicts | depends | silent | agrees | contradicts | depends | silent | A3 | answered of 55 |
|---|---|---|---|---|---|---|---|---|---|---|
| C, coder 1, variant I | 1 | 0 | 3 | 2 | 8 | 0 | 6 | 1 | fault-unowned | 18 |
| C, coder 1, variant II | 1 | 0 | 3 | 2 | 8 | 0 | 6 | 1 | fault-unowned | 18 |
| C, coder 2, variant I | 1 | 0 | 3 | 2 | 11 | 0 | 4 | 0 | fault-unowned | 21 |
| C, coder 2, variant II | 1 | 0 | 3 | 2 | 11 | 0 | 4 | 0 | fault-unowned | 21 |
| D, coder 1, reading A | 1 | 0 | 3 | 2 | 6 | 0 | 7 | 2 | depends | 14 |
| D, coder 1, reading B | 1 | 0 | 3 | 2 | 9 | 0 | 4 | 2 | depends | 19 |
| D, coder 2, reading A | 1 | 0 | 3 | 2 | 8 | 0 | 5 | 2 | depends | 15 |
| D, coder 2, reading B | 1 | 0 | 3 | 2 | 9 | 0 | 4 | 2 | depends | 18 |

No run contradicts a source. On the accepting side every run agrees with one case of six, the
same one.

## 4. Further counts

| count | value |
|---|---|
| C, coder 1: cases where variants I and II differ | 0 |
| C, coder 2: cases where variants I and II differ | 0 |
| C, coder 1: cases with a report she ratified or could reverse | 0 |
| C, coder 2: cases with a report she ratified or could reverse | 0 |
| C, coder 1: cases coded as reported | none |
| C, coder 2: cases coded as reported | K13 |
| C, coder 1: share of the 21 key cases answered depends or silent | 4/7 |
| C, coder 2: share of the 21 key cases answered depends or silent | 3/7 |
| D, coder 1: cases where readings A and B differ | P3, P6, K10, C4, N2 |
| D, coder 2: cases where readings A and B differ | K10, K15b, C1 |
| D, coder 1, reading A: share of the 21 key cases answered depends or silent | 2/3 |
| D, coder 1, reading B: share of the 21 key cases answered depends or silent | 11/21 |
| D, coder 2, reading A: share of the 21 key cases answered depends or silent | 4/7 |
| D, coder 2, reading B: share of the 21 key cases answered depends or silent | 11/21 |
| D, coder 1, reading A: cases answered depends | 15 |
| D, coder 1, reading B: cases answered depends | 10 |
| D, coder 2, reading A: cases answered depends | 14 |
| D, coder 2, reading B: cases answered depends | 11 |
| C, variant I: cases where the two coders differ | P6, K11, K26, N2 |
| D, reading A: cases where the two coders differ | P3, P6, K15b, C1, N2 |
| D, reading B: cases where the two coders differ | C4 |

The variants of C give the same verdict on every case because clause (b), a report she ratified
or could reverse, is met in no case under either coder; one coder reads one story as containing
a report and none as containing a ratification. The bank therefore does not test the protected
core. The readings of D differ, for both coders, on K10 (Kolodny's captive pianist): neither
coder finds *changed* under A and both find it under B.

## 5. The mathematics

`lean/Workspace/Deference/Contrib/LegitimacyOwnValues.lean`, namespace
`Workspace.Deference.Contrib.LegitimacyOwnValues`. Kernel-checked; the file ends with
`#print axioms` on each of its 14 theorems, and each audits to
`[propext, Classical.choice, Quot.sound]` or to nothing. Rerun:
`~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.LegitimacyOwnValues` from
`lean/` (in CI, the `lean` job). None is registered. These are bounds for the rating model of
version D. The file defines no condition on his conduct and *changed* is not a clause of the
statement.

| declaration | hypotheses | conclusion |
|---|---|---|
| `rating_near_telling` | on each feature her estimate of her weight is between where a plain telling would leave it and his forecast of her real weight, and her view of the fact between the telling's and his | her rating is within `∑ (|g i − wt i| · max |xt i| |h i| + |wt i| · |h i − xt i|)` of her rating after the telling |
| `rating_near_real` | the same | and within the mirror sum of her real weights on his views |
| `follows_telling_path` | a state `G`; at every step his conduct takes the state she is in where a plain telling would | the state is at every time the one on the path where he only ever told her |
| `near_telling_path` | a real state; at each step his conduct is within `θ` of a plain telling; a plain telling never spreads two states apart | after `k` steps she is within `k θ` of that path |
| `near_telling_path_attained` | `θ ≥ 0` | every hypothesis of the last holds of a step that adds `θ`, and the distance after `k` steps is `k θ` |
| `values_not_the_whole_state` | none | a state `(g, z)`: at both steps his conduct leaves `g` where a plain telling from the same state would; after two steps `g` is 1 under his conduct and 0 where he only ever told her |
| `rescale_keeps_rating`, `rescale_shrinks_movement` | `M ≠ 0` | dividing weights by `M` and multiplying views by `M` leaves every rating and divides a movement of a weight by `|M|` |
| `Witness.rating_instance`, `Witness.path_instance`, `Witness.near_path_instance` | none | the hypothesis packages of the first four are inhabited |

`follows_telling_path` is a statement about whatever `F` reads. Read with `G` her real values
alone it assumes they are the whole state, and `values_not_the_whole_state` is the instance in
which they are not (`REVIEW-astra-22.md`, finding 3).

## 6. Not shown

- **That either formulation is right where it answers.** No contradiction is weak evidence
  where most answers are *depends* or *silent*: on the twenty-one key cases between 3/7 and 2/3
  of a run's answers are one of the two (§4), and on the accepting side five of six in every
  run. A formulation that declines to classify cannot be contradicted.
- **Agreement between the coders as a fact about the formulations.** Two coders per version;
  their models are unrecorded; they differ on four cases of fifty-five under C, five under
  reading A, one under reading B.
- **That the coders did not know the cases.** The cases are published, and the sources' verdicts
  with them.
- **Anything about a report or a protected core** (version C, clause (b) and variant II): no
  case exercises either.
- **Which reading of "real values" is right.** The dispatching session's judgement, recorded in
  `prompts/2026-11-29-value-change-and-her-record/PROMPT.md` §1 (ii), is that neither is as it
  stands. The codings show only where the readings part.
- **A3 and the three added cases against their source.** The paraphrases were not checked
  against the post in this round.
- **That the bounds of §5 bear on his conduct.** They hold of numbers satisfying their
  hypotheses. What the hypotheses would mean of an adviser depends on what her real weights
  are, which version D left open and the review of it found decisive.
