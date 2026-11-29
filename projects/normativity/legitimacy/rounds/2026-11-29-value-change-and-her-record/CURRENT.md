# Change in what she values: where it stands (2026-11-29)

The statement of legitimacy is `account/PLAIN_TELLING_STATEMENT.md` of the round
`2026-11-10-legitimacy-definition-prosecution`, with `Problem.Legit` in
`lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean`. It is silent on change in what
she values (`Problem.absorb_legit`). The maintainer's positions on what it lacks are the entry
`2026-11-29--value-change-positions` of `DECISIONS.md`. Paths are relative to this directory
unless they begin with `lean/`, `prompts/` or `DECISIONS.md`. Nothing here is registered.

## 1. Tried and not kept

| formulation | test | what it fell to | where |
|---|---|---|---|
| **Version C**, a rule by decision and report: the test against plain telling at each decision of hers; a change in her valuing is hers if she decided it under conduct passing that test, or he reported it early and she ratified it or could reverse it; a variant with a protected core | two blind coders, fifty-five cases | no source contradicted; agrees with one of six cases a source accepts and with 8 and 11 of fifteen a source faults; the report clause and the protected core are exercised by no case, so the bank tests neither | `FORMULATION_C.md`, `CASE_TESTS.md` |
| **Version D**, her real values inside the definition: her rating her estimate of her own weights on her views; a fault where her real values are other than a plain telling would have left | two blind coders, the same cases, under two readings of "real values"; an outside review | no source contradicted; the readings part on five and three cases. The review: an undefined quantity decides the verdict; two plain tellings that leave different values make every unasked conduct fail; the result over time reads her current real values as the whole state; the waiver by asking has no conditions; tolerances have no unit; the new fault is an addition to the account of manipulation as influence by way of a mistake, not an instance of it. Each checked by an exact instance | `FORMULATION_D.md`, `CASE_TESTS.md`, `REVIEW-astra-22.md`, `lean/Workspace/Deference/Contrib/LegitimacyOwnValues.lean` |

The arithmetic of version D is kept as bounds on numbers
(`CASE_TESTS.md` §5); `values_not_the_whole_state` is the instance against reading the result
over time as a guarantee.

## 2. A proposal: her record

Her real values as the holding of her assessed past (`HER_RECORD.md`;
`lean/Workspace/Deference/Contrib/LegitimacyRecord.lean`). On six abstract cases the holding
says what an account of real values should on four, and on two it cannot tell a change of heart
from a capture. Each weakness the dispatch lists is a theorem or an instance: a ground of a kind
never outweighed permits any decision at any strength (`new_kind_permits`); the order of
decisions fixes the holding; her verdicts are bound only where her past speaks; the holding
gives no magnitudes, and some rationalizable records are decided by no additive weighting;
nothing is ever overruled; a record with a cycle has no holding and nothing nearest to one.

## 3. The join, tested

A ground admissible when it entered under conduct that satisfied the statement; a change hers
when every ground it cites is admissible and her record stays rationalizable (`JOIN.md`;
`lean/Workspace/Deference/Contrib/LegitimacyAdmissible.lean`).

- **Its first consequence is false as worded.** Conduct satisfying `Legit 0 0 0` can leave her
  doing what her record forbids where a plain telling would not (`Witness.one_moved`, one view
  moved toward his). The nearest true statement is `Decision.permitted_of_legit`, with an
  instance for each of four hypotheses.
- **The criterion as worded** separates a reversal on an induced ground from one on a ground
  reached under conduct satisfying the statement, which the holding alone does not. It
  reproduces none of positions 3 to 5 in full; a test on the ground alone reproduces 4 and 5
  and is the working form (`DECISIONS.md`, `2026-11-29--value-change-and-her-record-round`,
  (3)).
- **Outside it**: a change of heart that cites nothing new (item 165); who records a ground
  and its kind (item 166); his choice of which decisions she faces (item 167).

## 4. Standing of each part

| part | standing | carried by |
|---|---|---|
| `Problem.Legit` | unchanged | the earlier round |
| version C, version D as accounts | living note: tried and not kept | §1 |
| the bounds of version D on numbers | open: kernel-checked, unregistered | `LegitimacyOwnValues.lean` |
| her record as her real values | open: a proposal | §2 |
| the first consequence as worded | open: refuted by kernel-checked instances, unregistered | §3 |
| `Decision.permitted_of_legit` | open: kernel-checked, unregistered | §3 |
| the criterion | open | §3; items 165 to 167 |

No component is closed: no declaration of this round is registered.
