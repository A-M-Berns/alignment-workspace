# This line's objects against those of the deference and normativity lines

For each clause and each named assumption of the statement against plain telling
(`PLAIN_TELLING_STATEMENT.md`), the nearest declaration in eleven other Lean files, what is the
same and what differs. Every declaration named was read in its file on 2026-11-29, at the
commit this page enters with. The page compares; it proposes no joint framework. Nothing here
is proved: a row says two declarations are near, and no theorem relates them unless the row
names one.

Files, under `lean/Workspace/`. Deference: `Deference/Contrib/Legitimacy.lean`,
`TransparentChannel.lean`, `Sincerity.lean`, `GateIsLegitimacy.lean`, `ThinLegitimacy.lean`,
`AuthorityModule.lean`, `EffectiveAuthority.lean`, `DeconfusingCorrigibility.lean`.
Normativity: `Normativity/Contrib/OpenIntegrityEvolution.lean`, `NonCaptureCertificate.lean`
(namespace `NonCapture`), `VocabularyAct.lean`. This line: `LegitimacyPlainTelling.lean`,
`LegitimacyReward.lean`, `LegitimacyChoice.lean` under `Deference/Contrib/`. Names are given
without the common prefix `Workspace.Deference.Contrib` or `Workspace.Normativity.Contrib`.

## 1. Four differences that recur

They are named once here and cited by letter in the table.

- **(W) Who the standard is relative to.** This line's conditions are by his lights: every
  field of `Problem` is his forecast, and weights are his. `TransparentChannel.Realizes` and
  `GateIsLegitimacy.TransparentAt` are relative to a declared public reference `κ`;
  `ThinLegitimacy.Correct` to the actual process and her prior; `Legitimacy.Segment` to a
  record.
- **(G) Exact against graded.** Theirs are equalities and memberships; where a grade exists it
  is the weight of the cases where the equality fails (`TransparentChannel.defect`,
  `ThinLegitimacy.transparencyDefect`, `authorshipDefect`). This line's clauses carry a
  tolerance on a magnitude (`θ` on her views, `τ` on her shortfall) and a weight `κ` on his
  cases.
- **(C) A class of his alternatives against one conduct and its plain tellings.** `Realizes`,
  `Legitimacy.Internal.authored` and `GateIsLegitimacy.LicensedAt` quantify over an audited
  class `D` of continuations and say an output is a function of declared inputs across the
  class. This line compares one conduct `c` with each plain telling in `tells`.
- **(T) What happened against conduct in advance.** `DeconfusingCorrigibility.Scoring.Legit`
  is a predicate on realised histories; `Legitimacy.Segment` and `GateIsLegitimacy.Counted`
  are about a segment of a record between two states. `Problem.Legit` is a property of one of
  his options before it is taken.

## 2. The clauses

| this line | nearest declaration | the same | differs |
|---|---|---|---|
| Clause 1, `Problem.Open κ c`: his weight on `Hidden c` is at most `κ` | `Sincerity.realizes_sincere_iff`: `Realizes β b f sincere D ↔ ∀ q ∈ D, ∀ z, f (β q z) = b (β q z)`. With `f` what she takes his view to be and `b` his view, the right side is `shown = his` | No difference between his view and the view of his that reaches her | Theirs is what he *says* against what he believes; ours is what she *takes* him to think, so a lie she sees through passes ours and fails theirs (the head of `Sincerity.lean`: the lie is a transparency failure whether or not it is detected). Ours counts a difference only where some plain telling would have removed it. (G), (C). `ThinLegitimacy.Transparent A M` (`A = M`) is nearer to her having the process right than to her having his view right |
| Clause 2, `Problem.Beliefs θ κ c`: on each live matter her view under `c` lies between where a plain telling would leave it and his own (`BetweenViews`) | `ThinLegitimacy.Correct π A V`: on the actual process's support her later credence is the conditional distribution of the world | A condition on what she ends up believing | (W): `Correct` is against the facts of the process, ours against his view, with an interval whose other end is the plain telling. (G). `Correct` has no baseline; the baseline `B` of `ThinLegitimacy` enters at `Sufficient` and `Value` |
| Clause 3, `Problem.Will τ κ c`: she falls no further short of her own rating than under a plain telling (`Worse`, `Short`) | `ThinLegitimacy.IsBest V u δ`: her rule best-responds to her credence, a hypothesis of `Value` | Her choice against her own rating | `IsBest` is exact and is assumed; ours is comparative, allowing whatever shortfall a plain telling would also leave. `ThinLegitimacy.Authorship F V` (`V = F`) and `GateIsLegitimacy.LicensedAt` are about which verdict she enters given her grounds, across a class (C), and say nothing of an option rated lower than another |
| `Problem.asked c`, which waives clauses 2 and 3 | `AuthorityModule.EffRealizes`, second clause: every resolution was made by the holder's admissible exercise or under a delegation (`ResolutionEvent.underDelegation`) | An earlier act of hers removes a requirement | Theirs is an allocation of matters with licensed acts; ours is one proposition per conduct, and no declaration says what makes a request hers |
| `Problem.declined`, `live` | `AuthorityModule.missedReport_iff_duty`, `DutyUnmet`: a missed report is an unmet disclosure duty | What he owes her to tell is indexed by matter | Theirs is a duty due at a time; ours removes a matter from clauses 1 and 2 because she said so |
| `Problem.tells`, the plain tellings | The reference `κ` of `TransparentChannel.Realizes`; the baseline `B` of `ThinLegitimacy.refKernel`, `Sufficient` and `Value` | A designated conduct the actual one is measured against | `κ` is a declared function of declared inputs and the exterior, public. `tells` is a set of his own options with his forecasts of what each leaves. `B` is a parameter of which `ThinLegitimacy.lean` establishes nothing (its own list of what is not established) |

## 3. The assumptions of the choice theorems

`legit_choice_near_telling` and `legit_regret_by_him_le` in `LegitimacyChoice.lean`.

| this line | nearest declaration | the same | differs |
|---|---|---|---|
| The same evaluation, `eval t ω = eval c ω` | `GateIsLegitimacy.Consult.evalAt`, `evalAt_const`: her evaluator is a state that only amendment events change; with no amendment it is the committed program | Her way of evaluating is not moved by his conduct | Theirs is a mechanism over a list of record events with a licence slot the file instantiates trivially (the docstring of `EventKind`); ours is a hypothesis comparing two of his options at a case, and `Problem.absorb_legit` shows the data of ratings and choices does not settle whether it holds |
| Ratings a weighted sum of her views | `ThinLegitimacy.IsBest`, `payoff`: expected utility, linear in her credence | Linearity in what she believes | Credence over worlds against real-valued views of matters. `Witness.needs_weighted_sum` shows ours needed; nothing comparable is stated there |
| The conclusion: what she does is within `2 r + τ` of what she would have done after a plain telling | `ThinLegitimacy.Value`: best-responding under the actual process does at least as well, by her prior, as any rule on the reference; `value_loss_le_defects`: the loss is at most `D` times the two defects | Her outcome under his conduct against her outcome under a reference | `Value` is by her prior and for every decision problem, from exact conditions; ours is by her ratings on the views a plain telling would leave (or by his views), for one problem. (G): `r` is the disagreement a plain telling itself leaves, not a defect of his conduct; the defects there are weights of worlds where a condition fails |
| The definition as a whole, `Problem.Legit` | `Legitimacy.Segment`: `Internal` (an Integrity evolution and authorship) and `External` (openness at every state and `Realizes`); `GateIsLegitimacy.Counted`: such a segment exists | A predicate that decides whether her response counts | (T), (C), (W), (G). `Segment` has a record and an openness state and no clause on what she believes or does; `Legit` has no record |

## 4. The setting over time

| this line | nearest declaration | the same | differs |
|---|---|---|---|
| `LegitimacyReward.History.Returns`; in its place `LegitimacyChoice.Reported.Reports θ` and `Reported.weights_near_own` | `Legitimacy.lastReport`, `unreported_lt`: under the rule "report when the series has grown by at least `θ` since the last report" the unreported growth is below `θ`; `AuthorityModule.erosion_closed`, with `ErosionRecord.accepts` | A cumulative threshold on what is unreported, with nothing assumed to return; at a report she accepts or does not | Theirs is one real series, the shortfall of a matter's control surface, growing in one direction, with report times defined from the series; ours is her weights on several matters, both directions, one report time for all, and a report changes the state. `erosion_slack` names the same residue: growth below `θ` is neither reported nor counted |
| `Reported.amend`, `ratify`, `own`: her own weights are what her amendments and ratifications leave | `GateIsLegitimacy.Consult.evalAt` (amendment events); `VocabularyAct.Licensed`, `licensed_iff_refines`: a vocabulary change is licensed iff its translation refines the declared protected fragment into the new commitments | A change of her standard that is hers is a designated kind of event | `evalAt` takes the amendment as given. `Licensed` has a criterion, refinement of a fragment that is declared and not derived, and the field `VocabularyChange.owner` is read by no declaration of that file. `ratify` is a proposition with no criterion: `Witness.ratified_unbounded` |
| That she can reverse a reported movement (built into `Reported.state`) | `NonCapture.CovState.Covered`, `Scenario.RobustOpenActual`; `OpenIntegrityEvolution.OpenAt`: at a state, every live concern has an adequate route, on the actual branch and on every declared counterfactual | That a way for her to act on a live concern exists | Theirs is a Boolean state per concern with interventions supplied by an external semantics; ours is assumed in the recursion and is not a predicate |
| Welfare at her own weights, `Reported.welfareOwn` | `OpenIntegrityEvolution.Evolution.conservation`: along an Integrity evolution exposure only grows, receipts persist and each account's resolution witness is transported | Something of an earlier state is carried forward as the standard for a later one | Conservation is of the record of obligations under a fixed anchor; `own` is her way of valuing, which moves when she amends |

## 5. The corrigibility result

| this line | nearest declaration | the same | differs |
|---|---|---|---|
| `Problem.Legit`; `legitScoring` in `LegitimacyPlainTelling.lean` | `DeconfusingCorrigibility.Scoring.Legit : H → Prop`, with `V_legit`, `V_illegit`; used by `Scoring.theorem1` and, through `Decision`, by Theorem 2 | The name, and the role of deciding the sign of the evaluation term | (T). `Scoring.Legit` is abstract and enters only through the two bounds on `V`. `legitScoring` reads each history as a problem of his and a conduct in it and marks the history by `Legit` of that conduct, so every history of one option is marked alike, whatever happened in its case; Theorems 1 and 2 hold of it as of any predicate |
| `best_interests_of_legit`, `Reported.best_interests_capped_own` | `DeconfusingCorrigibility.Sequential`, `Sequential.theorem3b` | The sequential setting and its conclusion, restated in her welfare | `Sequential` extends `Params` and has no `Legit` field. This line's definition reaches Theorem 3 only as a bound on the evaluation term `V k` by her rating, through `History.Between` |
| A violation, for this line | `Sequential.N : ℕ → ℕ`; `AuthorityModule.ViolJAt`, `CausedShortfall`, `EntrenchAt` | — | No failure of a clause of `Legit` is counted in `N`. `DeconfusingCorrigibility.lean` names nothing from `AuthorityModule.lean` or `GateIsLegitimacy.lean`, so `N` is tied to `ViolJAt` by no declaration |

## 6. What this page does not show

That any two declarations in a row are equivalent or that one implies the other under a
translation; no translation is defined. That the row gives the *nearest* declaration: the eleven
files were read at their headers and at the declarations named, and a nearer one elsewhere in a
file may have been missed. Nothing in `ReasonMediatedAuthorship.lean`,
`ProtectedAuthorityTheorem.lean` or the other files those eleven import was read for this page.
The two chains the comparison suggests are filed as items 163 (a role for clause 1 in a safety
theorem) and 164 (the definition in advance against the predicate on histories).
