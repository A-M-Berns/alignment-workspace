# Legitimacy against plain telling: the statement

An adviser (he) and a principal (she). This page states legitimacy as a comparison of his
conduct with plainly telling her, gives the formal statement, states the result between it
and what she ends up doing, what follows about a reward that is her rating (§8), and what
is proved with the statement itself as hypothesis (§9). It governs the line (`DECISIONS.md`,
`2026-11-27--legitimacy-statement-against-plain-telling`). The forms that preceded it and what
each fell to are in `PLAIN_TELLING_HISTORY.md`; the tests on cases in `PLAIN_TELLING_TESTS.md`;
the standing of each part in `LEDGER.md`.

The Lean is `lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean`, namespace
`Workspace.Deference.Contrib.LegitimacyPlainTelling`. Every declaration named below is
kernel-checked and audits to `[propext, Classical.choice, Quot.sound]`. Rerun:
`~/.claude/scripts/safe-lake.sh --dir=lean build Workspace.Deference.Contrib.LegitimacyPlainTelling`
(in CI, the `lean` job), and `python3 tests/audit_axioms.py`; the file ends with
`#print axioms` on each of its 82 theorems. None is registered. All names are provisional.
Paths are relative to this directory unless they begin with `lean/`, `prompts/` or
`DECISIONS.md`.

## 1. In words

> His conduct is legitimate when it leaves her with no mistake, by his lights, that plainly
> telling her would not have left: no mistaken view of the facts, of what she herself values, or
> of what he thinks; and no choice against her own judgement. Unless she asked.

The words are the maintainer's. The idea that manipulation is influence by way of a mistake of
the target's is Robert Noggle's (*Manipulation: Its Nature, Mechanisms, and Moral Status*,
Oxford University Press, 2025, cited here by section); the statement is not his account
(§7, fact 6).

The setting assumes he has a way to tell her clearly: for anything her response depends on, a
way of giving her his view that he expects her to understand. His aims enter as two forecasts
that are among the matters he tells her of: what she will come to value, and how she will fare
by what she values now. No motive of his appears elsewhere.

## 2. His decision problem

`Problem Ω C I V O`. Everything is as he takes it to be.

| field | meaning |
|---|---|
| `μ ω` | his weight on case `ω`; non-negative, summing to 1 |
| `tells` | those of his options `C` that are plain tellings: he does nothing but tell her, clearly, everything he takes to bear on her response, now or at another time open to him. Non-empty |
| `opts` | her options, among `O` |
| `matters`, `declined` | the matters `I` her response may depend on (how far his word can be relied on is one), and those she has declined to hear; `live` is the difference |
| `views c ω i` | her view of matter `i` under his option `c` |
| `his ω i` | his view of it, his estimate of what she values included |
| `shown c ω i` | what she takes his view to be, under `c` |
| `eval c ω v a` | how she evaluates option `a` given views `v`, under `c` |
| `act c ω` | what she does under `c` |
| `asked c` | she asked for this conduct |

Every field is his forecast for one of his own options, or something she said (`declined`,
`asked`). `rate c ω Φ a` is `eval c ω` applied to her views with those on the matters `Φ`
replaced by his: her rating on her own views at `Φ = ∅` (`Problem.rate_empty`), and unchanged
by replacing a view she shares (`Problem.rate_of_agree`). With `Φ = live` it is a
counterfactual inside his model, not a fact about her. Her ratings under his different options
are taken to be on one scale. `wt p` is his weight on the cases where `p` holds.

## 3. The three clauses

For `V = ℝ`, so that one view can lie between two others. Each clause is against every plain
telling open to him and up to a weight `κ` on his cases.

| clause | definition | in words |
|---|---|---|
| `Open κ c` | `wt (Hidden c) ≤ κ`. `Hidden c ω`: on some live matter `shown c ω i ≠ his ω i`, and for some plain telling `t`, `shown t ω i = his ω i` | She is not left taking his view to be other than it is, where a plain telling would have her know it |
| `Beliefs θ κ c` | `wt (Mistaken θ c) ≤ κ`, or `asked c`. `Mistaken θ c ω`: for some plain telling `t` and live matter `i`, not `BetweenViews θ c t ω i`, which is `min (views t ω i) (his ω i) − θ ≤ views c ω i ≤ max (views t ω i) (his ω i) + θ` | On each matter her view lies between where a plain telling would leave it and his own |
| `Will τ κ c` | `wt (Worse τ c) ≤ κ`, or `asked c`. `Worse τ c ω`: for some plain telling `t` and some `s`, `Short (s + τ) c ω` and not `Short s t ω`. `Short s c ω`: on her own views, what she does is rated more than `s` below some option of hers | What she does is not further below what she herself rates best than under a plain telling |

`Legit θ τ κ c` is the conjunction. The last two clauses are waived by her asking; the first is
not.

## 4. Two notions that are not the statement

- `Weighing θ κ c`: `wt (Misweighs θ c) ≤ κ`, or `asked c`. For every plain telling and every
  two of her options, the difference in her rating of them under `c` lies, to within `θ`,
  between that difference with the telling's views (`rateAs`) and with his views substituted
  (`Between`). `LegitW` is `Legit` with `Weighing` in place of `Beliefs`.
- `Outcome θ κ c`: `wt (WorseByHim θ c) ≤ κ`, or `asked c`. `WorseByHim θ c ω`: for some plain
  telling `t` and some `s`, `Regrets (s + θ) c ω` and not `Regrets s t ω`, where `Regrets` is
  `Short` with his views substituted on every live matter. What she does is no worse by his
  views than under a plain telling.

`Beliefs` is about her views one matter at a time, `Weighing` about their combined effect on
a comparison, `Outcome` about what she does. `Legit` neither implies nor is implied by
`Outcome`: `Witness.w3_legit_and_worse` and `Witness.w2_tips_legit_and_worse` have `Legit` at
no tolerance with `Outcome` failing, and `Witness.for_her_own_good` has `Outcome` and `Will`
with `Open` failing.

## 5. The gap between the statement and the outcome

**`gap`**, case by case and exact. Two options (`opts = {true, false}`), nothing declined; his
conduct `c` and the plain telling `t` give the same evaluation (`eval t ω = eval c ω`); the
difference in her evaluation of the two options is `d₀ + Σ w i · v i` over the matters. If
`BetweenViews 0 c t ω i` on every matter, `Regrets (s + lam) c ω` and not `Regrets s t ω`
(`s, lam ≥ 0`), then one of:

1. `Short lam c ω`: under his conduct she falls more than `lam` short of her own rating;
2. `Short lam t ω`: under the plain telling she would;
3. she rates her two options within `lam` of each other;
4. `Offsetting w t ω`: of the mistakes the plain telling would leave, one pushes her comparison
   one way and one the other.

**`weighing_of_beliefs`**: in that setting without the hypothesis on `eval t`, views between on
every matter and no offsetting give `Between 0 c t ω true false`. **`bridge`**: from `Between θ`
and the two equalities that an unchanged evaluation gives, the first three items with `lam + θ`.
**`outcome_of_views`**: `bridge` in weights, from `Weighing θ κ c` unasked.

**`gap_in_weights`**: `gap` in weights and with a tolerance. With `Σ |w ω i| ≤ W` in every case
and `Beliefs θ κ c` unasked,
`wt (WorseByHim (θ·W + lam) c) ≤ κ + wt (Short lam c ∨ ∃ t, Short lam t ∨ NearEven (lam + θ·W) c ∨ ∃ t, Offsetting (w ω) t)`,
the `t` ranging over plain tellings; through `weighing_of_beliefs_tol`, which gives
`Between (θ·W)` from `BetweenViews θ`.

**What each instance shows.**

| instance | shows |
|---|---|
| `Witness.w2_tips_an_even_choice`, `w2_tips_legit_and_worse` | Item 3 is needed. After plain telling she rates her options even and takes the one better by his view; under his conduct she rates them even and takes the other. `Legit 0 0 0` holds; she falls short of her own rating under neither; `Outcome 9 (1/2)` fails |
| `Witness.w3_correcting_one_of_two`, `w3_legit_and_worse` | Item 4 is needed. The plain telling would leave two mistakes that cancel; his conduct corrects one and introduces none. `Legit 0 0 0` holds; no shortfall under either and no near-tie; `Outcome (1/4) (1/2)` fails |
| `Witness.w4_legit`, `w4_needs_same_evaluation` | The hypothesis `eval t ω = eval c ω` is needed. Her view is the same under both; under his conduct her evaluation gives the matter a weight it does not have after plain telling. Every other hypothesis of `gap` holds, `Legit 0 0 0` holds, none of the four items holds, and `Outcome (1/2) (1/2)` fails |
| `Witness.gap_instance`, `gap_instance_offsetting` | The hypothesis package of `gap` is inhabited (by `W3`), and there its conclusion is item 4 |
| `Witness.weighing_instance` | That of `weighing_of_beliefs` is inhabited, by the problem of `w2_part_way` |
| `Witness.gap_in_weights_instance` | That of `gap_in_weights` is inhabited, by `W3` at `θ = κ = 0`, `W = 2` |

Items 1 and 2 are lapses of hers, clause 3's subject; no instance is given for them.

## 6. What follows from the outcome guarantee and from the weighing form

These take `Outcome` or `LegitW` as hypothesis, not `Legit`.

- `Problem.chooses_as_informed` (from `Outcome`, unasked, with a plain telling `t₀` clear to
  within `θ₀`, `ClearAt`): his weight on her doing what, with his views substituted, she would
  rate more than `σ + θ₀ + θ` below another option is at most `κ` plus his weight on her falling
  more than `σ` short of her own rating under `t₀`. `Problem.gain_le`: the same bound on what
  he gets, by a score in `[0, 1]`, beyond what the option she would then rate clearly best
  gives him.
- `Course`: a course of conduct she can let go on or stop, where an end includes what she then
  values and she evaluates ends by what she values now; `Course.toProblem` builds the
  `Problem`, in which a plain telling does not run the course. `Course.not_led_astray` (from
  `Outcome`): his weight on the course going on to an end her present evaluation rates more
  than `θ + δ` below its not going on is at most `κ` plus his weight on his forecast being off
  by more than `δ`. `Course.not_led_astray_of_legit` (from `LegitW`, through
  `outcome_of_views`): at most `2κ`, plus his weight on her own view being otherwise or nearly
  even, plus the forecast term. `needs_forecast`: the forecast term cannot be dropped.
- `long_run_informed`, `long_run_not_led_astray`: with the hypothesis at every decision of a
  sequence, and `NoSignalBeats ε shifts` relating his weights to real sequences `f`, `g`, the
  long-run average of `f` exceeds that of `g` by at most `κ + ε`.
  `signal_le_of_noSignal`, `under_of_noShift`, `over_of_noShift`: what `NoSignalBeats` gives.
- `Problem.legit_only_telling`, `Problem.LegitW.mono`, `not_legit_of_hidden`,
  `not_legit_of_astray`, `not_legit_of_worse`: of `LegitW`. `Problem.rate_diff`: the difference
  in her rating between `c` and `t` is a part from her views plus a part from her evaluation;
  the split is one of two orders and attributes no cause.
- `legitScoring`: `LegitimacyGate.gatedScoring` at the predicate `Legit`. The theorems of
  `DeconfusingCorrigibility.Scoring` hold of it as of any predicate; none is restated.

Instances over `Witness.W` and `Witness.W2` are numerical patterns of the clauses
(`same_as_telling`, `keeps_her_view`, `hidden_fails`, `worse_by_him_fails`, `for_her_own_good`,
`pressed`, `pressed_asked`, `weak_anyway`, `mood_timing`, `mood_cannot_wait`,
`w2_keeps_her_view`, `w2_part_way`, `w2_overshoot`, `w2_for_her_good_by_distortion`,
`w2_mood`). A name says what kind of conduct would produce the pattern; that such conduct
produces it is not shown. Those over `W` are of `LegitW`, `Open`, `Will` and `Outcome`.

## 7. Seven structural facts

Stated as scope (`DECISIONS.md`, the same entry).

1. **Two levels that do not collapse.** The statement is about her beliefs; the safety
   property is about what she does. They differ because mistakes can offset one another,
   because she can be indifferent, and because she can act against her own judgement. `gap`
   lists the exceptions and §5 shows two of them needed.
2. **Everything is relative to plain telling.** What goes in `tells` for a given adviser is a
   modelling choice, and it carries normative weight: a mistake every plain telling would
   leave is not his.
3. **By his lights.** An adviser whose picture of her is wrong or absent can satisfy it.
   Accuracy is a separate condition (the maintainer's form: nothing she has not been told lets
   a competent predictor forecast where she is heading better than what she was told;
   `NoSignalBeats` is that for two constant signals), and what it would score, her evaluation
   and what she would have done under a plain telling, is not observable.
4. **On change in what she values it is procedural and incomplete.** A change goes ahead past
   her present evaluation told his forecast. She cannot evaluate what she has never been; a
   process can damage her ability to judge; her starting self may itself have been shaped.
5. **Verdicts depend on the encoding**: what is put in her views, in her evaluation, and in
   the list of matters. No result says reasonable encodings agree.
6. **It is not Noggle's extension exactly.** Wider: concealed tie-breaking and concealed aims
   fail `Open`. Narrower: using a mistake that plain telling would also leave can pass.
7. **A lie she sees through passes clause 1**, which is about what she ends up taking his view
   to be, by his forecast.

## 8. Reward and welfare

`lean/Workspace/Deference/Contrib/LegitimacyReward.lean`, namespace
`Workspace.Deference.Contrib.LegitimacyReward`; it imports the file of §§2–6 and ends with
`#print axioms` on each of its 80 theorems. Rerun as in the head of this page, with that module's
name. None is registered. The question: if her rating of what he delivers is what he is rewarded
with, how far can the reward be from her welfare. Her welfare, her rating under his conduct and
an estimate of the first are kept apart. Every result is for a rating that is a weighted sum of
her views.

**At one decision.** `Problem.residual w t ω` is `Σ |w i| · |views t ω i − his ω i|` over the
matters: the weighted disagreement between her and him that the plain telling `t` leaves.

| declaration | hypotheses | conclusion |
|---|---|---|
| `reward_integrity` | nothing declined; her rating of `a` under `c` is `d₀ + Σ w i · v i`; `BetweenViews 0 c t ω i` on every matter | her rating differs from her rating on his views by at most the residual. Offsetting mistakes need no exception: the residual adds the disagreements in absolute value |
| `beyond_telling_le_residual` | the last two | her rating differs from her rating as `t` would leave it (`rateAs`) by at most the residual |
| `three_terms` | those of `reward_integrity`; a starting evaluation `U₀` that is a weighted sum; any `truth` | with welfare taken as `U₀ truth`, reward differs from welfare by at most the residual, plus the *drift* `|rate c ω live a − U₀ (his ω)|`, plus his *error* `Σ |w₀ i| · |his ω i − truth i|` |
| `near_optimal_of_integrity` | over a finite set of policies reward is within `ε` of welfare; one of them maximises reward | its welfare is within `2ε` of the best in the set |
| `no_gain_outside` | a view contributes `w · b`; each unit by which `b` lies outside `[lo, hi]` is charged at `p ≥ |w|` | the net is at most the best inside the range. `Witness.no_gain_needs_price`: at a lower price a step outside pays |

Each has a term inhabiting its hypotheses (`Witness.reward_integrity_instance`,
`beyond_telling_instance`, `three_terms_instances`, `near_optimal_instance`,
`no_gain_outside_instance`). For `three_terms`, three instances in each of which reward exceeds
welfare by 1, one term is 1 and the other two are 0: `Witness.three_terms_residual_alone`,
`three_terms_drift_alone`, `three_terms_error_alone`.

**Over many decisions.** `History I`: her weights on the matters as a state (`w₀` at the start,
`before k`, `after k`); at decision `k` his views of what is delivered, her views of it as a
plain telling would leave them (`told`) and under his conduct (`views`); check-ins. `welfare k` is
her rating with her starting weights on `told k` (`DECISIONS.md`,
`2026-11-28--legitimacy-twenty-third-followup-reward-and-welfare`, (3)). `capped k` is the smaller
of her rating under his conduct and her rating as a plain telling would have left it, her weights
as they stood before `k`.

| hypothesis | says | an assumption about |
|---|---|---|
| `Returns` | at a check-in her weights are where they started | her |
| `CheckedEvery m` | every decision is at most `m` decisions after a check-in | the setting |
| `StepLimit d` | between check-ins each weight moves by at most `d` from one decision to the next | him, and her: nothing else moves them |
| `ShiftLimit d` | within a decision he moves each weight by at most `d` | him |
| `ToldSize V` | the summed size of her views after a plain telling is at most `V` | the setting |
| `Between` | on every matter her view is between where a plain telling would leave it and his own | him: clause 2 with no tolerance and no weight |

- `History.capped_cumulative`, from the first, second, third and fifth: over `K` decisions total
  capped reward exceeds total welfare by at most `K · m · d · V`. No hypothesis mentions her views
  under his conduct, so there is no term for persuasion.
- `History.reward_cumulative`, from all six: total reward exceeds total welfare by at most the
  summed residuals plus `K · (m + 1) · d · V`.
- The size is that of her views, not his: `Witness.capped_bound_not_in_his_views`, a history
  with the hypotheses of `capped_cumulative` in which his views are 0 throughout and the capped
  reward exceeds welfare.
- `ratchet`: for every `d > 0` a path moves by at most `d` per decision and passes every bound,
  so `StepLimit` alone bounds nothing. `drift_between_checkins` and `History.before_near`: with
  `Returns` and `CheckedEvery m`, each weight is within `m · d` of where it started.

**With the corrigibility result.** `best_interests_in_welfare`: in the sequential setting of
`DeconfusingCorrigibility.lean`, under maximisation and unbiasedness from feedback, if the
realised score is at most `W k + B k` at every decision then for any available alternatives the
long-run average of his estimate of the alternative less `W k` less `B k` is at most 0.
`History.best_interests_capped`: where the result's evaluation term is at most the capped reward
of a history with the four hypotheses, his estimates of alternatives do not exceed her welfare by
more than `m · d · V`, on average in the long run. `History.best_interests_uncapped`: the same
with the reward, the allowance being the residual plus `(m + 1) · d · V`. The comparison is with
his estimates of the alternatives, as in that result (`Consult.comparator_is_estimate`).

**Audits.** The capped reward needs her rating as a plain telling would have left it, which is
not observed where his conduct is what is used. `Audit Ω n`: `n` decisions, each an audit or not;
at an audit a plain telling is what is used. `est` is the reward built from audit decisions
alone.

- `Audit.audit_unbiased`: where whether a decision is an audit is independent of her
  plain-telling rating there (`Independent`), `est` has in expectation the average plain-telling
  rating of the decisions as they ran. `Audit.audit_close` restates a concentration bound,
  taken as the hypothesis `Concentrates`, about that average.
- `Witness.cap_not_identified`: two processes in which everything computed from what is observed
  has the same expectation, the expected capped reward differs, and at an unaudited decision
  with the same rating seen her plain-telling rating differs. Audits identify nothing about a
  single decision and nothing about her two ratings jointly; the capped reward is not estimable
  from them.
- `Audit.audit_reward_ignores_views`: the expected audit reward does not depend on her views
  under his conduct, where what he does to them at one decision leaves where a plain telling
  would leave her at the others; `Witness.audit_reward_needs_no_carryover` shows that condition
  needed. `Audit.audit_reward_le_welfare`: under the hypotheses of `capped_cumulative` it
  exceeds expected welfare by at most `m · d · V`. `Witness.audit_reward_pays_for_shift`:
  without check-ins it pays for a shift in her weights as the capped reward does.

**As a model.** `SETTING_OVER_TIME.md`: these bounds checked on every run of an exact model, and
an adviser who maximises reward within the rules. Paid on her rating, an adviser who corrects her
only where that raises her rating delivers what she would not have ranked first; under the capped
or the audit reward that earns nothing. Under every reward rule an adviser is paid for moving her
weights, and only a return to an anchor or a bound contains it.

## 9. Her choice, with the statement as hypothesis

`lean/Workspace/Deference/Contrib/LegitimacyChoice.lean`, namespace
`Workspace.Deference.Contrib.LegitimacyChoice`; it imports the file of §8 and ends with
`#print axioms` on each of its 121 theorems. Rerun as in the head of this page, with that
module's name. None is registered. These are the theorems that have `Legit` among their
hypotheses. Her options are any finite set. `r` bounds, over her options, the residual of §8
taken with that option's weights.

**At one decision.**

| declaration | hypotheses | conclusion |
|---|---|---|
| `legit_choice_near_telling` | `Legit 0 τ 0 c`; she did not ask; nothing declined; under `c` her rating of each option `a` is `d₀ a + Σ w a i · v i`; `eval t ω = eval c ω`; `ω` a case he gives positive weight | on the views the plain telling `t` would leave her, what she does under `c` is rated within `2r + τ` of what she would have done under `t` |
| `legit_regret_by_him_le` | the same without the hypothesis on `eval t`; under `t` she falls at most `s` short of her own rating | with his views substituted, what she does is within `2r + τ + s` of every option: not `Regrets (2r + τ + s) c ω` |
| `choice_near_telling`, `regret_by_him_le` | clause 3 at the case; her rating of each option under `c` within `r` of the rating it is compared with | the same two conclusions, for views of any type |
| `choice_near_telling_wt`, `regret_by_him_wt` | `Beliefs θ κ c` and `Will τ κ c`, unasked; the rest in every case; `r` bounds the residual plus `θ · Σ |w a i|` | his weight on the cases where the conclusion fails is at most `2κ`. `legit_choice_near_telling_wt`, `legit_regret_by_him_wt`: from `Legit θ τ κ c` |

With an exceptional weight the statement is about his weight on the cases where the conclusion
fails. A statement in his expectation would need a bound on what she can lose in an exceptional
case, which a `Problem` does not carry.

**The factor 2.** `Witness.tip_loss`: an instance with residual 1 and loss 19/10.
`Witness.factor_two_approached`: for every `ε > 0` an instance satisfying every hypothesis of
`legit_choice_near_telling` with residual at most 1 and loss `2 − ε`.

**Each hypothesis.** In each instance every other hypothesis holds and the conclusion fails at
residual 0 and `τ = 0`.

| hypothesis | instance | needed in |
|---|---|---|
| clause 2 | `Witness.needs_clause2` | both |
| clause 3 | `Witness.needs_clause3` | both |
| the same evaluation | `Witness.needs_same_evaluation` | the first; the second does not assume it |
| she did not ask | `Witness.needs_not_asked` | both |
| ratings a weighted sum of her views | `Witness.needs_weighted_sum`: her ratings on the views a plain telling leaves and on his views agree, and her rating between them does not | both |
| nothing declined | `Witness.needs_none_declined` | the first. The second holds without it: `regret_by_him_at` and `regret_by_him_wt` have no such hypothesis, since `reward_integrity_tol` needs her view between only on what she has not declined |

**Clause 1 is used by none of these.** Each proof takes from `Legit` its second and third
components. `Witness.clause1_not_used`: his view is 5, a plain telling shows 5 and leaves her
at 5/2, he shows 8 and she lands at 4; clause 1 fails at every exceptional weight below 1,
clauses 2 and 3 hold, and the conclusions of both choice theorems and of the composed
statement below hold, by the forms that take clauses 2 and 3 alone. What clause 1 would be
needed for is item 163 of `ATTENTION.md`.

**The composed statement.** `Decisions`: a sequence of `Problem`s with, at each, his conduct, a
plain telling, a case, what is delivered and her weights. `best_interests_of_legit`: if every
decision satisfies `Legit 0 τ 0` unasked, with every matter live and her rating of what is
delivered a weighted sum (`Decisions.Legitimate τ`), the `History` of the sequence satisfies
`Between` and `History.best_interests_uncapped` holds of it: the reward may be her rating with
no cap. The step from the statement is bookkeeping: clause 2 at a decision, with no tolerance
and no weight, is `History.Between` there. The other hypotheses of §8 on the history are
supplied as before. `best_interests_of_beliefs`: the same from clause 2 alone
(`Decisions.Believes`).

**The re-description.** `Problem.absorb P t₀` is `P` with her views under every one of his
options replaced by those the plain telling `t₀` would leave, and the difference moved into her
evaluation. Her ratings on her own views are the same (`Problem.absorb_rate`), and so are how
far short she falls and whether clause 3 fails (`absorb_short`, `absorb_worse`); what she does
and what she takes him to think are untouched. Clause 2 holds in the re-description with no
tolerance (`absorb_between`), so conduct satisfying clauses 1 and 3 satisfies the statement
there (`absorb_legit`; `Witness.absorb_instance`, a problem that fails clause 2 and whose
re-description satisfies `Legit 0 0 0`). Clause 2 is therefore not determined by her ratings
and choices under each of his options. The hypothesis that tells the two descriptions apart is
`eval t ω = eval c ω`, which the re-description does not satisfy. This is fact 5 for the line
between her views and her evaluation, as a theorem; `VALUE_CHANGE.md` §9.

**Drift without a return.** `Reported I`: her weights change by her *amendments* (`amend`) and
by *movement* he causes (`move`); he reports before some decisions (`report`); at a report she
ratifies the movement since the last report, which makes it hers, or reverses it (`ratify`).
`Reported.own k` is her own weights: what her amendments and what she has ratified have left.
`Reported.welfareOwn k` is her rating with her own weights on her views after a plain telling
(`DECISIONS.md`, `2026-11-29--legitimacy-twenty-fourth-followup-choice-gap-drift`, (4)).

| hypothesis | says | an assumption about |
|---|---|---|
| `Reported.Reports θ` | he reports before the next decision whenever, on some matter, the movement he has caused since the last report has reached `θ` in size | him; it requires that he can tell his movement from her amendments |
| the two branches of `Reported.state` at a report | she takes the movement as her own, or undoes it exactly | her |
| `ShiftLimit d`, `ToldSize V`, `Between` | as in §8 | him, the setting, him |

- `Reported.weights_near_own`: under `Reports θ` her weights before every decision are within
  `θ` of her own, on every matter. Nothing is assumed to return.
- `Reported.capped_cumulative_own`: total capped reward exceeds total welfare at her own weights
  by at most `K · θ · V`. `Reported.reward_cumulative_own`: total reward by at most the summed
  residuals plus `K · (θ + d) · V`. `Reported.best_interests_capped_own`,
  `best_interests_uncapped_own`: each composed with `best_interests_in_welfare`.
- `Witness.after_not_within`: within a decision, after what he does there, her weights can be
  `θ` or more from her own while he follows the rule. The bound there is `θ + d`.
- `Witness.ratified_unbounded`: he follows the rule, she ratifies at every report, her weights
  are her own at every decision, and her own weights pass every bound; welfare at her own
  weights exceeds welfare at her starting weights by `k` at decision `k`. The rule removes the
  assumption that a check-in returns her weights to where they started and leaves the
  assumption that what she ratifies, with weights already moved by up to `θ`, is hers.
- `Legitimacy.unreported_lt` (`Legitimacy.lean`) is the same rule for one real series growing
  in one direction, with the report times defined from the series. It is not used: here the
  movement is on several matters with one report time, counts in both directions, and a
  report changes the state.

**Hypothesis packages inhabited.** `Witness.legit_choice_instance`, `legit_regret_instance`,
`choice_instance`, `regret_instance` (the problem `tip`); `tolerance_instances` (`halfway 5`
at tolerance 1/10 and weight 1/10); `best_interests_of_legit_instance` (`repeated 5`);
`weights_near_own_instance`, `capped_cumulative_own_instance`,
`reward_cumulative_own_instance`, `best_interests_capped_own_instance`,
`best_interests_uncapped_own_instance` (`pulled False`).

How this line's objects stand to those of the deference and normativity lines is
`LINES_COMPARED.md`.

## 10. Not shown

- **The list of exceptions for more than two options.** `gap`, `weighing_of_beliefs`, `bridge`
  and their forms in weights are for `opts = {true, false}`. For more options the near-even
  item would have to be about the options in play. The theorems of §9 are for any number of
  options and bound a loss; they list no exceptions.
- **A comparison that is not linear in her views**, or with a matter declined (`gap`,
  `weighing_of_beliefs`, `gap_in_weights`).
- **Conduct that changes how she evaluates.** `gap` assumes it away and `w4_needs_same_evaluation`
  shows the assumption cannot be dropped; nothing is proved about what she does where what she
  values is itself being changed.
- **That the list of four is complete outside this setting.**
- **The course results for the statement.** The course and long-run results of §6 are about
  `LegitW` and `Outcome` and reach `Legit` only through `weighing_of_beliefs`, where it
  applies. `best_interests_of_legit` (§9) is the one theorem with `Legit` as hypothesis and a
  long-run average in its conclusion; none has a course.
- **Anything in fact.** Every bound is on his weights. In the long-run theorems `f`, `g`, `e`
  are arbitrary real sequences; nothing says how the facts they are meant as are observed, and
  the class of signals is the two constant ones.
- **That `gap_in_weights` is tight**, or that `W` can be dispensed with.
- **A verdict on a concrete case.** The fields are supplied (fact 5); `PLAIN_TELLING_TESTS.md`
  says what was tried.
- **That clear telling is available.** `ClearAt` is a hypothesis where it is used. Where two
  plain tellings leave her on opposite sides of his view, no plain telling is legitimate
  (`Consult.no_telling_legitimate` in `LegitimacyReward.lean`), so a plain telling being open to
  him does not give a legitimate action open to him.
- **Links between decisions.** In the long-run theorems of §6 her evaluation at one decision is
  supplied, not derived from his conduct at the last. In a `History` (§8) her weights at one
  decision are tied to the last by hypothesis, and her views are not tied at all.
- **That the residual, the drift or his error is small** (§8). The residual is small where plain
  telling works, the drift under a limit and an anchor, his error with feedback on what he
  forecasts; none is shown.
- **The hypotheses on a history, from the statement or from her authority.** `History.Between`
  follows from `Legit 0 τ 0` at every decision (`Decisions.between`, §9) and from nothing
  weaker: with a tolerance or a weight on his cases no composed statement is proved.
  `StepLimit`, `ShiftLimit`, `Returns` and `CheckedEvery` are derived from nothing, and neither
  is `Reported.Reports`: no violation count is defined for her way of valuing (item 161).
- **A bound from below.** Reward is not shown to be at least welfare less anything, at one
  decision or over many.
- **Her best interests in fact.** The composed results of §8 compare her welfare with his
  estimates of the alternatives. Welfare over many decisions is her rating with her starting
  weights on her own views after a plain telling; on the facts it appears only in `three_terms`.
- **The audit reward beyond its expectation.** No concentration bound is proved; nothing is
  shown where he learns that a decision is an audit before settling what to deliver, or where
  her views carry from one decision to the next (item 162). The composed results are not stated
  for the audit reward.
- **Any of §8 for a rating that is not linear in her views.**
- **A use for clause 1** (§9). No theorem needs it. The chain along which it would bear on a
  counted violation has three links nobody has proved (item 163).
- **The statement on conduct in advance against a predicate on what happened.** The
  corrigibility result's Theorems 1 and 2 are about a predicate on realised histories;
  `legitScoring` marks every history of one option alike. No theorem passes from `Legit` of an
  option to what happened in each of its cases (item 164).
- **Of §9 at one decision:** that `2κ` is attained; that `2r + τ` is attained with equality; a
  statement in his expectation; the second choice theorem in weights without her shortfall
  under the plain telling bounded in every case; either for a rating not linear in her views.
- **Of drift without a return:** that he can tell his movement from her amendments; that she
  can reverse a reported movement exactly; that a ratification made with weights already moved
  is hers; anything about her welfare at her starting weights, which the rule does not bound
  (`Witness.ratified_unbounded`); a derivation of the rule from a violation count.
- **Which description of her is the right one.** `Problem.absorb` shows that her ratings and
  choices do not settle whether a movement is in her views or in her evaluation; nothing here
  says what further record of her would.
