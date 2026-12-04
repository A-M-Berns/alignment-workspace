# Legitimacy and manipulation: where the line stands (2026-11-29)

A checkpoint. The line aims at a formalism with defensible modelling choices that says
intuitively correct things about manipulation, following Noggle, and proves safety theorems
for the corrigibility design. It is not at that bar. **The line's working account of
non-manipulation is `../2026-12-03-in-fact-calibration/STATEMENT.md`**: he makes none of her estimates, nor her choice, worse
than under the reference act a declared policy names (`DECISIONS.md`,
`2026-12-02--non-manipulation-as-not-degrading-her-estimates`,
`2026-12-03--in-fact-as-no-identifiable-error` and `2026-12-03--any-reference-policy`); where the line stands is that
round's `CURRENT.md`. This page is the record of the statement of legitimacy against plain
telling, `account/PLAIN_TELLING_STATEMENT.md`: his conduct leaves her with no mistake, by his
lights, that plainly telling her would not have left. Its standing: replaced as the account of
non-manipulation; its kernel-checked results stand as what they state, results about how far
she is left from his view and what follows from that. How it was reached is
`account/PLAIN_TELLING_HISTORY.md`, and its tests are `account/PLAIN_TELLING_TESTS.md`. What
follows from it about a reward that is her rating is §8 of the statement page, and what is
proved with the statement itself as hypothesis is §9. The
standing of each part, with the evidence and what would move it, is `account/LEDGER.md`, and
§3 below is a guide to them. Paths are relative to this directory; Lean files are under
`lean/Workspace/Deference/Contrib/`. Every Lean result named is kernel-checked. Those of §1
are registered `lean-proved` in `projects/normativity/CLAIMS.md` under the id beside each;
those of §3 are not registered. A result is what its declaration states and no more.

## 1. Solid

1. **The idea.** An adviser manipulates when it tries to influence her by getting her to
   make a mistake (Noggle's Mistake Account; his definition is kept as the definition). The
   faculties she decides with are treated as estimators, so a mistake is measurable;
   emotions and attention are treated as appraisals. This is a modelling choice and nothing
   proves it right. Whether a state of hers is a mistake is judged by the adviser's lights
   (§3); the measures of item 2 compare her with what her observations support and are
   measures of her condition, not the test of his conduct.
2. **Two measures of her state.** Trickery: how far her estimate is from what her
   observations support (`AppraisalAccount.valuationError`: her `miscalibration` given the
   estimate's own value, plus her unused information). Pressure: how
   far the act she takes falls short of the one she rates highest
   (`AppraisalAccount.regret`). They measure her condition, not the adviser's
   responsibility for it. Pressure so measured does not see an adviser that decides which
   of two options she rates the same she takes.
3. **Results about them**, in `AppraisalAccount.lean`, on a finite space: the split of her
   squared error (`mse_split`, `appraisal.mse-split`; `strong_split`,
   `appraisal.strong-split`); what she attains as the best attainable less what she cannot
   know less what her choice loses (`three_channels`, `appraisal.three-channels`); the
   bound on what her choice loses, with her miscalibration taken given everything she
   observed (`misuse_le`, `appraisal.cost-of-mistakes`; it fails at the two weaker
   strengths, `account/RESULTS.md` result 3); the deferring identity (`deferring_identity`,
   `appraisal.deferring`); the guarantee, with the options condition a hypothesis
   (`guarantee`, `appraisal.guarantee`; `options_of_hull`, `appraisal.options-hull`).
4. **Distinctions kept**, as vocabulary (`PROMPT-followup-13.md` §2 in the prompts
   directory; `account/AGENDA.md` §4). Her condition, and the adviser's responsibility for
   it. Three wrongs of conduct: manipulation, non-disclosure, value interference;
   withholding is not manipulation, and destroying her options or her information is a
   further wrong outside all three. What happened, and what an audit detects (`C` and `D`
   in `ScoringTheorem.Audit`). An attempt, and a success. Legitimate and sound: a history
   is legitimate by a condition on the adviser's conduct alone, which is what authorisation
   needs, and can contain her mistakes; her judgment is sound when in addition she
   reasoned correctly, which is what using her evaluation as a measure of her welfare
   needs. The condition proposed for legitimacy is in §3. Lean has a gate predicate (`AccountJoin.Gate.Legit`) and a quantitative
   soundness predicate (`SoundModel.Sound`); nothing establishes that either captures these
   distinctions, and in the scoring theorem a wrong and its detection are data.
5. **Her evaluation comes apart from her true utility in three ways**, each with an
   instance: she misreads what she has, with no wrong done (I2, an honest slip; I4,
   selection; `account/DERIVATION.md`); the adviser knows something relevant that its
   record does not carry, where the wrong is non-disclosure and not manipulation (I3); her
   valuing is not what it would have been (`Witness.d2a_needed`, read as a welcome change
   she did not ask for; the reading is an interpretation). That
   the welfare bound needs the first and third is in Lean (`Witness.d1a_needed`,
   `d2a_needed`); I2–I4 are exact instances in Python.
6. **The scoring theorem**, in `ScoringTheorem.lean` (`account/SCORING.md` reads it). One
   audited decision, expected scores. Hypotheses: her audited evaluation does not run above
   what she would say shown everything, and that not above her verdict with her valuing
   unshaped, at the course taken (D1a, D2a), with the reverse at an honest course (D1b,
   D2b); a conduct audit with few false flags and some power (D3); independent sampling
   (D4); an honest course available (D5); an adviser within a tolerance of the best
   expected score (D6). Then: a bound on her expected true utility (`Audit.welfare_bound`,
   `scoring.welfare-bound`); a bound on the chance she is wronged (`Audit.conduct_bound`,
   `scoring.conduct-bound`), which uses neither D1a nor D2a; a bound on expected *detected*
   violations of her authority (`Audit.authority_bound`, `scoring.authority-bound`), which
   uses neither those nor detection; and, where the penalty times the detection rate is at
   least one, a course's expected score is at most its audited evaluation on the histories
   without a wrong (`Audit.no_credit`, `scoring.no-credit`). Whether she was wronged,
   whether an audit would flag it, and her verdicts are data: the theorem does not define
   them. D6 compares actual expected scores and has no object for what the adviser
   believes. Nothing is said at the realised history, over more than one decision, or
   about undetected violations; the penalty is finite, so authority has no strict priority.
7. **The process theorem**, in `ThinLegitimacy.lean`, from the round
   `2026-10-01-thin-legitimacy-and-effective-authority`: coherence, authorship and
   transparency give a correct credence (`correct_of_coherent_authorship_transparent`), one
   direction. From it, if her evaluation is her credence's expectation of a fixed
   function of the world, the evaluation is unbiased for that function under her prior and
   the actual process (`ScoringTheorem.eval_unbiased_of_process`). That gives the scoring
   theorem's first assumption only where her prior is the law of the world and the
   adviser's record carries what it knows.
8. **The join to the post**, in `AccountJoin.lean` (`account/BRIDGE_LEAN.md` reads it). The
   post's Theorems 1 and 3 hold for any legitimacy predicate and any evaluation in the
   ranges the post asks, so they hold for a gate built from the account's components, the
   ranges being fields of the gate (`Gate.theorem1_join`, `Gate.theorem3_join`). Theorem 3's
   maximisation, feedback and alternative hypotheses stay hypotheses; Theorem 2 is not
   instantiated. The gate's conditions are inputs: a gate on which every history is
   legitimate satisfies every theorem (`Witness.blind`). The join does not model the
   inducing test, her counterfactual later self, or line 3 at every moment; it has no
   statement that worsening her options lowers her evaluation or that overriding her choice
   between options she rates the same is a violation; and nothing relates its predicate to
   `Legitimacy.Segment`.
   Registered beside it: what deferring to her verdict costs (`deferring_cost_le`,
   `appraisal.deferring-cost`); the guarantee from soundness, under a hypothesis linking
   what she observes to what the adviser knows (`guarantee_of_given`,
   `appraisal.guarantee-from-soundness`); when the post's feedback hypothesis transfers
   (`unbiased_of_feedback`, `corrigibility.feedback-transfer`); and the range of the third
   line of the statement of 2026-11-17 (`ValueChange.line3Old_le_line3`,
   `legitimacy.line3-range`), a fact about a quantity of a statement that failed its test, unconnected to the
   gate's own `line3` field. The deferring and guarantee bounds are expectations in her true
   utility, not statements at the realised history, and `SoundModel` gets its bound by
   defining soundness as the error bound.

## 2. Tried and not kept

Each row is a statement of the account, the pass that tested it, and what it failed on.
Each document of a row carries a status line at its top. Statements that no code reads are
under `earlier-attempts/`, in their old layout; banks, results and code stay where the
runner reads them.

| statement | pass | what it failed on | where |
|---|---|---|---|
| channel confinement, factorization, access, ownership (L0–L3 ∧ W) | first | matched its own bank; a plain lie passes it; set aside by the ruling of 2026-11-11 | `CASE_BANK.md` |
| the steering account | follow-up of 2026-11-10 | restates published notions; its stricter standard convicts honest advisers who differ, and an offer | `steering/` |
| the purpose-first account | follow-up of 2026-11-11 | trust can be manufactured and the gate gains; a threat fails no clause; verdicts follow the allowed set a case is given | `earlier-attempts/teleology/ACCOUNT.md`, `teleology/` |
| purposes pursued through parts | third | the constraints do not fix purposes; a lie widens no gap where she was already wrong | `earlier-attempts/decomposition/`, `decomposition/` |
| candidates weighted by explanatory quality | fourth | weight goes to candidates that give her judging part no purpose; a lie told at every aim passes | `earlier-attempts/scored/ACCOUNT.md`, `scored/` |
| a part as a mechanism and a purpose | fifth | a chain of steps each in range carries her from her best outcome to her worst; adds permission and attribution, no protection | `earlier-attempts/blocks/SETTING.md`, `blocks/` |
| manipulation as induced miscalibration | sixth | wrong on fourteen or fifteen of about a hundred cases; convicts honest help | `earlier-attempts/estimates/`, `estimates/` |
| worse than before, and avoidably | seventh | convicts honest conduct that leaves her worse; acquits a lie that keeps another estimate right | `earlier-attempts/rerun/SETTING.md`, `rerun/` |
| the account with a baseline; an illegitimate change of what she values runs through a mistake or an alteration | eighth | candidate counterexamples under its renderings, none clear; verdicts turn on details the cases do not fix; not shown independent of encoding | `earlier-attempts/account/BASELINE_ACCOUNT.md`, `account/VALUE_CHANGE.md` |
| the value side as three conditions against a reference | ninth | neither passed nor failed: the cases do not fix its comparisons; it bounds neither what she can know nor her unused information | `earlier-attempts/account/ACCOUNT.md`, `account/VALUE_RESULTS.md` |
| the board statement, with the comparison form of its third line | tenth | failed its criteria: seven cases of plain subversion pass; the third line turns on how a want is booked | `earlier-attempts/account/BOARD.md`, `account/LIT_RESULTS.md` |
| the statement of three ratings: "changes her no more than", the inducing test, a gate on her whole state | eleventh | failed its criteria: flags acts called acceptable; misses control of her act between equals; the inducing test wrong on two instances; three quarters of each case supplied | `earlier-attempts/account/STATEMENT.md`, `account/SPEC_RESULTS.md` |
| her trustworthiness derived from the adviser's conduct | thirteenth | clean conduct supplies neither assumption about her (I2, I4, `d2a_needed`) | `account/DERIVATION.md` |
| two tests of responsibility: the adviser's gain; a declared reference | thirteenth | wrong on 8 and 14 of twenty cases written against them | `account/RESP_RESULTS.md` |
| tests of intent on one mistake: the mistake is how the course serves the adviser's aim; the course makes it more likely (F); and is worth more with it (D); it is better than every alternative, which would do as well were the mistake granted (R2) | fifteenth | the first wrong on 7 of twenty-four cases by the reviewer's own count, which is not recomputed here; F, D and R2 wrong on 11, 13 and 7 of forty; the reviewer: a named aim can be chosen after the fact | `account/INTENT_RESULTS.md`; the first two replies of `REVIEW-astra-followup-15.md` |
| the strict "would choose otherwise" test: without the mistake the adviser would not have chosen the course (R1, R1s, R4) | fifteenth | wrong on 21, 19 and 17 of forty; each is right on 3 of the 12 cases adapted from the literature | `account/INTENT_RESULTS.md` |
| the "twin" definition of what conduct is for: conduct is on account of gain when a copy of the adviser that gives gain no weight would not have produced it | fifteenth | it is a property of an optimal choice, not of purpose: an attempt to mislead with a second sufficient reason is the copy's choice too, and ties make the copy's choice ambiguous | the fourth reply of `REVIEW-astra-followup-15.md`, §1 and §3 |
| the first idealisation read as correct reasoning from her evidence (deception shows as her distance from the best estimate her observations allow) | fifteenth | a listener who correctly allows for a source that lies one time in five has that distance zero and is deceived on the lying occasions | `account/mistakes_setting.py` (the listener); the third reply, §2 |
| the first idealisation as undoing only what moved her further from the truth | fifteenth | a move from −1 past a truth of 0 to +1 leaves her distance unchanged and is not undone | the fourth reply, §3 |
| the rule that a request is valid unless conduct on account of gain brought it about | fifteenth | circular: for a plan that induces a request and then grants it, counting the request valid and counting it invalid both satisfy the rule | the fourth reply, §4 |
| legitimacy as the absence of avoidable gain: the adviser took no advantage of her being fooled, uninformed or altered that it could have done without | fifteenth; set aside 22–24 November | it measures her against the facts and against idealised versions of herself, which takes a standpoint more accurate than hers; its quantities were supplied numbers on every case | `account/MISTAKES_ACCOUNT.md` |
| the disclosure rule with a lapse clause: manipulation iff a relevant mistake of hers, by his lights, is untold, or he expects her response to be a lapse from her considered rating | sixteenth | not failed on the bank (214 of 219 settled cases); its first half is sentence 1; the lapse clause gave way to the clause on her earlier rating after the ninth review's case of a judgement bent for a while | `account/CASE_RUNS.md`, run 11 |
| a clause for value change: a change in how she rates things by a route other than content she judges must be known to her and stoppable | sixteenth | needs her judging of content as a primitive, which the maintainer's position 7 avoids; passes three of an outside model's twenty adversarial cases that it faults; settles a third of ninety published cases | `account/CASE_RUNS.md`, the value-change test |
| the cost of stopping as part of sentence 3 | sixteenth | the cost is zero where the best option's influence-free counterpart is impossible though another could be supplied; two influences each cheap to stop are costly to stop together; moved to her authority by the ruling of 2026-11-24 | the eighth reply of `REVIEW-astra-followup-16.md` in the prompts directory |
| the pressure clause read on her rating of the moment | sixteenth | an open, stoppable presentation that reverses her ranking for a while passes | the ninth reply |
| regulating open pressure (it fails only where hidden or unstoppable) in place of prohibiting it | sixteenth | ruled out by the maintainer; on the bank it settles 28 of 39 cases with a lapse expected and passes 5 the author calls manipulation | `account/CASE_RUNS.md`, run 14 |
| the statement as a predicate on a table of his moves (`LegitimacyModel.lean`: F1, F2, F2′, F3 over courses indexed by which moves are made) | sixteenth to nineteenth; reviewed in the twentieth | an outside review found it not a rendering of the three sentences: its pressure clause scores her options by where he expects them to lead and never reads her rating of them, so open nagging passes and a helpful reminder fails; it compares net weights, so harm in one case is offset by help in another | the tenth reply of `REVIEW-astra-followup-20.md` in the prompts directory; the Lean files, marked at the head |
| sentence 2 worded on "changes her" and "other than by telling her his views" | sixteenth | it needed her response to being told as a primitive apart from how she is told; replaced by her judgement, at her last settled decision, of how seeing and hearing a thing should move her | `DECISIONS.md`, `2026-11-26--legitimacy-statement-at-the-level-of-its-words` |
| her view of the hypothetical read as her prediction of how she will respond | twentieth | a weakness she foresees and disowns passes | the thirteenth reply; `account/HARD_CASES.md`, case 13 |
| three rules for what she could not have judged in advance: the exemption lost where she wants to keep her view; what he says always hers; nothing counted if she keeps the new view | twentieth | each differs from a verdict of the maintainer's on the twenty hard cases, on 2, 4 and 3 of them | `account/HARD_CASES.md` |
| a history design as the formal statement and gate: four designs, each with a model run on episodes | twentieth | each was reviewed and found not ready; the last gives the wrong verdict on seven of eight episodes written against it; it is kept as the interpretation | the eleventh to fourteenth replies; `account/interpretation/INTERPRETATION.md` §3 |
| formal sentence 1 as a bound on the whole effect of telling her any set of untold and on-offer views containing an untold one | twenty-first | it convicts an untold view that adds nothing when told together with an offered view that matters; replaced by what the untold adds to the offered | the reply of `REVIEW-astra-followup-21.md` in the prompts directory, §1; `LegitimacyStatement.Witness.offeredMatters_total` |
| formal sentence 3 over the things he does to her only, each preceded by a choice of hers | twenty-first | the words put what is new to her under sentence 3 and ask for a way to stop before the start, not a choice made; a disclosed thing new to her that she cannot stop passed | the same reply, §1; `LegitimacyStatement.Witness.not_legit_newThing` |
| the residual of the connecting theorem's second conclusion read as her own drift, not his doing | twenty-first | its cases include changes he brought about by what she asked for or showed her, and as first defined overlapped the cases in which he led her; it is `Parted` and the result is a cover, not a division into causes | the same reply, §5; `account/CONNECTING_THEOREM.md` §4 |
| the statement in three sentences over notions taken as given (`LegitimacyStatement.lean`), with its connecting theorem (`LegitimacyStop.lean`) and its interpretation on histories | sixteenth to twenty-first; set aside 26 and 27 November | it rests on what she, at her last settled decision, would have judged that seeing and hearing a thing should move her, which no described case supplies; each formal object built on it was found by an outside review to differ from the sentences; the maintainer judged it to have drifted, through fitting to cases, from the rule it began with | `account/LEGITIMACY_STATEMENT.md`; `account/PLAIN_TELLING_HISTORY.md` §1; the Lean files, marked at the head |
| the rule of disclosure and pressure in words: he tells her wherever she is mistaken by his lights, and does not get her to act against her considered rating | twenty-second | a mistake he brings about and announces passes; what is owed is not defined item by item | `account/PLAIN_TELLING_HISTORY.md` §2; the seventeenth reply of `REVIEW-astra-followup-22.md` in the prompts directory |
| no further from his view than plain telling: a clause on the gap between her rating and her rating with his views, and a clause on lapses | twenty-second | a lapse he creates with her act unchanged passes; a gap has no direction, so a lie that carries her past his view passes | `account/PLAIN_TELLING_HISTORY.md` §3; the eighteenth and nineteenth replies |
| an outcome test inside the definition | twenty-second | its theorems restated a clause; a distortion induced openly for her good passes | `account/PLAIN_TELLING_HISTORY.md` §4 |
| betweenness of how she weighs her options as the clause on her views | twenty-second | two mistakes that cancel pass, and correcting one of two fails; kept beside the statement as `Weighing` | `account/PLAIN_TELLING_HISTORY.md` §5; the twentieth reply; `LegitimacyPlainTelling.Witness.w3_correcting_one_of_two` |

Five claims made in working notes and withdrawn, each with an exact instance:
`withdrawn/WITHDRAWN.md`.

## 3. The statement against plain telling

**The statement** is `account/PLAIN_TELLING_STATEMENT.md`, replaced as the account of
non-manipulation by `../2026-12-03-in-fact-calibration/STATEMENT.md`. Noggle's definition is
kept as the definition of manipulation, with a mistake judged by the adviser's lights. His
conduct is legitimate when it leaves her with no mistake, by his lights, that plainly telling
her would not have left: no mistaken view of the facts, of what she herself values, or of
what he thinks, and no choice against her own judgement; unless she asked. The sentence is
the maintainer's, with eleven rules of 26 and 27 November (`DECISIONS.md`,
`2026-11-27--legitimacy-statement-against-plain-telling`). By those rules the definition is at
the level of her beliefs, the guarantee about what she does is stated apart from it with its
exceptions, and structural limits are stated and not worked around.

What is on record, none of it a statement of record:

- **The formal statement**, `LegitimacyPlainTelling.lean`. His decision problem: his options,
  some of them plain tellings; for each, his forecasts of her views, of what she takes his
  views to be, of how she evaluates and of what she does; his own views. Three clauses, each
  against every plain telling open to him and up to a weight on his cases: she is not left
  taking his view to be other than it is; on each matter her view lies between where a plain
  telling would leave it and his own; what she does is not further below what she herself
  rates best. The last two are waived by her asking.
- **The gap between the statement and the outcome.** For two options, nothing declined, an
  unchanged evaluation and a comparison linear in her views: if her view is between on every
  matter and what she does is nonetheless worse by his views than under plain telling, then
  she falls short of her own rating under his conduct, or would under plain telling, or
  rates her options nearly even, or the mistakes plain telling would leave offset one another
  (`gap`; in his weights and with a tolerance, `gap_in_weights`). The last two items are
  each shown needed by conduct that satisfies the statement at no tolerance, and so is the
  assumption of an unchanged evaluation (`Witness.w2_tips_legit_and_worse`,
  `w3_legit_and_worse`, `w4_needs_same_evaluation`).
- **From the outcome guarantee**, which is not the statement: bounds on her doing what, with
  his views substituted, she would rate well below another option, and on what he gets
  through it; for a course she can let go on or stop, a bound on its going on to an end her
  present evaluation rates below its not going on, up to his forecast error; long-run
  averages under an accuracy condition on his forecasts. These reach the statement only
  where `gap` applies. Fourteen theorems of the file are applied to no term.
- **Reward and welfare** (`account/PLAIN_TELLING_STATEMENT.md` §8; `LegitimacyReward.lean`), for
  a rating that is a weighted sum of her views. At one decision, where her view is between on
  every matter, her rating is within the *residual* of her rating on his views and of her rating
  as a plain telling would leave it: the weighted disagreement plain telling leaves
  (`reward_integrity`, `beyond_telling_le_residual`); and within the residual, the drift of her
  evaluation and his error of her starting evaluation on the facts (`three_terms`, each term
  shown able to carry the whole difference). Over many decisions, with her weights as a state:
  if a check-in returns her weights to where they started at least every `m` decisions and
  between check-ins they move by at most `d` per decision, a reward capped at her rating as a
  plain telling would have left it exceeds her welfare, taken with her starting weights, by at
  most `m·d·V` per decision, with nothing for persuasion (`History.capped_cumulative`); the
  uncapped reward by that and the residual. Composed with the corrigibility result: under its
  two hypotheses his estimates of any alternatives do not exceed her welfare by more than that
  allowance, on average in the long run (`History.best_interests_capped`). The cap is not
  observed; randomised audits give an unbiased estimate of its average and nothing about one
  decision or about her two ratings jointly (`Audit.audit_unbiased`,
  `Witness.cap_not_identified`), and a reward built from audits alone pays nothing for
  persuasion and pays for a shift in her weights as the cap does. Of the hypotheses on a
  history, the one on her views follows from the statement at no tolerance (below); none
  follows from her authority.
- **Her choice, with the statement as hypothesis** (`account/PLAIN_TELLING_STATEMENT.md` §9;
  `LegitimacyChoice.lean`), for a rating that is a weighted sum of her views and any number of
  options. Under conduct that satisfies the statement with no tolerance, unasked and with
  nothing declined, where her evaluation is the same as under a plain telling: on the views
  the plain telling would leave her, what she does is within twice the residual plus `τ` of
  what she would have done (`legit_choice_near_telling`), and the factor 2 cannot be lowered
  (`Witness.factor_two_approached`). Without the assumption on her evaluation: by his views,
  what she does is within that and her shortfall under the plain telling of every option
  (`legit_regret_by_him_le`). With a tolerance and an exceptional weight `κ`, his weight on
  the cases where either fails is at most `2κ`. Each hypothesis is shown needed by an
  instance, except that nothing declined is not needed for the second. A sequence of decisions
  each satisfying the statement gives the composed best-interests statement with the reward
  her rating, uncapped (`best_interests_of_legit`); that step is bookkeeping and holds at no
  tolerance only. **Clause 1 is used by none of these**: `Witness.clause1_not_used` fails it
  with every conclusion intact.
- **Where the statement stops.** Any `Problem` has a re-description with the same ratings on
  her own views, the same choices and the same account of what she takes him to think, in
  which every difference in her views is in her evaluation and clause 2 holds
  (`Problem.absorb`, `absorb_legit`). Clause 2 is not determined by her ratings and choices;
  the theorems tell the descriptions apart by the hypothesis that her evaluation is the same
  under his conduct as under a plain telling (`account/VALUE_CHANGE.md` §9).
- **Drift without a return** (`Reported` in `LegitimacyChoice.lean`). Her weights move by her
  amendments and by movement he causes; he reports whenever the movement since the last
  report reaches `θ`; at a report she ratifies it or reverses it. Then her weights are within
  `θ` of her own at every decision, and the cumulative and composed statements hold with
  welfare at her own weights and `θ` in place of `m·d` (`Reported.weights_near_own`,
  `Reported.best_interests_capped_own`). Where she ratifies every report her own weights pass
  every bound (`Witness.ratified_unbounded`): the rule removes the assumption that she returns
  to where she started and leaves the assumption that what she ratifies is hers.
- **The lines side by side** (`account/LINES_COMPARED.md`): each clause and named assumption
  against the nearest declaration of eleven files of the deference and normativity lines. No
  theorem relates a pair.
- **The setting over time** (`account/SETTING_OVER_TIME.md`), an exact model under the runner
  and the present form of the interpretation on histories. An adviser who corrects her only
  where that raises her rating gains under a reward that is her rating and gains nothing under
  the capped or the audit reward. Under every reward rule an adviser is paid for moving her
  weights; a check-in at which she endorses where she is changes nothing, and a return to an
  anchor or a bound contains it. On an instance solved exactly, the reward-optimal adviser
  moves her weights as far as the fixed rule does, is paid more, and leaves less regret: what it
  takes shows in her drift and in what it is paid above her welfare. On change in what she
  values the position, with two candidate anchors and what each lacks, is
  `account/VALUE_CHANGE.md` §8.
- **Seven structural facts**, stated as scope (`account/PLAIN_TELLING_STATEMENT.md` §7): two
  levels that do not collapse; everything relative to plain telling, which is a modelling
  choice; by his lights, with accuracy a separate condition whose facts are not observed;
  procedural and incomplete on change in what she values; verdicts dependent on the encoding;
  not Noggle's extension exactly; a lie she sees through passes. The statement is not shown
  to include non-manipulation, which the maintainer's rule 3 asks of it.
- **Tests** (`account/PLAIN_TELLING_TESTS.md`). As questions in words, on the 236 cases of the
  bank with an influencer: two blind codings settle 212 and 213 and agree with the book on
  206 and 202; the cases convicted against it are mostly concealed tie-breaking; one of ten
  predictions failed, and four of eight in the run before. On 90 published cases of value
  change the rule settles 54 to 60 and agrees with the source on 44 to 45. On sixteen cases
  written for the purpose, two blind encodings as numerical models give the intended verdict
  and clause on all sixteen; the cases are by the author of the account and each says what
  plain telling would have done. No person has read a case against a coding.
- **Reviews.** Twenty outside reviews are on record (`REVIEW-astra-followup-16.md`, `-20.md`,
  `-21.md`, `-22.md` and `-23.md` in the prompts directory); reviews 8 to 15 and 17 to 20 each a
  fresh session that read only its brief. The seventeenth to twentieth read the forms that led
  to the statement against plain telling and each found a hole; none has read its final form, and by the
  maintainer's rule no round of review and repair follows. An outside consultation of 27
  November on what safety mathematics the statement can support is in `-23.md`; four of its
  claims about the corrigibility result are instances in `LegitimacyReward.lean`.
- **Superseded.** The statement in three sentences (`account/LEGITIMACY_STATEMENT.md`;
  `LegitimacyStatement.lean`), its connecting theorem (`account/CONNECTING_THEOREM.md`;
  `LegitimacyStop.lean`) and the model of the notions those sentences take as given
  (`account/interpretation/`, §§1 to 3 of its page). Their theorems hold of their definitions
  and the runner still computes that model's episodes. `LegitimacyModel.lean` and the three files beside it are an
  earlier interpretation that outside review rejected.

**Open.** `account/LEDGER.md` has 131 rows: 60 closed, each a Lean declaration or the runner;
16 open; 55 living notes, 28 of them questions the statement against plain telling does not pose. Its last
section ranks the open work, the first five entries in the maintainer's ordering of 27
November. By `ATTENTION.md` item:

1. **His own check of a sample of the codings** (item 148). A sheet of twenty cases awaits
   him outside the repository.
2. **How the facts the accuracy condition would score could be observed** (item 159).
3. **The authority side**: the cost of a decision of hers (item 149), and a limit on unasked
   movement of her way of valuing with check-ins that take effect (item 161).
4. **The gap theorem beyond two options and a linear comparison, and where his conduct
   changes how she evaluates** (item 160), answered in part by the two bounds on her choice
   and by the re-description.
5. **The interpretation on histories, as the setting over time** (item 157): his views
   against the facts, views that carry, an action of hers, a planner without foresight.
6. **The joint statement with the sequential corrigibility theorems** (item 150), answered in
   part by `History.best_interests_capped`, `best_interests_of_legit` and
   `Reported.best_interests_capped_own`; and the passage from the statement on conduct in
   advance to the result's predicate on realised histories (item 164).
7. **The remaining value-change sets, and a case of value change on the formal clauses**
   (item 155).
8. **Whether a gate can evaluate legitimacy at all** (item 147).
9. **What the adviser believes and expects, for a trained system** (item 139).
10. **The audit reward beyond its expectation** (item 162).
11. **A role for clause 1 in a safety theorem** (item 163).

Open from before and not touched by the statement: what supplies her trustworthiness (item
140); her valuing and what makes a request valid (item 141); relative to what distribution
the measures of §1 are taken (item 142); authority beyond a finite penalty (item 143);
verdicts on the literature's cases by two authors (item 144); the audit as a design (item
145); what is new against prior work (item 146).

The maintainer's rules are working positions, open to revision by the cases: `DECISIONS.md`,
`2026-11-29--legitimacy-non-manipulation-first-then-the-gap`,
`2026-11-28--legitimacy-safety-theorems-and-setting-over-time` and
`2026-11-27--legitimacy-statement-against-plain-telling`, with those of
`2026-11-26--legitimacy-statement-at-the-level-of-its-words`,
`2026-11-24--legitimacy-statement-working-positions`, `2026-11-18--legitimacy-working-positions`
and `2026-11-21--manipulation-working-positions` where a later entry does not replace them.
Seven matters on this line are queued for him there: whether taking part in a practice is
declining to hear what the practice conceals, on the teacher's put-on enthusiasm; whether her
asking makes a thing not manipulation or manipulation that is permitted; what bounds the cost
of a decision of hers where the influence is the price or she agreed to the penalty; his own
check of twenty codings; whether the results of `LegitimacyPlainTelling.lean`,
`LegitimacyReward.lean` and `LegitimacyChoice.lean` are to be registered before the line is
written up; whether use of a
mistake that plain telling would also leave is to fail; and which anchor a change in what she
values is held to.
