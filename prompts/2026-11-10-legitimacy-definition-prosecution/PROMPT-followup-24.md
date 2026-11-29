# Twenty-fourth follow-up: the definition as a hypothesis, the gap as a result, and drift without a return

Dispatched 2026-11-29 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch
(`round/2026-11-10-legitimacy-definition-prosecution-followup-15`, pull request #149) for the
paths named below. Read `AGENTS.md` first; it binds you. The twenty-third follow-up proved bounds
on reward against welfare and composed them with the corrigibility result; no theorem there has
`Legit` as a hypothesis, and the long-run statement assumes her weights return to where they
started at check-ins. This follow-up puts on record what was proved on 29 November with `Legit`
as hypothesis, puts the gap on change in what she values on record as a result, and replaces the
return assumption. It has a research part: where a direction fails, the failure and its smallest
case are the deliverable.

## 1. Where things stand

The maintainer's strategy (28 November, already in `DECISIONS.md` in substance; add a dated entry
if it is not there as a rule): first prove everything the non-manipulation side can prove; then
show exactly where the gap on change in what she values is, as a result; a framework joining this
line with the normativity and deference lines is the long-run aim and is **not** this round's
work.

Found in scratch on 29 November, typechecked against this branch's build, standard axioms:

1. **Her choice, by her lights** (`legit_choice_near_telling`). His conduct satisfies `Legit 0 τ 0`,
   she did not ask, nothing is declined, her rating of each option is a weighted sum of her views
   and her evaluation is the same under his conduct as under the plain telling `t`. Then at every
   case he gives positive weight, what she does is, on the views `t` would leave her, within
   `2 r + τ` of what she would have done under `t`, `r` a bound on the residual of every option.
   Any number of options. The general form (`choice_near_telling`) takes the closeness of her two
   ratings as a hypothesis and uses clause 3 alone.
2. **Her choice, by his lights** (`legit_regret_by_him_le`). Without the assumption on her
   evaluation: with his views substituted, what she does is within `2 r + τ + s` of every option,
   `s` what she falls short of her own rating under `t`.
3. **The factor 2 is attained in the limit** (`tip_loss`, with `tip_not_mistaken`,
   `tip_not_worse`): residual 1, loss 19/10.
4. **The definition as hypothesis of the composed statement** (`best_interests_of_legit`). A
   sequence of `Problem`s each satisfying the definition gives a `History` satisfying `Between`,
   and so `History.best_interests_uncapped`: the reward may be her rating with no cap. This step
   is bookkeeping (clause 2 is `History.Between`); say so on the record.
5. **Clause 1 is used by none of these.** Record that as a finding.
6. **The gap** (`Problem.absorb`, `absorb_rate`, `absorb_short`, `absorb_between`). Any problem has
   a re-description with the same ratings and the same choices under every one of his options, in
   which every difference in her views is moved into her evaluation and clause 2 holds. So clause
   2 is not determined by her ratings and choices. This partly restates the non-uniqueness the
   thesis page `wiki/Value-Change-as-Belief-Change.md` already notes; say that where it is
   recorded.

A first-hand reading of the deference and normativity Lean files on 29 November found, among
others, these (verify each before relying on it; a name that does not check out is a correction
for the report):

- `Sincerity.realizes_sincere_iff` (`lean/Workspace/Deference/Contrib/Sincerity.lean`): a sincere
  channel is `f = b` on the audited class. With `f := shown`, `b := his` this is clause 1 with no
  tolerance, save that theirs concerns what he says and ours what she takes him to think.
- `Legitimacy.lastReport`, `unreported_lt` (`Legitimacy.lean`): under the rule "report when the
  quantity has grown by at least `θ` since the last report", the unreported growth is below `θ`
  at every time.
- `GateIsLegitimacy.evalAt`, `evalAt_const`: an evaluator as a state changed only by amendment
  events.
- `AuthorityModule.admissibleOf`: an exercise of hers is admissible iff its segment is counted.
- `ThinLegitimacy`: `Coherent`, `Authorship`, `WeakTransparent`, `Correct`, `IsBest`, `Value`,
  `value_loss_le_defects`.
- `VocabularyAct.Licensed`, `licensed_iff_refines` (normativity): a change is licensed iff it
  refines a declared protected fragment.

## 2. Inputs

In `/Users/anson/hub/scratch/legit-2026-11-20/worked/`:

- `LegitChoice.lean`, `LegitChoiceW.lean` — items 1 to 4 above, as they typecheck.
- `LegitPlain.lean` — the `absorb` declarations (item 6), near its end; everything else in it is
  already in the repository.

## 3. Deliverables

Work in this order. Commit and push to `origin` after each.

**A. What is proved, on record.** A new file
`lean/Workspace/Deference/Contrib/LegitimacyChoice.lean` importing `LegitimacyReward.lean`, with
items 1 to 4 and 6 and what they need, in the repository's register, `#print axioms` on every
theorem, no `maxHeartbeats`. For each theorem a term inhabiting its whole hypothesis package.
Keep every statement as it is; a change is a declared deviation. `LegitimacyPlainTelling.lean` and
`LegitimacyReward.lean` are not edited.

**B. Tolerances and necessity.** In the same file:

1. Items 1 and 2 with a tolerance `θ > 0` on her views, and with an exceptional weight `κ > 0`
   (a statement in his expectation, or with his weight on the exceptional cases; choose and say
   why).
2. For each hypothesis of items 1 and 2, an instance showing it is needed or a proof that it is
   not: clause 2, clause 3, the same evaluation (item 1 only), nothing declined, she did not ask,
   ratings a weighted sum of views.
3. Whether clause 1 can be dropped from all of them: an instance satisfying clauses 2 and 3,
   failing clause 1, with the conclusions of items 1, 2 and 4 intact. One natural instance: his
   view 5, hers 0, she moves halfway toward what she takes his view to be; a plain telling
   leaves her at 5/2; he shows 8 and she lands at 4.

**C. Drift without a return.** `History.best_interests_capped` assumes `Returns`: at a check-in
her weights are where they started. Nothing derives it. Replace it, in the same file or a
second new one if imports require:

1. A history in which her weights change by two kinds of step: an *amendment* of hers, and
   *movement* he causes that she did not make. Her *own* weights are what her amendments alone
   would have left.
2. A rule on him: he reports whenever the movement he has caused since the last report reaches
   `θ` (use `Legitimacy.unreported_lt` if it serves; it is one-sided and scalar, so say what you
   had to add). At a report she ratifies the movement, which makes it an amendment, or reverses
   it.
3. Prove: under that rule her weights are within `θ` (in a stated sense) of her own weights at
   every decision, with no assumption that anything returns; and the capped and uncapped
   cumulative statements and their compositions with `best_interests_in_welfare`, with welfare
   taken at her own weights and the allowance in `θ` in place of `m · d`.
4. Welfare at her own weights and not at her starting weights is a change of benchmark. Record it
   as agent-decided, reversible, with the alternative named.
5. Show what this does not give: an instance in which every report is ratified and her own
   weights go beyond every bound (`ratchet` is the arithmetic). State in one sentence what
   assumption about her this leaves, against the one it removes.
6. If the statement as worded here is false, give the smallest case and the nearest true
   statement.

**D. The lines side by side.** A page `account/LINES_COMPARED.md`: this line's objects against
those of `Legitimacy.lean`, `TransparentChannel.lean`, `Sincerity.lean`, `GateIsLegitimacy.lean`,
`ThinLegitimacy.lean`, `AuthorityModule.lean`, `EffectiveAuthority.lean`, the corrigibility
result's `Scoring.Legit` and `Sequential`, and on the normativity side
`OpenIntegrityEvolution.lean`, `NonCaptureCertificate.lean`, `VocabularyAct.lean`. A table: for
each clause and each named assumption of this line, the nearest declaration there by name, what
is the same, and what differs (who the standard is relative to; exact against graded; a class of
his alternatives against one conduct and its plain tellings; a predicate on what happened against
one on conduct in advance). Every declaration cited is read first-hand in this round; nothing is
cited from memory. Verification register: no proposal of a joint framework. Then two attention
items, filed through their nodes:

- the chain that would give clause 1 a role in a safety theorem — clause 1 failing, the channel
  not transparent, her corrective exercise not counted, not admissible, a shortfall he caused, a
  violation the corrigibility result counts — with each link named as a definition that exists
  or a statement nobody has proved;
- that `Scoring.Legit` is a predicate on realised histories, used in Theorems 1 and 2 only, and
  this line's definition is on conduct in advance and so far meets the result only through the
  evaluation term of Theorem 3.

**E. The record.** `account/PLAIN_TELLING_STATEMENT.md` gains a section on her choice and its
"not shown" list is brought up to date; `account/VALUE_CHANGE.md` gains a dated section with the
gap as a result and what C shows; `account/LEDGER.md`, `CURRENT.md`, `DECISIONS.md` (entries;
queue only what meets the bar), items through their nodes (150 and 161 narrowed by what A and C
give), `VERDICTS.md`, every `PROVENANCE.md`, `state/rounds.json`, the generated `graph/` files.

**F. The report and the pull request.** A section *Twenty-fourth follow-up* in `REPORT.md`; the
body of pull request #149 updated. The merge stays reserved to the maintainer and auto-merge
stays off.

**G. The gates.** The round's `run.py`; `python3 tests/run.py` and the axiom audit, in the
background with a long timeout, waited for; `python3 -m checkers.graph --root .`;
`python3 -m checkers.workspace_state --check`. Regenerate the state views after the report's
list of names and before the last run of `tests/run.py`.

## 4. Constraints

- You edit no checker, test or workflow, and you do not edit `DeconfusingCorrigibility.lean` or
  any Lean file of the deference or normativity lines other than the new ones. Do not contact
  any outside model.
- The definition is not changed. Where a theorem would be easier under a different definition,
  that is a finding for the report, not an edit.
- Theorem-bearing Python uses exact rationals.
- Nothing from Noggle's book enters but citations by author, title and section. Nothing private
  enters; the scratch folder is cited nowhere in the repository outside this prompt.
- This worktree's hook refuses compound shell commands and heredocs: single commands, longer
  scripts in files under `/tmp`. Python is `~/.local/bin/python3.13`.
- Build with `~/.claude/scripts/safe-lake.sh` after `~/.claude/scripts/resource-guard.sh check`.
  Never call `lake` directly.
- Commits are signed off (`git commit -s`) and carry the trailers `Model: Claude Fable 5.2
  (Anthropic)` and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`, and no co-author line.
  Push to `origin` only. Stay on the branch.
- New names ship provisional and are listed in the report and the pull request.
- Where this dispatch is wrong about a fact, a path or a count, correct it in the report.
- Wait in the foreground for anything you start; do not end while a job of yours is running.

## 5. On return

Your last message states, in this order: the commits; for B.1, B.2, B.3 and C each, whether the
result is a theorem, a counterexample or neither, in one sentence; each gate's result; the
ledger's three counts; what C's statement now assumes about her, in plain words; every
declaration of section 1's second list that did not check out; anything you could not do and
why.
