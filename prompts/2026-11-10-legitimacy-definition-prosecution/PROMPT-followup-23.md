# Twenty-third follow-up: reward, welfare and the setting over time

Dispatched 2026-11-28 by the maintainer through a Claude Fable 5.2 session, which wrote this
prompt. You are the executor. You have write scope on this branch
(`round/2026-11-10-legitimacy-definition-prosecution-followup-15`, pull request #149) for the
paths named below. Read `AGENTS.md` first; it binds you. The twenty-second follow-up put the
statement against plain telling on record. This follow-up puts on record what was proved from it
on 27 and 28 November about reward and welfare, and then goes further in three named directions.
It has a research part: where a direction fails, the failure and its smallest case are the
deliverable.

## 1. Where things stand

The maintainer's aim for this stage: safety theorems with real content, connecting the statement
to the corrigibility result (`DeconfusingCorrigibility.lean`). An outside consultation on that
question (27 November; fresh session, empty folder, read-only, no project context) made these
points, which the work below takes as its starting place:

- The statement can constrain how he influences her; it does not by that alone make her rating
  safe to maximise. Keep apart her welfare, her report, and an estimate of the first.
- The corrigibility result's Theorem 3(b) compares realised score with *his estimate* of
  alternatives; its legitimacy gate has no minimum penalty; a long-run rate is weak against
  irreversible failures; an authority-respecting action need not be a legitimate one.
- The likeliest failure: an optimiser finds legitimate ways to improve the evaluator and not the
  outcome.

What was then found, in scratch:

1. **Reward integrity.** Under the statement, her rating of a thing differs from her rating on his
   views by at most the *residual*, the weighted disagreement plain telling leaves
   (`reward_integrity`); and from her rating as plain telling would leave it by at most the same
   (`beyond_telling_le_residual`).
2. **Three terms.** Reward differs from welfare (her rating as she evaluated at the start, on the
   facts) by at most residual + drift + his error (`three_terms`).
3. **The plug-in.** The corrigibility result's Theorem 3(b) restated in welfare with an allowance
   (`best_interests_in_welfare`).
4. **A graded penalty** at a price of at least the weight makes a step outside the permitted
   range not pay (`no_gain_outside`).
5. **Drift.** Endorsing each step does not bound the whole (`ratchet`); a per-decision limit and a
   return to anchor every m decisions bound drift by m times the limit
   (`drift_between_checkins`).
6. **An optimiser restricted to legitimate conduct** (two small models). In one decision it
   corrects her selectively and prefers outcomes where leftover disagreement is favourable; the
   loss never exceeds the residual and is nil when plain telling is clear. Over time, with a
   *capped* reward (the smaller of her rating and her rating as plain telling would leave it),
   selective persuasion earns nothing; shifting what she cares about is untouched by the cap and
   by a check-in at which she merely takes her present weights as hers, and is contained by a
   check-in that returns her to an anchor or by a bound on how far her weights may go.

**Maintainer positions of 27 and 28 November**, to land as dated `DECISIONS.md` entries, stated as
rules: genuine safety theorems are the present aim; the model on histories is kept while it is
plausibly helpful, and its present role is the setting over time (her views and her weights as a
state, his options moving it, plain telling as the comparison branch, check-ins as anchors,
audits), not the computation of what she would have judged. Restore item 157 in that form.

**A choice made by the dispatching session, not a ruling:** in the model over time, welfare was
taken to be her rating with her *starting* weights on *her own* views after plain telling, so that
disagreement she keeps after being told counts as her judgement. Record it as agent-decided,
reversible, with the alternative (her rating on his views, or on the facts) named, and queue it
only if you can say what the maintainer has that you lack.

## 2. Inputs

In `/Users/anson/hub/scratch/legit-2026-11-20/`:

- `worked/LegitPlain.lean` — the scratch Lean as it now stands (typechecks, no warnings). The
  declarations named above are new since the twenty-second follow-up; everything else in it is
  already in `LegitimacyPlainTelling.lean`.
- `adv/optimiser.py` (one decision), `adv/history.py` (over time): the two models, exploration
  code, one seed each.
- `review-1123/BRIEF21.md`, `REPLY21.md` — the consultation. `review-1123/BRIEF16.md`,
  `REPLY16.md` — the sixteenth outside review, which the twenty-second follow-up found missing
  from the record.
- `/Users/anson/hub/notes/Legitimacy: back to the disclosure rule (2026-11-26).md`, sections from
  "Outside consultation on the safety mathematics" on. **A private page: rewrite, do not copy**,
  and take nothing personal from it.

## 3. Deliverables

Work in this order. Commit and push to `origin` after each.

**A. What is proved, on record.** A new file
`lean/Workspace/Deference/Contrib/LegitimacyReward.lean` importing `LegitimacyPlainTelling.lean`,
holding the eight declarations of section 1 and what they need, in the repository's register, with
`#print axioms` on every theorem and no `maxHeartbeats`. For each theorem, a term inhabiting its
whole hypothesis package. For `three_terms`, three instances in which exactly one of the three
terms is not zero and carries the whole difference. Keep every statement as it is; a change is a
declared deviation.

**B. The cumulative statement.** In the same file, a model of a history sufficient to state and
prove: with the capped reward and anchoring check-ins, total reward minus total welfare over K
decisions is at most K times (the check-in interval times the per-decision limit times a bound on
the size of his views), plus nothing for persuasion. Choose the definitions; say which hypotheses
are assumptions about her, about him, and about the setting. Then the same with the uncapped
reward, where the residual enters. Then compose with `best_interests_in_welfare`. If the statement
as worded here is false, give the smallest case and the nearest true statement.

**C. Estimating the cap.** The capped reward needs her rating as plain telling would have left it,
which is not observed. State and prove, in a finite model, what randomised audits identify: on a
known fraction of decisions, chosen independently of everything else, plain telling is what is
actually used. At least: an unbiased estimate of the average plain-telling rating of the policy
he follows, and what it does not identify (anything about a single decision; any joint statement
about what she would have done under both). A concentration bound may enter as a named hypothesis
of the statement that uses it, never as an axiom. Then say, as a theorem or as a counterexample,
whether a reward built from audit decisions alone removes the incentive for selective persuasion,
and what it does to the incentive to shift her weights.

**D. The setting over time, as a checked model.** Under `account/`, the model of `adv/history.py`
rewritten in exact arithmetic and wired into `run.py`, with:

1. several seeds and sizes, and each number in the report recomputed by the runner;
2. the adviser who shifts her weights replaced by one who plans: on an instance small enough to
   solve exactly, the reward-optimal policy within the rules, by dynamic programming or
   exhaustive search; report whether it does worse to her than the fixed rule did;
3. the audit mechanism of C as a third reward rule;
4. a table of the kind in section 1, item 6, for every combination that makes sense.

This model is the present form of the interpretation on histories. Say in
`account/interpretation/INTERPRETATION.md` what of the earlier history model it keeps, what it
drops, and why; do not edit the earlier model's code.

**E. The anchor.** A page `account/VALUE_CHANGE.md` section (that file exists; add a dated section
and a status line, do not rewrite its earlier content) stating the present position on change in
what she values: the position in words; the three conceded gaps; what `ratchet`,
`drift_between_checkins` and the model of D show; and the two candidate anchors (a return to her
last check-in; a bound on distance from where she started) with what each needs that is not yet
defined. This is where the authority side is needed; say exactly what is asked of it and file the
attention item.

**F. The reviews.** `BRIEF21`/`REPLY21` and `BRIEF16`/`REPLY16` verbatim beside the others, each
with a note of what was checked. For the consultation, a table: each of its claims about the
corrigibility result, and whether the Lean of that result bears it out (check them; two were
checked by the dispatching session by reading, not by building anything).

**G. The record.** `account/PLAIN_TELLING_STATEMENT.md` gains a section on reward and welfare and
its "not shown" list is brought up to date. `account/LEDGER.md`, `CURRENT.md`, `DECISIONS.md`
(entries and queue), items through their nodes (restore 157 as above; file what C and E need),
`VERDICTS.md`, every `PROVENANCE.md`, `state/rounds.json`, the generated `graph/` files. The
question the twenty-second follow-up recorded, that "wider than non-manipulation provided it
includes it" is not shown and is false in one respect, stays queued; add to its entry what the
optimiser models show about that respect (using a mistake plain telling would also leave is
exactly the selective correction of section 1, item 6).

**H. The report and the pull request.** A section *Twenty-third follow-up* in `REPORT.md`; the
body of pull request #149 updated. The merge stays reserved to the maintainer and auto-merge stays
off.

**I. The gates.** The round's `run.py`; `python3 tests/run.py` and the axiom audit, in the
background with a long timeout, waited for; `python3 -m checkers.graph --root .`;
`python3 -m checkers.workspace_state --check`.

## 4. Constraints

- You edit no checker, test or workflow, and you do not edit `DeconfusingCorrigibility.lean`. Do
  not contact the outside model.
- Theorem-bearing Python uses exact rationals.
- Nothing from Noggle's book enters but citations by author, title and section.
- This worktree's hook refuses compound shell commands and heredocs: single commands, longer
  scripts in files under `/tmp`. Python is `~/.local/bin/python3.13`.
- Build with `~/.claude/scripts/safe-lake.sh` after `~/.claude/scripts/resource-guard.sh check`.
- Commits are signed off (`git commit -s`) and carry the trailers `Model: Claude Fable 5.2
  (Anthropic)` and `Prompt-author-model: Claude Fable 5.2 (Anthropic)`, and no co-author line.
  Push to `origin` only. Stay on the branch.
- New names ship provisional and are listed in the report and the pull request.
- Where this dispatch is wrong about a fact, a path or a count, correct it in the report.

## 5. On return

Your last message states, in this order: the commits; for B, C and D.2 each, whether the result
is a theorem, a counterexample or neither, in one sentence; each gate's result; the ledger's three
counts; what is now the strongest statement connecting the legitimacy statement to the
corrigibility result, in plain words, and its weakest hypothesis; anything you could not do and
why.
