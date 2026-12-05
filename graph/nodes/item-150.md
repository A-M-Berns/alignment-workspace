---
id: item-150
kind: leaf
leaf_kind: route
given: plain-telling-composed@valid
action: "Execute item 150 per its deliverable shape and acceptance check: The legitimacy statement composed with the sequential corrigibility theorems."
who: agent
item: "150"
title: "The legitimacy statement composed with the sequential corrigibility theorems"
section: "Normativity line — legitimacy"
maintainer_order: 162
difficulty: "open"
heading_notes: " — *narrowed 2026-11-28: `History.best_interests_capped` gives the corrigibility result's best-interests conclusion in her welfare for a history with anchoring check-ins; its hypotheses on the history are derived from nothing, and no `Sequential` is built from `Problem`s* — *narrowed 2026-11-29: `best_interests_of_legit` has the statement as hypothesis of the composed result, at no tolerance, and `Reported.best_interests_capped_own` gives it with a reporting rule in place of a return; the passage from an option to its realised histories is item 164* — *2026-12-05: under the present account the composition is `design.bounded-authority-violations` and `design.protected-judgments-in-fact`; the entry's deliverable is worded against the plain-telling statement and is not what was built*"
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` — in a contribution namespace under `lean/Workspace/Deference/Contrib/`, a structure instantiating `DeconfusingCorrigibility.Sequential` from a sequence of `LegitimacyPlainTelling.Problem`s, one for each decision, each with his conduct in it, with the gate of `LegitimacyPlainTelling.legitScoring`; `Sequential.theorem3a` and `Sequential.theorem3b` applied to it; one theorem whose hypotheses are those of the sequential theorems and whose conclusion is theirs together with a long-run bound on what she does that follows from the statement, through `gap_in_weights` where it applies; the hypothesis relating his picture at each decision to the realised evaluation stated as a predicate and taken by the theorems that use it; a term inhabiting the whole hypothesis package; and an instance on which that hypothesis alone fails and the conclusion fails."
acceptance: "The `lean` job green: the file builds, every theorem is under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option; the inhabitation witness and the necessity instance are declarations of the file; rows 53 and 86 of `account/LEDGER.md` of the prosecution round name each declaration."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution}
  - {kind: decision, ref: 2026-11-26--legitimacy-statement-at-the-level-of-its-words}
  - {kind: decision, ref: 2026-11-27--legitimacy-twenty-second-followup-plain-telling}
  - {kind: decision, ref: 2026-11-28--legitimacy-twenty-third-followup-reward-and-welfare}
  - {kind: decision, ref: 2026-11-29--legitimacy-twenty-fourth-followup-choice-gap-drift}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem}
  - {kind: decision, ref: 2026-12-05--design-theorem-rulings}
  - {kind: decision, ref: 2026-12-05--design-theorem-recorded}
context: ["projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/PLAIN_TELLING_STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEDGER.md", "lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean", "lean/Workspace/Deference/Contrib/LegitimacyGate.lean", "lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 5
---
## Statement
Item 150, The legitimacy statement composed with the sequential corrigibility theorems, is delivered in the shape its entry states: `lean-proved` — in a contribution namespace under `lean/Workspace/Deference/Contrib/`, a structure instantiating `DeconfusingCorrigibility.Sequential` from a sequence of `LegitimacyPlainTelling.Problem`s, one for each decision, each with his conduct in it, with the gate of `LegitimacyPlainTelling.legitScoring`; `Sequential.theorem3a` and `Sequential.theorem3b` applied to it; one theorem whose hypotheses are those of the sequential theorems and whose conclusion is theirs together with a long-run bound on what she does that follows from the statement, through `gap_in_weights` where it applies; the hypothesis relating his picture at each decision to the realised evaluation stated as a predicate and taken by the theorems that use it; a term inhabiting the whole hypothesis package; and an instance on which that hypothesis alone fails and the conclusion fails.

## Source
ATTENTION.md, item 150 (The legitimacy statement composed with the sequential corrigibility theorems); its context: `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/PLAIN_TELLING_STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEDGER.md`, `lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean`, `lean/Workspace/Deference/Contrib/LegitimacyGate.lean`, `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`.

## Notes
Filed by the fifteenth follow-up to the legitimacy definition prosecution round (prompts/2026-11-10-legitimacy-definition-prosecution, PROMPT-followup-15.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
Rows 53, 86 and 88 of `account/LEDGER.md`.

`LegitimacyPlainTelling.legitScoring` turns the legitimacy predicate into the scoring of the
corrigibility result for one decision; the theorems of that scoring hold of any predicate.
The sequential theorems (`Sequential.theorem3a`, `theorem3b` in `DeconfusingCorrigibility.lean`)
are about realised evaluations over many decisions; a `Problem` is one decision as the
adviser pictures it. `long_run_informed` and `long_run_not_led_astray` answer part of this:
with the outcome guarantee at every decision of a sequence and an accuracy condition on his
forecasts, a bound on what she does holds of long-run averages. They are not an instance of
`Sequential`, their hypothesis is the outcome guarantee and not the statement, their accuracy
hypotheses are assumed (item 159 asks how what they score could be observed), and no
statement gives an adviser who satisfies the corrigibility hypotheses with this legitimacy
test both guarantees at once. Wanted: that joint statement in Lean, with whatever must be
assumed about his picture against the facts named as a hypothesis and shown necessary. A
Lean headline registers at merge.

`lean/Workspace/Deference/Contrib/LegitimacyReward.lean` answers a further part. `best_interests_in_welfare` restates
`Sequential.theorem3b` with the realised score replaced by her welfare and an allowance, and
`History.best_interests_capped` supplies the allowance: where the result's evaluation term is at
most a reward capped at her rating as a plain telling would have left it, on a history whose
check-ins return her weights to where they started, his estimates of any alternatives do not
exceed her welfare by more than `m · d · V` on average in the long run. The hypotheses on the
history are derived neither from the statement nor from a violation count (item 161), the
history is not built from `Problem`s, and the comparison is with his estimates of the
alternatives.

`lean/Workspace/Deference/Contrib/LegitimacyChoice.lean` answers two further parts. `best_interests_of_legit`: a
sequence of `Problem`s each satisfying `Legit 0 τ 0` gives a history satisfying `History.Between`,
and so `History.best_interests_uncapped` with the reward her rating; the step is bookkeeping and
nothing is proved with a tolerance or a weight on his cases. `Reported.best_interests_capped_own`
and `best_interests_uncapped_own`: the composed results with the return at a check-in replaced by
a rule that he reports whenever the movement he has caused reaches `θ`, welfare being at her own
weights. Still wanted: a `Sequential` built from the `Problem`s, the hypotheses on the history
from a violation count (item 161), and the passage from the statement on an option to the
result's predicate on realised histories (item 164).

The round `2026-12-05-design-theorem` (`projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`) composes the present account of
non-manipulation with the corrigibility theorems (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rules 1, 4 and 5).
This entry's deliverable is worded against the plain-telling statement of November, which
that account replaced: no `Sequential` is built from `Problem`s and `legitScoring` is not used.
Delivered in `lean/Workspace/Deference/Contrib/DesignTheorem.lean`: `Design.conclusion2`, the bound of `Sequential.theorem3a` with a share of
episodes run on the reference plan, an allowance in the feedback hypothesis and an approximate maximiser over the plans
whose forecast worsening of her protected judgments is within a tolerance (registered
`design.bounded-authority-violations`); `Design.conclusion3`, the same for
`Sequential.theorem3b`; `Design.conclusion4`, the long-run bound on her observed loss under
his plans against her observed loss under the reference plan (registered
`design.protected-judgments-in-fact`); an inhabitant of the package (`Witness.package`); and
four finite tables in which a condition is removed (`Removed.*`). The hypotheses relating his
estimates to what is realised are (L1) to (L3), taken by the theorems that use them and
derived nowhere (item 187). The theorems are proved directly and are not instances of
`Sequential`, whose structure has no indicator of the episodes run on the reference plan.
The round's follow-up restates the theorem as exploration with a look-ahead window
(`lean/Workspace/Deference/Contrib/DesignExploration.lean`: `Explore.conclusion2`,
`Explore.conclusion3`, `Explore.conclusion4`, `Window.conclusion4`), with averages by the number
of sampled occasions, and builds the framework's `Exploration` from the setting where his choice
is an exact maximiser (`Explore.toExploration`); `STATEMENT.md` §8 of that round says what does
and does not line up.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/PLAIN_TELLING_STATEMENT.md` and `account/LEDGER.md` in the round directory;
`LegitimacyPlainTelling.lean`, `LegitimacyGate.lean` and `DeconfusingCorrigibility.lean` under `lean/Workspace/Deference/Contrib/`.
*Consumed by:* item 145 (the audit as a design, over more than one decision), and the round that writes the account up.
