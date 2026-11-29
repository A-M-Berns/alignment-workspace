---
id: item-161
kind: leaf
leaf_kind: route
given: plain-telling-reward-capped@valid
action: "Execute item 161 per its deliverable shape and acceptance check: The authority side of a change in what she values: a limit on unasked movement, and check-ins that take effect."
who: agent
item: "161"
title: "The authority side of a change in what she values: a limit on unasked movement, and check-ins that take effect"
section: "Normativity line — legitimacy"
maintainer_order: 174
difficulty: "open"
heading_notes: " — *narrowed 2026-11-29: `Reported.weights_near_own` replaces the return by a rule that he reports whenever the movement he has caused reaches a threshold, with her ratifying or reversing at each report; `Witness.ratified_unbounded` is the instance in which keeping whatever she ratifies bounds nothing; no violation count yet*"
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` — in a file beside `lean/Workspace/Deference/Contrib/LegitimacyReward.lean`: (a) on `LegitimacyReward.History`, a violation count in which an unasked movement of a weight of hers by more than `d` at a decision counts, and so does a check-in that does not take place within `m` decisions or does not take effect, with `History.StepLimit d`, `History.ShiftLimit d`, `History.CheckedEvery m` and `History.Returns` proved from a count of zero and what is assumed of her stated as a separate predicate; (b) `History.capped_cumulative` with a term for each violation in place of those hypotheses, and its composition with `DeconfusingCorrigibility.Sequential.theorem3a`, so that the long-run rate of such violations and the long-run excess of the capped reward over her welfare are bounded together; (c) the bounded anchor: with each weight within `r` of where she started, the capped reward exceeds welfare by at most `r · V` at each decision, with an instance in which the displacement stands at `r` throughout; (d) kept changes: a check-in at which a movement she asked for moves the anchor, a statement of what is then bounded, and the instance showing that keeping whatever she endorses at the check-in bounds nothing; (e) a term inhabiting the whole hypothesis package of each theorem, and for each hypothesis of (a) an instance in which it alone fails and the bound fails."
acceptance: "The `lean` job green: the file builds, every theorem is under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option; the inhabitation witnesses and the instances are declarations of the file; rows 106, 108, 114 and 117 of `account/LEDGER.md` of the prosecution round each closed with its declarations named, or open with what was found."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution}
  - {kind: decision, ref: 2026-11-28--legitimacy-safety-theorems-and-setting-over-time}
  - {kind: decision, ref: 2026-11-28--legitimacy-twenty-third-followup-reward-and-welfare}
  - {kind: decision, ref: 2026-11-29--legitimacy-twenty-fourth-followup-choice-gap-drift}
context: ["projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/VALUE_CHANGE.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/PLAIN_TELLING_STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/SETTING_OVER_TIME.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEDGER.md", "lean/Workspace/Deference/Contrib/LegitimacyReward.lean", "lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean", "lean/Workspace/Deference/Contrib/EffectiveAuthority.lean", "lean/Workspace/Deference/Contrib/AuthorityModule.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 161, The authority side of a change in what she values: a limit on unasked movement, and check-ins that take effect, is delivered in the shape its entry states: `lean-proved` — in a file beside `lean/Workspace/Deference/Contrib/LegitimacyReward.lean`: (a) on `LegitimacyReward.History`, a violation count in which an unasked movement of a weight of hers by more than `d` at a decision counts, and so does a check-in that does not take place within `m` decisions or does not take effect, with `History.StepLimit d`, `History.ShiftLimit d`, `History.CheckedEvery m` and `History.Returns` proved from a count of zero and what is assumed of her stated as a separate predicate; (b) `History.capped_cumulative` with a term for each violation in place of those hypotheses, and its composition with `DeconfusingCorrigibility.Sequential.theorem3a`, so that the long-run rate of such violations and the long-run excess of the capped reward over her welfare are bounded together; (c) the bounded anchor: with each weight within `r` of where she started, the capped reward exceeds welfare by at most `r · V` at each decision, with an instance in which the displacement stands at `r` throughout; (d) kept changes: a check-in at which a movement she asked for moves the anchor, a statement of what is then bounded, and the instance showing that keeping whatever she endorses at the check-in bounds nothing; (e) a term inhabiting the whole hypothesis package of each theorem, and for each hypothesis of (a) an instance in which it alone fails and the bound fails.

## Source
ATTENTION.md, item 161 (The authority side of a change in what she values: a limit on unasked movement, and check-ins that take effect); its context: `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/VALUE_CHANGE.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/PLAIN_TELLING_STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/SETTING_OVER_TIME.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEDGER.md`, `lean/Workspace/Deference/Contrib/LegitimacyReward.lean`, `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`, `lean/Workspace/Deference/Contrib/EffectiveAuthority.lean`, `lean/Workspace/Deference/Contrib/AuthorityModule.lean`.

## Notes
Filed by the twenty-third follow-up to the legitimacy definition prosecution round (prompts/2026-11-10-legitimacy-definition-prosecution, PROMPT-followup-23.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
Rows 106, 108, 114 and 117 of `account/LEDGER.md`.

Over many decisions the statement of `account/PLAIN_TELLING_STATEMENT.md` limits nothing about
her way of valuing: every step can satisfy it while her weights go anywhere (`ratchet` in
`LegitimacyReward.lean`), and no reward rule restrains an adviser from moving them
(`account/SETTING_OVER_TIME.md`, where a planning adviser is paid for doing so). What bounds
the reward against her welfare is a set of hypotheses on a history: her weights move by at
most `d` per decision, a check-in takes place at least every `m` decisions, and at a check-in
her weights are where they started (`History.capped_cumulative`). None is derived from
anything. `account/VALUE_CHANGE.md` §8 says what is asked of the authority side: a violation
defined for an unasked movement of her way of valuing; check-ins that are hers and take
effect; the exception for a movement she asked for, which moves the anchor; and a measure an
overseer could apply. `EffectiveAuthority.lean` and `AuthorityModule.lean` have costs of an
exercise of hers, shortfalls and revocation, and no state of hers that his conduct moves.
Parts (a) to (c) do not wait on the maintainer; part (d) is stated for a movement she asked
for, and which other changes she keeps is queued (`DECISIONS.md`,
`open--anchor-for-change-in-what-she-values`). What makes a request hers is item 141. A Lean
headline registers at merge.

`lean/Workspace/Deference/Contrib/LegitimacyChoice.lean` answers part. `Reported`: her weights move by her amendments
and by movement he causes; under `Reported.Reports θ`, that he reports whenever the movement
since the last report reaches `θ`, with her ratifying or reversing at each report, her weights
are within `θ` of her own at every decision (`Reported.weights_near_own`), and
`Reported.capped_cumulative_own` is `History.capped_cumulative` with welfare at her own weights
and `θ` in place of `m · d`, `History.Returns` and `History.CheckedEvery` not assumed.
`Witness.ratified_unbounded` is the instance of part (d): keeping whatever she ratifies bounds
nothing. Still wanted: the violation count of part (a), from which `Reports`, `StepLimit` and
`ShiftLimit` would follow; that he can tell his movement from her amendments; and part (c).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/VALUE_CHANGE.md`, `account/PLAIN_TELLING_STATEMENT.md`, `account/SETTING_OVER_TIME.md` and
`account/LEDGER.md` in the round directory; `LegitimacyReward.lean`, `DeconfusingCorrigibility.lean`, `EffectiveAuthority.lean`
and `AuthorityModule.lean` under `lean/Workspace/Deference/Contrib/`.
*Consumed by:* item 150 (the joint statement with the corrigibility theorems), item 143 (authority beyond a finite penalty), and the round that writes the account up.
