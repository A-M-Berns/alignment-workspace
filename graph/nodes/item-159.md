---
id: item-159
kind: leaf
leaf_kind: route
given: plain-telling-reward-capped@valid
action: "Execute item 159 per its deliverable shape and acceptance check: How the facts the accuracy condition would score could be observed."
who: agent
item: "159"
title: "How the facts the accuracy condition would score could be observed"
section: "Normativity line — legitimacy"
maintainer_order: 171
difficulty: "open"
heading_notes: " — *narrowed 2026-11-28: her rating under a plain telling is estimable without bias from randomised audits, and nothing about a single decision or about her two ratings jointly is (`Audit.audit_unbiased`, `Witness.cap_not_identified`); the quantities the long-run theorems score are not yet classified*"
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise `test-supported` — for a stated record of what is observed after each decision (what she does; her answers to stated questions; what happens under a plain telling when one is given in place of his conduct by a stated randomisation), each quantity the long-run theorems of `lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean` score (that she did what, with his views substituted, she would rate well below another option; that under the clear plain telling she would have fallen short of her own rating; that a course went on to an end her evaluation at its start rates below its not going on; that his forecast was off) classified as a function of the record, estimable from it without bias, or neither, with an exact instance separating each pair of classes; `long_run_informed` and `long_run_not_led_astray` proved with their sequences replaced by observed ones under identification assumptions stated as predicates; `NoSignalBeats` for a class of signals that stands for what he knows and she has not been told, in place of the two constant ones; a term inhabiting each hypothesis package; and an instance in which an identification assumption fails and the conclusion fails."
acceptance: "The `lean` job green for any Lean: the file builds, every theorem is under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option, and the inhabitation witnesses and the failing instance are declarations of the file; `python3 run.py` in `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution` green with a status for each quantity computed in exact rationals; rows 86 and 92 of `account/LEDGER.md` of the prosecution round each closed with its declarations named, or open with what was found."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution}
  - {kind: decision, ref: 2026-11-27--legitimacy-twenty-second-followup-plain-telling}
  - {kind: decision, ref: 2026-11-28--legitimacy-twenty-third-followup-reward-and-welfare}
context: ["projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/PLAIN_TELLING_STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEDGER.md", "lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean", "lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean", "prompts/2026-11-10-legitimacy-definition-prosecution/REVIEW-astra-followup-22.md", "prompts/2026-11-10-legitimacy-definition-prosecution/REVIEW-astra-followup-21.md"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 159, How the facts the accuracy condition would score could be observed, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise `test-supported` — for a stated record of what is observed after each decision (what she does; her answers to stated questions; what happens under a plain telling when one is given in place of his conduct by a stated randomisation), each quantity the long-run theorems of `lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean` score (that she did what, with his views substituted, she would rate well below another option; that under the clear plain telling she would have fallen short of her own rating; that a course went on to an end her evaluation at its start rates below its not going on; that his forecast was off) classified as a function of the record, estimable from it without bias, or neither, with an exact instance separating each pair of classes; `long_run_informed` and `long_run_not_led_astray` proved with their sequences replaced by observed ones under identification assumptions stated as predicates; `NoSignalBeats` for a class of signals that stands for what he knows and she has not been told, in place of the two constant ones; a term inhabiting each hypothesis package; and an instance in which an identification assumption fails and the conclusion fails.

## Source
ATTENTION.md, item 159 (How the facts the accuracy condition would score could be observed); its context: `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/PLAIN_TELLING_STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEDGER.md`, `lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean`, `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`, `prompts/2026-11-10-legitimacy-definition-prosecution/REVIEW-astra-followup-22.md`, `prompts/2026-11-10-legitimacy-definition-prosecution/REVIEW-astra-followup-21.md`.

## Notes
Filed by the twenty-second follow-up to the legitimacy definition prosecution round (prompts/2026-11-10-legitimacy-definition-prosecution, PROMPT-followup-22.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
Rows 86 and 92 of `account/LEDGER.md`.

The statement of `account/PLAIN_TELLING_STATEMENT.md` is by his lights: an adviser whose
picture of her is wrong or absent can satisfy it. A guarantee in fact needs a second
condition, on his forecasts. By the maintainer's rule 7 of 27 November its form is that
nothing she has not been told lets a competent predictor forecast where she is heading
better than what she was told. `LegitimacyPlainTelling.lean` has it for two constant signals
(`NoSignalBeats`, `shifts`) and proves long-run bounds from it, about real sequences that
nothing ties to events. What those sequences are meant as is counterfactual or inner: her
rating with his views substituted, what she would have done under a plain telling, where a
course ended by her evaluation at its start. The nineteenth outside review
(`REVIEW-astra-followup-22.md` in the round's prompts directory, answer 9) adds that
randomising between tellings identifies averages and not the joint event, and that her later
endorsement does not recover her starting evaluation; the fifteenth
(`REVIEW-astra-followup-21.md`) that an answer she gives at a check-in may report a state the
question changed. Wanted: what of this can be observed, under what assumptions, and the
long-run results for that. Second in the maintainer's ordering of 27 November. A Lean
headline registers at merge.

`lean/Workspace/Deference/Contrib/LegitimacyReward.lean` has the first of these for one quantity: where a plain telling
is what is used at decisions chosen independently with a known chance, her rating under a plain
telling is estimable without bias on average (`Audit.audit_unbiased`), and neither a single
decision's value nor anything about her rating under both is identified
(`Witness.cap_not_identified`). The quantities the long-run theorems score are not among those
classified. Item 162 carries the audit reward further.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/PLAIN_TELLING_STATEMENT.md` and `account/LEDGER.md` in the round directory;
`LegitimacyPlainTelling.lean` and `DeconfusingCorrigibility.lean` under `lean/Workspace/Deference/Contrib/`;
`REVIEW-astra-followup-22.md` and `REVIEW-astra-followup-21.md` in the round's prompts directory.
*Consumed by:* item 150 (the joint statement with the corrigibility theorems), item 147 (what an overseer can observe), and the round that writes the account up.
