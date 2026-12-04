---
id: item-178
kind: leaf
leaf_kind: route
given: degradation.realised-net-change@valid
action: "Execute item 178 per its deliverable shape and acceptance check: A bound on her realised harm, as against her net change in loss."
who: agent
item: "178"
title: "A bound on her realised harm, as against her net change in loss"
section: "Normativity line — legitimacy"
maintainer_order: 191
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise `test-supported` — a bound, in each recurring admissible class, on the weighted sum of the positive parts of her realised changes in loss, under stated further hypotheses (for instance a priced forecast of the positive part of each change, charged in place of the positive part of the forecast), each hypothesis shown needed by an instance; with the cancellation inside one quantity (`Necessity.cancellation`) and the sharp-selection construction of `STATEMENT.md` §7 as instances the bound must exclude or name as outside it."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the two instances present as declarations or checks."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration}
  - {kind: decision, ref: 2026-12-03--in-fact-as-no-identifiable-error}
  - {kind: decision, ref: 2026-12-03--in-fact-calibration-recorded}
context: ["projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md", "lean/Workspace/Deference/Contrib/CalibratedDegradation.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 178, A bound on her realised harm, as against her net change in loss, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise `test-supported` — a bound, in each recurring admissible class, on the weighted sum of the positive parts of her realised changes in loss, under stated further hypotheses (for instance a priced forecast of the positive part of each change, charged in place of the positive part of the forecast), each hypothesis shown needed by an instance; with the cancellation inside one quantity (`Necessity.cancellation`) and the sharp-selection construction of `STATEMENT.md` §7 as instances the bound must exclude or name as outside it.

## Source
ATTENTION.md, item 178 (A bound on her realised harm, as against her net change in loss); its context: `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.

## Notes
Filed by the round `2026-12-03-in-fact-calibration` (prompts/2026-12-03-in-fact-calibration, PROMPT.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §12, limits 2 and 6. `Setting.claim3` bounds her realised net change in loss
on a quantity, in a recurring admissible class, by his realised pay there over the rate. It
does not bound the positive part of her realised changes: gains and losses inside one quantity
cancel before the charge (forecast change `0`, forecast of the positive part `3/16`, check
`r38.cancel`), and under calibration along every admissible test all of her realised worsening
can sit at decisions where his forecast, and so the charge, is zero (`STATEMENT.md` §7, the
sharp version). No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`; `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.
*Consumed by:* item 173 (cumulative drift and irreversible acts), and the round that writes the account up.
