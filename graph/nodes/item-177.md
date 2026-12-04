---
id: item-177
kind: leaf
leaf_kind: route
given: degradation.selection-lemma@valid
action: "Execute item 177 per its deliverable shape and acceptance check: An efficient forecaster meeting ordinary calibration under a discontinuous rule of choosing."
who: agent
item: "177"
title: "An efficient forecaster meeting ordinary calibration under a discontinuous rule of choosing"
section: "Normativity line — legitimacy"
maintainer_order: 190
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise `test-supported` — for the rule 'take the act iff its price is below 1/2' and for a maximiser of the score with near-ties: an efficiently computable procedure producing prices that meet ordinary calibration against that rule along a stated class of tests, with the class stated; or a proof that none exists for a stated class; and what the lemma's conclusion leaves uncontrolled on the decisions where the prices hover."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`, with the residuals of the threshold rule (`r39.threshold` of the round's runner) as checks that stay green."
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
Item 177, An efficient forecaster meeting ordinary calibration under a discontinuous rule of choosing, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise `test-supported` — for the rule 'take the act iff its price is below 1/2' and for a maximiser of the score with near-ties: an efficiently computable procedure producing prices that meet ordinary calibration against that rule along a stated class of tests, with the class stated; or a proof that none exists for a stated class; and what the lemma's conclusion leaves uncontrolled on the decisions where the prices hover.

## Source
ATTENTION.md, item 177 (An efficient forecaster meeting ordinary calibration under a discontinuous rule of choosing); its context: `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.

## Notes
Filed by the round `2026-12-03-in-fact-calibration` (prompts/2026-12-03-in-fact-calibration, PROMPT.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §5, last paragraph. Under a discontinuous rule of choosing, ordinary
calibration is met only by prices that hover at the discontinuity: for the rule "take the act
iff its price is below 1/2" the distances of the price from 1/2 are summable and the frequency
of taking the act tends to 1/2 (checks `r39.threshold`, `r39.threshold.constant`,
`r39.threshold.scale`). That such prices exist is shown by a probabilistic argument, which is
not an efficient forecaster and is not formalised. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`; `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.
*Consumed by:* item 176, part (c), and item 150.
