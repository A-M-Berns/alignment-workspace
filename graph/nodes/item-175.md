---
id: item-175
kind: leaf
leaf_kind: task
action: "Execute item 175 per its deliverable shape and acceptance check: Calibration on the act he takes, from ordinary calibration of prices that resolve whatever he does."
who: agent
item: "175"
title: "Calibration on the act he takes, from ordinary calibration of prices that resolve whatever he does"
section: "Normativity line — legitimacy"
maintainer_order: 188
difficulty: "closed-form"
heading_notes: " — *answered by `degradation.selection-lemma`*"
project: normativity.legitimacy
dispatchable: false
item_status: open
deliverable: "`lean-proved` — in `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`: a class of tests with values in `[0, 1]` closed under multiplication by Lipschitz `[0, 1]`-valued functions of the prices; ordinary calibration of a price sequence for an outcome sequence along the class; for a finite type of acts and an arbitrary sequence of acts taken, the theorem that calibration of each act's two prices gives calibration of the clipped-ratio forecast on the act taken; a term inhabiting the hypothesis package."
acceptance: "The `lean` job green: the file builds, the theorem is under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option, no `axiom` declaration standing in for a Logical Induction fact; `python3 -m checkers.run` passes with `degradation.selection-lemma` present."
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
Item 175, Calibration on the act he takes, from ordinary calibration of prices that resolve whatever he does, is delivered in the shape its entry states: `lean-proved` — in `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`: a class of tests with values in `[0, 1]` closed under multiplication by Lipschitz `[0, 1]`-valued functions of the prices; ordinary calibration of a price sequence for an outcome sequence along the class; for a finite type of acts and an arbitrary sequence of acts taken, the theorem that calibration of each act's two prices gives calibration of the clipped-ratio forecast on the act taken; a term inhabiting the hypothesis package.

## Source
ATTENTION.md, item 175 (Calibration on the act he takes, from ordinary calibration of prices that resolve whatever he does); its context: `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.

## Notes
Filed by the round `2026-12-03-in-fact-calibration` (prompts/2026-12-03-in-fact-calibration, PROMPT.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §6. His forecast for the act he goes on to take is selected by his own
maximisation, and forecasts each unbiased unconditionally can be wrong on the chosen act at
every decision (`Necessity.selection_bias`). For each act two quantities resolve at every
decision whatever he does: whether he took it, and the outcome times whether he took it.
Delivered as `selection`, registered `degradation.selection-lemma`: calibration of the two
prices gives calibration of their clipped ratio on the act taken, for any rule of choosing.
Ordinary calibration is a hypothesis of the theorem.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`; `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.
*Consumed by:* item 172, items 176 and 177, and item 150.
