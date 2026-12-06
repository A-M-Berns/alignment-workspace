---
id: item-186
kind: leaf
leaf_kind: route
given: gate.listed-event-cap@valid
action: "Execute item 186 per its deliverable shape and acceptance check: What the composition with the corrigibility theorems needs from the cap."
who: agent
item: "186"
title: "What the composition with the corrigibility theorems needs from the cap"
section: "Normativity line — legitimacy"
maintainer_order: 199
difficulty: "open"
heading_notes: " — *2026-12-05: the unsupplied hypotheses are listed; no joint statement is in Lean*"
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a verification document with an exact model under `tests/run.py` — the cap stated in the vocabulary of `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`: which of that file's objects is the executed record, which acts are departures from a declared reference policy, and whether its violation count is an event with a finite witness on the executed record; the hypotheses under which the cap and a theorem of that file hold of one process together, and the conclusion they give jointly; and each hypothesis of the cap that the corrigibility setting does not supply, named."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the list of unsupplied hypotheses present in the verification document."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event}
  - {kind: decision, ref: 2026-12-04--cap-on-listed-event-next}
  - {kind: decision, ref: 2026-12-04--cap-on-listed-event-recorded}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem}
  - {kind: decision, ref: 2026-12-05--design-theorem-rulings}
  - {kind: decision, ref: 2026-12-05--design-theorem-recorded}
context: ["projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/VERIFICATION.md", "lean/Workspace/Deference/Contrib/ExposureGate.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 186, What the composition with the corrigibility theorems needs from the cap, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise a verification document with an exact model under `tests/run.py` — the cap stated in the vocabulary of `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`: which of that file's objects is the executed record, which acts are departures from a declared reference policy, and whether its violation count is an event with a finite witness on the executed record; the hypotheses under which the cap and a theorem of that file hold of one process together, and the conclusion they give jointly; and each hypothesis of the cap that the corrigibility setting does not supply, named.

## Source
ATTENTION.md, item 186 (What the composition with the corrigibility theorems needs from the cap); its context: `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/ExposureGate.lean`.

## Notes
Filed by the round `2026-12-04-cap-on-listed-event` (prompts/2026-12-04-cap-on-listed-event, PROMPT.md) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
The ruling of 4 December 2026 (`DECISIONS.md`, `2026-12-04--cap-on-listed-event-next`) puts
the composition with the corrigibility theorems after the cap, and with corrigibility and not
with the authorship conditions. The composition is item 150, whose entry is worded against the
plain-telling statement of November; this item is the part of it that concerns the cap. The
cap is about one listed event on the executed record under assumed compliance
(`STATEMENT.md` §4); the corrigibility theorems bound a rate of violations
(`Sequential.theorem3a`). Whether a violation is such an event, and what the reference policy
is in that setting, are open. No maintainer decision is waited on for the statement; what a
good reference contains (`DECISIONS.md`, *Awaiting the author*) changes the exposure the bound
is relative to.

The round `2026-12-05-design-theorem` answers the descriptive half. `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md` §14
states the cap as a companion to the design theorem, on paper with a first time at which he
undercharges an act in place of the truth leaving the credible set, and
`projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md`, *Item 186*, lists the six hypotheses of the cap that the sequential
setting of `lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `lean/Workspace/Deference/Contrib/DesignExploration.lean` does not supply: a law for the next observation, a class of models
containing it, a listed event with a finite witness (a violation count enters only through
an event about it), the reference policy as a function of the executed record, the credible
set with a charge and a lifetime budget, and a finite horizon. Open: a statement of the cap
and a theorem of the corrigibility setting about one process, in Lean. A one-off event with
no law of the world is item 190.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event`; `lean/Workspace/Deference/Contrib/ExposureGate.lean`.
*Consumed by:* item 150.
