---
id: item-167
kind: leaf
leaf_kind: route
given: her-record-join@valid
action: "Execute item 167 per its deliverable shape and acceptance check: The agenda: his choice of which decisions she faces, against the order a plain telling would leave."
who: agent
item: "167"
title: "The agenda: his choice of which decisions she faces, against the order a plain telling would leave"
section: "Normativity line — legitimacy"
maintainer_order: 183
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` — in a file beside `lean/Workspace/Deference/Contrib/LegitimacyAdmissible.lean`: (a) a sequence of `LegitimacyAdmissible.Decision`s under his conduct and the sequence she would face where he only ever plainly told her, each with the record it leaves; (b) a condition on his conduct that compares the two sequences, stated in the objects of `Problem` and `Reading`; (c) the theorem that `Legit 0 τ 0` at every decision together with the condition gives the same holding at every time, or the smallest instance in which both hold and the holdings differ, with the nearest true statement; (d) an instance in which `Legit 0 0 0` holds at every decision, the condition fails, and the holding his sequence leaves forbids what the telling's sequence leaves her permitted; (e) a statement of how the condition stands to `LegitimacyOwnValues.follows_telling_path`, whose state is whatever its step reads, with the record as that state; (f) a term inhabiting the hypothesis package of each theorem."
acceptance: "The `lean` job green: the file builds, every theorem is under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option; the instances and inhabitants are declarations of the file; `JOIN.md` §4 of the round `2026-11-29-value-change-and-her-record` amended with what was found."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record}
  - {kind: decision, ref: 2026-11-29--value-change-and-her-record-round}
context: ["projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/HER_RECORD.md", "projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/JOIN.md", "lean/Workspace/Deference/Contrib/LegitimacyRecord.lean", "lean/Workspace/Deference/Contrib/LegitimacyAdmissible.lean", "lean/Workspace/Normativity/Contrib/PrecedentHolding.lean", "lean/Workspace/Normativity/Contrib/AssessedConduct.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 167, The agenda: his choice of which decisions she faces, against the order a plain telling would leave, is delivered in the shape its entry states: `lean-proved` — in a file beside `lean/Workspace/Deference/Contrib/LegitimacyAdmissible.lean`: (a) a sequence of `LegitimacyAdmissible.Decision`s under his conduct and the sequence she would face where he only ever plainly told her, each with the record it leaves; (b) a condition on his conduct that compares the two sequences, stated in the objects of `Problem` and `Reading`; (c) the theorem that `Legit 0 τ 0` at every decision together with the condition gives the same holding at every time, or the smallest instance in which both hold and the holdings differ, with the nearest true statement; (d) an instance in which `Legit 0 0 0` holds at every decision, the condition fails, and the holding his sequence leaves forbids what the telling's sequence leaves her permitted; (e) a statement of how the condition stands to `LegitimacyOwnValues.follows_telling_path`, whose state is whatever its step reads, with the record as that state; (f) a term inhabiting the hypothesis package of each theorem.

## Source
ATTENTION.md, item 167 (The agenda: his choice of which decisions she faces, against the order a plain telling would leave); its context: `projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/HER_RECORD.md`, `projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/JOIN.md`, `lean/Workspace/Deference/Contrib/LegitimacyRecord.lean`, `lean/Workspace/Deference/Contrib/LegitimacyAdmissible.lean`, `lean/Workspace/Normativity/Contrib/PrecedentHolding.lean`, `lean/Workspace/Normativity/Contrib/AssessedConduct.lean`.

## Notes
Filed by the round 2026-11-29-value-change-and-her-record (prompts/2026-11-29-value-change-and-her-record, PROMPT.md §3 D) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`JOIN.md` §4, third row; `HER_RECORD.md` §4, second row.

Where her record is silent, whichever decision she meets first becomes her holding and forbids the
other (`LegitimacyRecord.order_shapes_holding`), and each of two decisions is hers if it is the
first she meets and neither if she meets it second, with his conduct satisfying the statement at
both (`Witness.agenda_decides` in `LegitimacyAdmissible.lean`). The statement is about his conduct
at a decision and says nothing of which decisions come before her or in what order. The outside
review of the formulation with her real values inside the definition made the same point of a state
that his conduct changes now and that changes her values later
(`REVIEW-astra-22.md`, finding 3; `LegitimacyOwnValues.values_not_the_whole_state`): with the
record as the state, an order of decisions is such a change. Wanted: a condition on the agenda
against the agenda a plain telling would leave, and whether the statement at each decision with
that condition gives the same holding.
No maintainer decision is waited on. A Lean headline registers at merge.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `HER_RECORD.md` and `JOIN.md` in the round directory `projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record`; `LegitimacyRecord.lean` and `LegitimacyAdmissible.lean` under `lean/Workspace/Deference/Contrib/`; `PrecedentHolding.lean` and `AssessedConduct.lean` under `lean/Workspace/Normativity/Contrib/`.
*Consumed by:* item 161 (what is asked of the authority side on change in what she values) and the round that next works on the setting over time.
