---
id: item-212
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 212 per its deliverable shape and acceptance check: Composition across advisers: when advisers who each meet the constraint jointly leave her judgment no worse, and when they do not."
who: agent
item: "212"
title: "Composition across advisers: when advisers who each meet the constraint jointly leave her judgment no worse, and when they do not"
section: "Normativity line — legitimacy"
maintainer_order: 226
difficulty: "open research"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "A verification document, with `lean-proved` statements where they are in Lean and exact models under `tests/run.py` otherwise — for two or more advisers each meeting the guard of `STATEMENT.md` §2 against his own reference: (a) the exact two-adviser instance of `STATEMENT.md` §7.2 as a checked model, with each one's charge, the tolerance schedule under which both comply, and her loss against that under joint disclosure; (b) a condition on the advisers jointly (a joint reference, a shared record of what each discloses, a tolerance of zero, or another) under which Theorems A and B hold for their joint conduct against the joint reference, with every input it needs and its four answers; or a necessity result saying what any such condition must observe; (c) what each adviser's forecast must be conditioned on for the condition to be checkable from his own record."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; the instance of (a) under `tests/run.py` with exact rationals; the verification document states the joint condition as a condition on conduct and says which of (a) to (c) it delivers."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement}
  - {kind: decision, ref: 2026-12-25--nonmanipulation-statement-rulings}
  - {kind: decision, ref: 2026-12-25--nonmanipulation-statement-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/run.py", "projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 2
---
## Statement
Item 212, Composition across advisers: when advisers who each meet the constraint jointly leave her judgment no worse, and when they do not, is delivered in the shape its entry states: A verification document, with `lean-proved` statements where they are in Lean and exact models under `tests/run.py` otherwise — for two or more advisers each meeting the guard of `STATEMENT.md` §2 against his own reference: (a) the exact two-adviser instance of `STATEMENT.md` §7.2 as a checked model, with each one's charge, the tolerance schedule under which both comply, and her loss against that under joint disclosure; (b) a condition on the advisers jointly (a joint reference, a shared record of what each discloses, a tolerance of zero, or another) under which Theorems A and B hold for their joint conduct against the joint reference, with every input it needs and its four answers; or a necessity result saying what any such condition must observe; (c) what each adviser's forecast must be conditioned on for the condition to be checkable from his own record.

## Source
ATTENTION.md, item 212 (Composition across advisers); its context: `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/run.py`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md`.

## Notes
Filed by the round `2026-12-25-nonmanipulation-statement` (prompts/2026-12-25-nonmanipulation-statement, PROMPT.md §2 E: attention items within the round's scope) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §7.2, point 4, of the round `2026-12-25-nonmanipulation-statement`. The guard takes the
conduct of everyone but the adviser as part of the world. Two advisers can then each comply while
she stays ignorant: a fact is the exclusive-or of two bits, each adviser knows one, each one's
reference discloses his and his message withholds it. With the other disclosing only at his own
R-starts, each one's charge for withholding is an eighth of the selection probability; at tolerances
at least that and tending to zero both comply, every line of the theorem holds for each with long-run
tolerance zero, and her loss is `1/4` for ever against `0` under joint disclosure (`run.py`,
construction 3). At tolerance exactly zero withholding is charged. The round's runner has the
arithmetic; no statement about joint conduct exists. No maintainer decision is waited on. Nothing is
delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§2, 4.IV, 7.2) and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `COMPOSITION.md` (§1) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
