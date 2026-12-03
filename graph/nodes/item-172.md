---
id: item-172
kind: leaf
leaf_kind: route
given: degradation.long-run-charge@valid
action: "Execute item 172 per its deliverable shape and acceptance check: Adding logical induction: the feedback hypothesis, the accuracy of his estimates, and the step from by-his-lights to in-fact."
who: agent
item: "172"
title: "Adding logical induction: the feedback hypothesis, the accuracy of his estimates, and the step from by-his-lights to in-fact"
section: "Normativity line — legitimacy"
maintainer_order: 185
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` — in a file beside `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`: (a) `Sequence.FeedbackWithin 0` for estimated scores that are a logical inductor's expectations, with the Logical Induction fact it rests on entering as a named hypothesis of the statement, in the form `DeconfusingCorrigibility.Sequential.UnbiasedFromFeedback` takes it; (b) a statement of what accuracy of his estimates `h_j` and `u_o` is along a sequence of resolving outcomes, and a bound on her error in fact by her error by his lights plus an accuracy term, using `Inventory.fact_error_split`; (c) a term inhabiting each hypothesis package."
acceptance: "The `lean` job green: the file builds, every theorem is under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option, no `axiom` declaration standing in for a Logical Induction fact."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates}
  - {kind: decision, ref: 2026-12-02--non-manipulation-as-not-degrading-her-estimates}
  - {kind: decision, ref: 2026-12-02--degrading-her-estimates-recorded}
context: ["projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md", "lean/Workspace/Deference/Contrib/EstimateDegradation.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 172, Adding logical induction: the feedback hypothesis, the accuracy of his estimates, and the step from by-his-lights to in-fact, is delivered in the shape its entry states: `lean-proved` — in a file beside `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`: (a) `Sequence.FeedbackWithin 0` for estimated scores that are a logical inductor's expectations, with the Logical Induction fact it rests on entering as a named hypothesis of the statement, in the form `DeconfusingCorrigibility.Sequential.UnbiasedFromFeedback` takes it; (b) a statement of what accuracy of his estimates `h_j` and `u_o` is along a sequence of resolving outcomes, and a bound on her error in fact by her error by his lights plus an accuracy term, using `Inventory.fact_error_split`; (c) a term inhabiting each hypothesis package.

## Source
ATTENTION.md, item 172 (Adding logical induction: the feedback hypothesis, the accuracy of his estimates, and the step from by-his-lights to in-fact); its context: `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.

## Notes
Filed by the round `2026-12-02-degrading-her-estimates` (prompts/2026-12-02-degrading-her-estimates, PROMPT.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`DECISIONS.md`, `2026-12-02--non-manipulation-as-not-degrading-her-estimates`, rule 5:
logical induction is added after the base statement is solid. Three things in the base
statement are assumed and are what a logical inductor is expected to supply. The feedback
hypothesis of `Sequence.theorem2` is assumed. Every quantity is by his lights, with nothing on
whether his estimates are accurate. And `Inventory.fact_error_split` relates her error by his
lights to her error against the truth only where his estimate is the conditional mean of the
fact given what her belief depends on. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* item 150 (the account composed with the sequential corrigibility theorems), and the round that writes the account up.
