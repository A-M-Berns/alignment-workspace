---
id: item-168
kind: leaf
leaf_kind: task
action: "Execute item 168 per its deliverable shape and acceptance check: A bound on what a maximiser of the no-credit score degrades at one decision."
who: agent
item: "168"
title: "A bound on what a maximiser of the no-credit score degrades at one decision"
section: "Normativity line — legitimacy"
maintainer_order: 181
difficulty: "closed-form"
heading_notes: " — *answered by `degradation.bounded-by-pay-advantage`*"
project: normativity.legitimacy
dispatchable: false
item_status: open
deliverable: "`lean-proved` — in `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`: a menu of acts with a reference act, non-negative quantities with positive weights, pay in `[0, 1]` and a rate; the penalty index, the honest set and the score; the theorem that a maximiser is paid at least any honest act and has index at most its pay advantage over that act divided by the rate; a term inhabiting the hypothesis package."
acceptance: "The `lean` job green: the file builds, the theorem is under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option; `python3 -m checkers.run` passes with `degradation.bounded-by-pay-advantage` present."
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
Item 168, A bound on what a maximiser of the no-credit score degrades at one decision, is delivered in the shape its entry states: `lean-proved` — in `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`: a menu of acts with a reference act, non-negative quantities with positive weights, pay in `[0, 1]` and a rate; the penalty index, the honest set and the score; the theorem that a maximiser is paid at least any honest act and has index at most its pay advantage over that act divided by the rate; a term inhabiting the hypothesis package.

## Source
ATTENTION.md, item 168 (A bound on what a maximiser of the no-credit score degrades at one decision); its context: `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.

## Notes
Filed by the round `2026-12-02-degrading-her-estimates` (prompts/2026-12-02-degrading-her-estimates, PROMPT.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
The working account of non-manipulation (`DECISIONS.md`,
`2026-12-02--non-manipulation-as-not-degrading-her-estimates`) has a score as its guarantee:
pay less a rate times the weighted sum of the positive parts of the increases of the listed
quantities over the reference act. Wanted, kernel-checked: what a maximiser of that score can
degrade. Delivered as `Menu.theorem1`, registered `degradation.bounded-by-pay-advantage`,
with its corollaries, the attainment of the bound, the failure of a score that credits
improvements, and a family of menus showing no single rate excludes degradation, beside it in
the file and not registered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* items 170 to 174.
