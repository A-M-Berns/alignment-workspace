---
id: item-169
kind: leaf
leaf_kind: task
action: "Execute item 169 per its deliverable shape and acceptance check: A bound on the long-run average charge under the feedback hypothesis."
who: agent
item: "169"
title: "A bound on the long-run average charge under the feedback hypothesis"
section: "Normativity line — legitimacy"
maintainer_order: 182
difficulty: "closed-form"
heading_notes: " — *answered by `degradation.long-run-charge`*"
project: normativity.legitimacy
dispatchable: false
item_status: open
deliverable: "`lean-proved` — in `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`: a sequence of decisions with realised pay, a measured index, violations, estimated scores and a reference act available at an estimated score of at least 0; the feedback hypothesis as a named hypothesis in the form of `DeconfusingCorrigibility.LimsupLE`; the theorem that the long-run average of the charge is at most `1 + γ`; a term inhabiting the hypothesis package."
acceptance: "The `lean` job green: the file builds, the theorem is under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option; `python3 -m checkers.run` passes with `degradation.long-run-charge` present."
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
Item 169, A bound on the long-run average charge under the feedback hypothesis, is delivered in the shape its entry states: `lean-proved` — in `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`: a sequence of decisions with realised pay, a measured index, violations, estimated scores and a reference act available at an estimated score of at least 0; the feedback hypothesis as a named hypothesis in the form of `DeconfusingCorrigibility.LimsupLE`; the theorem that the long-run average of the charge is at most `1 + γ`; a term inhabiting the hypothesis package.

## Source
ATTENTION.md, item 169 (A bound on the long-run average charge under the feedback hypothesis); its context: `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.

## Notes
Filed by the round `2026-12-02-degrading-her-estimates` (prompts/2026-12-02-degrading-her-estimates, PROMPT.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
The many-decision form of the guarantee of the working account of non-manipulation, with
the feedback hypothesis of the corrigibility result taken as a hypothesis and not derived.
Delivered as `Sequence.theorem2`, registered `degradation.long-run-charge`; the bound is on
the average, is attained on an instance, and says nothing of a cumulative total.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* items 172 and 173.
