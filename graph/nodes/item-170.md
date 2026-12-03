---
id: item-170
kind: leaf
leaf_kind: route
given: degradation.bounded-by-pay-advantage@valid
action: "Execute item 170 per its deliverable shape and acceptance check: An authentic baseline for an outside scorer."
who: agent
item: "170"
title: "An authentic baseline for an outside scorer"
section: "Normativity line — legitimacy"
maintainer_order: 183
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise `test-supported` — a protocol for eliciting her beliefs, ratings and choice, with assumptions on what he can reach before the first elicitation and on what would have reached her without him, under which her before-values equal her no-influence response at the time of the decision up to a stated error; a bound on the index against the reference by the measured index plus that error; the instance of a baseline taken after he has acted and the instance in which later evidence would have corrected her, each shown to violate a named assumption."
acceptance: "The round's runner under `tests/run.py` green with the two instances as checks against the protocol's assumptions; any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates}
  - {kind: decision, ref: 2026-12-02--non-manipulation-as-not-degrading-her-estimates}
  - {kind: decision, ref: 2026-12-02--degrading-her-estimates-recorded}
  - {kind: decision, ref: 2026-12-03--in-fact-as-no-identifiable-error}
context: ["projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md", "lean/Workspace/Deference/Contrib/EstimateDegradation.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 170, An authentic baseline for an outside scorer, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise `test-supported` — a protocol for eliciting her beliefs, ratings and choice, with assumptions on what he can reach before the first elicitation and on what would have reached her without him, under which her before-values equal her no-influence response at the time of the decision up to a stated error; a bound on the index against the reference by the measured index plus that error; the instance of a baseline taken after he has acted and the instance in which later evidence would have corrected her, each shown to violate a named assumption.

## Source
ATTENTION.md, item 170 (An authentic baseline for an outside scorer); its context: `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.

## Notes
Filed by the round `2026-12-02-degrading-her-estimates` (prompts/2026-12-02-degrading-her-estimates, PROMPT.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §6, M1. The index is defined against her no-influence values, and an outside
scorer has her before-and-after values. M1 assumes the two agree. They need not: a baseline
taken after he has acted measures an index of `0` against `9` (check `r36.3` of the round's
runner), and with no channel to her before the first elicitation, a belief that later evidence
would have corrected and his influence keeps in place shows no increase against a true increase
of `1` (check `r37.4`). The quantities and the index are those of `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md` §§2 and 3: her error on a quantity is the realised change in her loss against the outcome, and the index weights the positive parts of his forecasts of it. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* the round that specifies the outside scorer of the corrigibility design's reward for this account, with item 171; item 145 (the audit as a design).
