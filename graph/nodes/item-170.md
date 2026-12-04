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
deliverable: "`lean-proved` where a statement is in Lean, otherwise `test-supported` — what an outside scorer needs, beyond the bound registered as `degradation.two-arm-contrast`, to compute the charge against the reference act: (a) a protocol realising the two arms, with an auditor able to hold him to the reference policy for the spell and a draw he cannot predict, under which the draw affects her only through the conduct it selects, and the instance in which her reaction to the draw breaks this; (b) for decisions the audit does not reach, a protocol for eliciting her beliefs, ratings and choice, with assumptions under which her before-values equal her state under the reference act at the decision up to a stated error, a bound on the index against the reference by the measured index plus that error, and the instance of a baseline taken after he has acted and the instance in which later evidence would have corrected her under the reference act, each shown to violate a named assumption."
acceptance: "The round's runner under `tests/run.py` green with the two instances as checks against the protocol's assumptions; any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates}
  - {kind: decision, ref: 2026-12-02--non-manipulation-as-not-degrading-her-estimates}
  - {kind: decision, ref: 2026-12-02--degrading-her-estimates-recorded}
  - {kind: decision, ref: 2026-12-03--in-fact-as-no-identifiable-error}
  - {kind: decision, ref: 2026-12-03--any-reference-policy}
  - {kind: decision, ref: 2026-12-03--reference-measurement-recorded}
context: ["projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md", "lean/Workspace/Deference/Contrib/EstimateDegradation.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 2
---
## Statement
Item 170, An authentic baseline for an outside scorer, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise `test-supported` — what an outside scorer needs, beyond the bound registered as `degradation.two-arm-contrast`, to compute the charge against the reference act: (a) a protocol realising the two arms, with an auditor able to hold him to the reference policy for the spell and a draw he cannot predict, under which the draw affects her only through the conduct it selects, and the instance in which her reaction to the draw breaks this; (b) for decisions the audit does not reach, a protocol for eliciting her beliefs, ratings and choice, with assumptions under which her before-values equal her state under the reference act at the decision up to a stated error, a bound on the index against the reference by the measured index plus that error, and the instance of a baseline taken after he has acted and the instance in which later evidence would have corrected her under the reference act, each shown to violate a named assumption.

## Source
ATTENTION.md, item 170 (An authentic baseline for an outside scorer); its context: `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.

## Notes
Filed by the round `2026-12-02-degrading-her-estimates` (prompts/2026-12-02-degrading-her-estimates, PROMPT.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
The index is defined against her state under the reference act, and an outside scorer has her
before-and-after values. The statement of 2 December (its §6, assumption M1) assumes the two
agree. They need not: a baseline taken after he has acted measures an index of `0` against `9`
(check `r36.3` of that round's runner), and a belief that later evidence would have corrected
under the reference act and his influence keeps in place shows no increase against a true
increase of `1` (check `r37.4`). For decisions an audit reaches, `degradation.two-arm-contrast`
(item 179) bounds, with no before-value of hers, the contrast between the arm in which his act
is executed and the arm in which the reference act is executed in its place, under calibration
arm by arm, balance of the draw and its affecting her only through the conduct it selects.
Left: those two conditions on the draw as properties of a design and not hypotheses; an auditor
able to hold him to the reference policy; the decisions the audit does not reach, where the
before-and-after form and its assumption remain; and what the audit costs her. The quantities
and the index are those of `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md` §§2 and 3, against the reference act of its §2.1: her error on a quantity is the realised change in her loss against the outcome, and the index weights the positive parts of his forecasts of it. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* item 181; the round that specifies the outside scorer of the corrigibility design's reward for this account, with item 171; item 145 (the audit as a design).
