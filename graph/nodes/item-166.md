---
id: item-166
kind: leaf
leaf_kind: route
given: her-record-new-kind@valid
action: "Execute item 166 per its deliverable shape and acceptance check: What records a ground and its kind: a rule from her evaluation to a reading."
who: agent
item: "166"
title: "What records a ground and its kind: a rule from her evaluation to a reading"
section: "Normativity line — legitimacy"
maintainer_order: 182
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` — in a file beside `lean/Workspace/Deference/Contrib/LegitimacyAdmissible.lean`: (a) a rule that derives a `LegitimacyRecord.Reading` from a `LegitimacyPlainTelling.Problem` in the setting of `legit_choice_near_telling` (her rating of each option a weighted sum of her views): a matter is a ground for an option when its weight there is positive, with a stated rule for kinds; (b) under that rule, a valuation of reason sets built from her weights, the theorem that it is monotone in covering or the smallest instance in which it is not, and `permitted_of_valuation` applied where it is: if her weights are the same at every recorded decision and she does what she rates strictly best, every case she sets is permitted; (c) the converse direction as an instance or a theorem: a forbidden case under the rule witnesses that no one weighting rates her record and her present decision; (d) two rules for kinds that give opposite verdicts on one decision, or a proof that the verdict does not depend on the rule within a stated class; (e) a term inhabiting the hypothesis package of each theorem."
acceptance: "The `lean` job green: the file builds, every theorem is under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option; the instances and inhabitants are declarations of the file; `HER_RECORD.md` §3 of the round `2026-11-29-value-change-and-her-record` amended to say what of a reading is then derived and what is still supplied."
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
Item 166, What records a ground and its kind: a rule from her evaluation to a reading, is delivered in the shape its entry states: `lean-proved` — in a file beside `lean/Workspace/Deference/Contrib/LegitimacyAdmissible.lean`: (a) a rule that derives a `LegitimacyRecord.Reading` from a `LegitimacyPlainTelling.Problem` in the setting of `legit_choice_near_telling` (her rating of each option a weighted sum of her views): a matter is a ground for an option when its weight there is positive, with a stated rule for kinds; (b) under that rule, a valuation of reason sets built from her weights, the theorem that it is monotone in covering or the smallest instance in which it is not, and `permitted_of_valuation` applied where it is: if her weights are the same at every recorded decision and she does what she rates strictly best, every case she sets is permitted; (c) the converse direction as an instance or a theorem: a forbidden case under the rule witnesses that no one weighting rates her record and her present decision; (d) two rules for kinds that give opposite verdicts on one decision, or a proof that the verdict does not depend on the rule within a stated class; (e) a term inhabiting the hypothesis package of each theorem.

## Source
ATTENTION.md, item 166 (What records a ground and its kind: a rule from her evaluation to a reading); its context: `projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/HER_RECORD.md`, `projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record/JOIN.md`, `lean/Workspace/Deference/Contrib/LegitimacyRecord.lean`, `lean/Workspace/Deference/Contrib/LegitimacyAdmissible.lean`, `lean/Workspace/Normativity/Contrib/PrecedentHolding.lean`, `lean/Workspace/Normativity/Contrib/AssessedConduct.lean`.

## Notes
Filed by the round 2026-11-29-value-change-and-her-record (prompts/2026-11-29-value-change-and-her-record, PROMPT.md §3 D) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`HER_RECORD.md` §3 and §4, first and fourth rows; `JOIN.md` §4, second row.

A `Reading` supplies which matters are grounds, the kind of each and the option each supports, and
nothing in a `Problem` fixes any of the three. Permission turns on the kinds: the same views and
the same act are permitted with a ground recorded as of a new kind and forbidden with it recorded
as of an old one (`Witness.recorder_decides` in `LegitimacyAdmissible.lean`), and a ground of a
kind never outweighed permits any decision at any strength (`LegitimacyRecord.new_kind_permits`).
Her evaluation and her record are separate objects: the instances in which conduct satisfying the
statement leaves her doing what her record forbids have her evaluation rating her own precedent the
other way (`JOIN.md` §2, last paragraph), and `permitted_of_valuation` shows that one valuation for
her past and her present gives permission with no hypothesis on his conduct. Wanted: the tie,
stated as a rule from her evaluation to a reading, so that what a forbidden case means, a change in
her weights or a recorder's choice, is a theorem and not a reading. The additive value of
`LegitimacyRecord.value` is not monotone in covering where a reason set has two reasons of one
kind, and some rationalizable records are decided by no additive weighting
(`rationalizable_no_weighting`); the rule has to face both.
No maintainer decision is waited on. A Lean headline registers at merge.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `HER_RECORD.md` and `JOIN.md` in the round directory `projects/normativity/legitimacy/rounds/2026-11-29-value-change-and-her-record`; `LegitimacyRecord.lean` and `LegitimacyAdmissible.lean` under `lean/Workspace/Deference/Contrib/`; `PrecedentHolding.lean` and `AssessedConduct.lean` under `lean/Workspace/Normativity/Contrib/`.
*Consumed by:* a round that applies the criterion to cases in words (the fifty-five of `CASE_TESTS.md`), which needs a rule a coder can follow; item 165.
