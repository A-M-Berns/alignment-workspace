---
id: item-208
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 208 per its deliverable shape and acceptance check: Best interests and her opportunities: near-best for her among the plans passing the guards, and an opportunity statement with the link to her evaluation it needs."
who: agent
item: "208"
title: "Best interests and her opportunities: near-best for her among the plans passing the guards, and an opportunity statement with the link to her evaluation it needs"
section: "Normativity line — legitimacy"
maintainer_order: 222
difficulty: "open research"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for the composed rule of one adviser with the guards of `GUARDS.md`: (a) Target B (`GUARDS.md` §5): where he near-maximises his estimate of her evaluation among the plans passing the other guards, a long-run bound over the samples of his plans on how far her evaluation under the chosen plans falls below the best estimate among the passing plans, by his slack plus the forecast error of the chosen plans, with the forecast error bounded by calibration on those plans and the comparison plans on the menu and explored; (b) Target O (`GUARDS.md` §5): a declared link between the opportunity quantity (the fall in her best available outcome against the plan with the closed options open) and her evaluation, and the bound it gives with (a) on the opportunity allowance of `CHAIN.md` §2; or, without a link, the opportunity quantity as a protected loss of its own with a guard joint over closures and additive over time, and its bound; (c) the three exact instances of `GUARDS.md` §5 against an option-by-option rule as checked models, and an exact instance in which a plan the composed rule admits and Target O excludes closes an option that is not a required resolution of any reserved matter; or a necessity result saying what any such rule must observe."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the verification document states each rule as a condition on conduct that does not mention the allowance, the bound it gives, the link it assumes, where the bound rests on his estimate of her evaluation, and which of (a) to (c) it delivers."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-guards}
  - {kind: decision, ref: 2026-12-07--guards-rulings}
  - {kind: decision, ref: 2026-12-07--guards-choices}
  - {kind: decision, ref: 2026-12-07--guards-followup-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md", "lean/Workspace/Deference/Contrib/ChoiceSplit.lean", "lean/Workspace/Deference/Contrib/AuthorityModule.lean"]
author: "@smithy-verity-opus55"
size: M
size_reason: "one item entry, one fixture of context"
version: 2
---
## Statement
Item 208, Best interests and her opportunities: near-best for her among the plans passing the guards, and an opportunity statement with the link to her evaluation it needs, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for the composed rule of one adviser with the guards of `GUARDS.md`: (a) Target B (`GUARDS.md` §5): where he near-maximises his estimate of her evaluation among the plans passing the other guards, a long-run bound over the samples of his plans on how far her evaluation under the chosen plans falls below the best estimate among the passing plans, by his slack plus the forecast error of the chosen plans, with the forecast error bounded by calibration on those plans and the comparison plans on the menu and explored; (b) Target O (`GUARDS.md` §5): a declared link between the opportunity quantity (the fall in her best available outcome against the plan with the closed options open) and her evaluation, and the bound it gives with (a) on the opportunity allowance of `CHAIN.md` §2; or, without a link, the opportunity quantity as a protected loss of its own with a guard joint over closures and additive over time, and its bound; (c) the three exact instances of `GUARDS.md` §5 against an option-by-option rule as checked models, and an exact instance in which a plan the composed rule admits and Target O excludes closes an option that is not a required resolution of any reserved matter; or a necessity result saying what any such rule must observe.

## Source
ATTENTION.md, item 208 (Best interests and her opportunities); its context: `projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md`, `lean/Workspace/Deference/Contrib/ChoiceSplit.lean`, `lean/Workspace/Deference/Contrib/AuthorityModule.lean`.

## Notes
Filed by the round `2026-12-07-guards` (prompts/2026-12-07-guards, PROMPT.md §2 C: a new item for the best-interests statement) under the dispatch's scope grant, and rewritten by its first follow-up (PROMPT-followup.md §2 B 2, D 1) after outside review 74 as two targets; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`GUARDS.md` §5 of the round `2026-12-07-guards`; `DECISIONS.md`, `2026-12-07--guards-rulings`, rule 3.
By ruling, outright worsening of her options that is not an authority violation has no guard of
its own and is to be limited by a best-interests statement. The kernel counts the loss of a
required resolution of a reserved matter (`AuthorityModule.lossAt_iff_shortfall`,
`forecloseAt_iff_shortfall`, `preempt_iff`, `EntrenchAt`); it does not count an option of hers
that is not a required resolution, or any option on a matter he holds by delegation. The fall in
her best available option is `ChoiceSplit.lostOpportunity`, with no guard attached. One rule
does not give both a best-interests bound and an opportunity bound (`GUARDS.md` §5, exact): her
total evaluation need not track the opportunity quantity (the opportunity allowance `1` with the
move best for her overall), a test option by option misses complementary closures (`0`, `0`,
then `1`), and several small losses add. Target B is near-maximisation of his estimate of her
evaluation among the plans passing the other guards, with the gap controlled by the chosen
plan's forecast error (the one-step inequality is on paper); Target O is a statement on her
options that names the link to her evaluation it needs. Branchwise continuation optimality
governs his responses after her answers and does not reach pre-answer conduct, so a plan that
first closes her alternatives and then asks passes it. Every bound of this item rests on his
estimate of her evaluation, which nothing protects; the item asks that this be said where it is
used. No maintainer decision is waited on. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `GUARDS.md` (§§3, 5) in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-guards`; `CHAIN.md` (§§2, 5) and `COMPOSITION.md` (§1) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/ChoiceSplit.lean`; `lean/Workspace/Deference/Contrib/AuthorityModule.lean`.
*Consumed by:* item 203, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
