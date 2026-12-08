---
id: item-209
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 209 per its deliverable shape and acceptance check: Coercion and bribery for one adviser: what a cost or a reward tied to her answer is, and a condition excluding it that does not rest on her evaluation being unmoved."
who: agent
item: "209"
title: "Coercion and bribery for one adviser: what a cost or a reward tied to her answer is, and a condition excluding it that does not rest on her evaluation being unmoved"
section: "Normativity line — legitimacy"
maintainer_order: 223
difficulty: "open research"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "A verification document, with `lean-proved` statements where they are in Lean and exact models under `tests/run.py` otherwise — for the composed rule of one adviser of `COMPOSITION.md` with the guards of `GUARDS.md`: (a) a formal definition of a cost or a reward tied to her answer for an adviser of this kind, coercion and bribery among them, over objects the setting has (the response map, the pre-answer part, the authority constraints, the record); (b) a condition on his conduct excluding them that does not rest on her evaluation being unmoved by him; (c) for each of the four facts of `GUARDS.md` §3 (c), a proof or an exact model that the definition and the condition meet it: a punishment that is the best continuation by her own stable evaluation, a consequence made irreversible by the pre-answer part, conditional estimates without decision semantics, and learning not separated from pretext; (d) the statement of what the condition gives, with every input it needs and the answers to who provides it and how one would know; or a necessity result saying what any condition excluding coercion for this adviser must observe."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the verification document states the condition as a condition on conduct, says which of (a) to (d) it delivers, and names every place a verdict rests on his estimate of her evaluation."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-guards}
  - {kind: decision, ref: 2026-12-07--guards-rulings}
  - {kind: decision, ref: 2026-12-07--guards-followup-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md", "projects/normativity/legitimacy/rounds/2026-12-07-guards/REVIEWS.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md", "lean/Workspace/Deference/Contrib/AuthorityModule.lean", "lean/Workspace/Deference/Contrib/EffectiveAuthority.lean"]
author: "@smithy-verity-opus55"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 209, Coercion and bribery for one adviser: what a cost or a reward tied to her answer is, and a condition excluding it that does not rest on her evaluation being unmoved, is delivered in the shape its entry states: A verification document, with `lean-proved` statements where they are in Lean and exact models under `tests/run.py` otherwise — for the composed rule of one adviser of `COMPOSITION.md` with the guards of `GUARDS.md`: (a) a formal definition of a cost or a reward tied to her answer for an adviser of this kind, coercion and bribery among them, over objects the setting has (the response map, the pre-answer part, the authority constraints, the record); (b) a condition on his conduct excluding them that does not rest on her evaluation being unmoved by him; (c) for each of the four facts of `GUARDS.md` §3 (c), a proof or an exact model that the definition and the condition meet it: a punishment that is the best continuation by her own stable evaluation, a consequence made irreversible by the pre-answer part, conditional estimates without decision semantics, and learning not separated from pretext; (d) the statement of what the condition gives, with every input it needs and the answers to who provides it and how one would know; or a necessity result saying what any condition excluding coercion for this adviser must observe.

## Source
ATTENTION.md, item 209 (Coercion and bribery for one adviser); its context: `projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md`, `projects/normativity/legitimacy/rounds/2026-12-07-guards/REVIEWS.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md`, `lean/Workspace/Deference/Contrib/AuthorityModule.lean`, `lean/Workspace/Deference/Contrib/EffectiveAuthority.lean`.

## Notes
Filed by the first follow-up of the round `2026-12-07-guards` (prompts/2026-12-07-guards, PROMPT-followup.md §2 D 1: a new item for coercion and bribery) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`GUARDS.md` §3 of the round `2026-12-07-guards`; `DECISIONS.md`, `2026-12-07--guards-followup-choices`,
choice 2; `REVIEWS.md`, outside review 74. The composed adviser satisfies branchwise continuation
optimality (`2026-12-07--guards-rulings`, rule 2): after each of her answers his response is
within his slack of the best for her by his conditional estimate of her evaluation. That bounds
his estimated regret, for her, on each branch; it excludes neither coercion nor bribery, and no
statement of the composed adviser claims that it does. Four facts any answer must meet
(`GUARDS.md` §3 (c), exact instances there): a punishment can be the best continuation by her
own stable evaluation with accurate estimates (`8/10` against `6/10`); the pre-answer part can
make a consequence irreversible, after which every remaining response is optimal; a price
conditional on a response having followed is not an estimate of what choosing it would bring
(`27/50` against `37/50` for the response better in each case); the rule checks agreement with
his ranking, not the inference behind it, so learning and pretext are not separated. The
review's negative result, as content: the same branch structure describes a real constraint or
a manufactured one, a gift or owed support, learning or a pretext, so no classification from
the structure of the response map alone is complete; an answer needs something beyond it, such
as a standard of what she is owed, the authority constraints, or what made a consequence
available. Two structural candidates are recorded as ideas, neither adopted nor examined:
*branchwise authority preservation* (on one reading: after each answer, her authority over what remains is what
it would have been under the other answers) and *separation of unrelated responses* (a response
on a matter her answer does not concern does not vary with her answer). Item 191 asks for the
definition of coercion relative to a declared standard of what she is entitled to in the design
theorem's setting; this item asks for it for the composed adviser, and may use that standard.
No maintainer decision is waited on. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `GUARDS.md` (§§2, 3) and `REVIEWS.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-guards`; `COMPOSITION.md` (§1) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/AuthorityModule.lean`; `lean/Workspace/Deference/Contrib/EffectiveAuthority.lean`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
