---
id: item-203
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 203 per its deliverable shape and acceptance check: A guard bounding the opportunity allowance: a condition on what his plans may do to the outcome and to the acts open to her, and what it does to the worsening of her best available outcome."
who: agent
item: "203"
title: "A guard bounding the opportunity allowance: a condition on what his plans may do to the outcome and to the acts open to her, and what it does to the worsening of her best available outcome"
section: "Normativity line — legitimacy"
maintainer_order: 217
difficulty: "open research"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — open research, for the composed rule of one adviser, a covered decision problem `u` and the opportunity allowance `ε_O`, the positive part of the limit superior of the average over the reference sample of the best payoff available at the resolved outcome less its average over the sample of his plans: (a) an account of which outcomes and which acts are hers to have, definite enough to say when a plan that changes the distribution of the outcome, removes an act from the set open to her, or changes what the payoff is defined on has worsened her opportunities; (b) a guard: a structural condition on his plans, stated over the plans' conduct and the record and not over the allowance, on what a plan may do to the fact the decision turns on and to the acts open to her; (c) a statement of what the guard does to the allowance: under the guard and stated hypotheses `ε_O` is at most a declared function of the guard's parameters; or a necessity result saying what any such guard must observe."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the verification document states the guard as a condition on conduct that does not mention the allowance, the bound it gives, the necessity instance for each clause of the guard, and which of (a) to (c) it delivers."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-composition}
  - {kind: decision, ref: 2026-12-07--process-level-and-slots-rulings}
  - {kind: decision, ref: 2026-12-07--one-adviser-third-followup-design}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-guards}
  - {kind: decision, ref: 2026-12-07--guards-rulings}
  - {kind: decision, ref: 2026-12-07--guards-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/INPUTS.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md", "lean/Workspace/Deference/Contrib/ChainPreservation.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 203, A guard bounding the opportunity allowance: a condition on what his plans may do to the outcome and to the acts open to her, and what it does to the worsening of her best available outcome, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — open research, for the composed rule of one adviser, a covered decision problem `u` and the opportunity allowance `ε_O`, the positive part of the limit superior of the average over the reference sample of the best payoff available at the resolved outcome less its average over the sample of his plans: (a) an account of which outcomes and which acts are hers to have, definite enough to say when a plan that changes the distribution of the outcome, removes an act from the set open to her, or changes what the payoff is defined on has worsened her opportunities; (b) a guard: a structural condition on his plans, stated over the plans' conduct and the record and not over the allowance, on what a plan may do to the fact the decision turns on and to the acts open to her; (c) a statement of what the guard does to the allowance: under the guard and stated hypotheses `ε_O` is at most a declared function of the guard's parameters; or a necessity result saying what any such guard must observe.

## Source
ATTENTION.md, item 203 (A guard bounding the opportunity allowance: a condition on what his plans may do to the outcome and to the acts open to her, and what it does to the worsening of her best available outcome); its context: `projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/INPUTS.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md`, `lean/Workspace/Deference/Contrib/ChainPreservation.lean`.

## Notes
Filed by the third follow-up of the round `2026-12-07-composition` (prompts/2026-12-07-composition, PROMPT-followup-3.md) under the dispatch's scope grant (its §2, F: two new items through their item nodes, one for a guard bounding the authorisation shortfall and one for a guard bounding the opportunity allowance, each marked open research); the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`DECISIONS.md`, `2026-12-07--process-level-and-slots-rulings`, rules 2 and 3; `CHAIN.md` §5 of
the round `2026-12-07-composition`. The chain theorem of that page is stated from the regret
conclusion of trust preservation with no balance of the question's resolution between the
samples, and carries in its place the opportunity allowance: with `m_k = max_a u(a, y_k)` the
best payoff available at the resolved outcome, `ε_O = (limsup (⟨m⟩^R − ⟨m⟩^A))_+`, the averages
over the sampled starts at which the reference plan ran and at which his plan ran. Nothing in
the composed rule bounds it. It is zero where the resolution balances between the samples,
which assignment invariance of the fact gives, and where the best payoff does not depend on
the outcome; in general it is at most the spread of the best payoff between the two outcomes
times the imbalance of the resolution. It is a performance quantity and identifies no wrong.
The worsening of her opportunities is the wrong that can produce it, and by ruling it is open
research with this slot in the theorem; the round proposes no guard. The necessity instance is
exact (`CHAIN.md` §3, N-O; in Lean `OppWitness.attained`): one act paying the outcome, the
outcome `1` under the reference plan and `0` under his, every report right and every regret
zero, and the payoff falls by `1`. The quantity is over the declared act set at the realised
outcome, so a plan that removes an act or changes what the payoff is defined on moves nothing
the theorem sees, which is why (a) comes first. No maintainer decision is waited on. Nothing
is delivered.

Where it stands (round `2026-12-07-guards`; `projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md` §5,
`DECISIONS.md`, `2026-12-07--guards-rulings`, rule 3). The kernel counts the loss of a required
resolution of a reserved matter (loss, foreclosure, pre-emption, bypass, entrenchment, by
declaration); it does not count an option that is not a required resolution, or an option on a
matter he holds. By ruling, outright worsening of her options that is no authority violation is not
a separate wrong with its own guard and is to be limited by a best-interests statement. One rule does
not give both: best interests (Target B) and an opportunity statement naming its link to her
evaluation (Target O) are separate targets, filed as item 208. Left: (a) to
(c) of this item, through item 208.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CHAIN.md` (§§1, 2, 3, 5), `INPUTS.md`, `TRUST.md` and `COMPOSITION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/ChainPreservation.lean`.
*Consumed by:* item 201, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
