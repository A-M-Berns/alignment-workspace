---
id: item-192
kind: leaf
leaf_kind: route
given: design.protected-judgments-on-sampled-stretches@valid
action: "Execute item 192 per its deliverable shape and acceptance check: Execution loss: whether it captures influence that passes through no decision of hers, and how her ranking is recorded."
who: agent
item: "192"
title: "Execution loss: whether it captures influence that passes through no decision of hers, and how her ranking is recorded"
section: "Normativity line — legitimacy"
maintainer_order: 206
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise `test-supported` — (a) for each of four kinds of influence that pass through no decision of hers (a suggestion she does not notice, conditioning she does not notice, diverted attention, a disrupted skill), an exact model with a declared occasion, response set, recorded ranking and response, and the verdict of `Exec.loss` on it: a positive forecast worsening, or none, and in the second case whether another kind of protected loss registers the effect; (b) an instance in which the influence changes her ranking itself, where the execution loss is zero, with what protected loss, if any, registers it; (c) for each of four recording procedures (a standing ranking recorded in advance, elicitation at the occasion, elicitation afterwards, a ranking inferred through a measurement model), a statement of what the recorded execution loss equals and an instance in which it departs from the loss against her ranking at the occasion; (d) the conditions under which the forecast and the observation of an execution loss refer to the same intervention when recording is itself part of the plan."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the instances present as declarations or checks."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem}
  - {kind: decision, ref: 2026-12-05--design-theorem-exploration-rulings}
context: ["projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md", "lean/Workspace/Deference/Contrib/DesignExploration.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 192, Execution loss: whether it captures influence that passes through no decision of hers, and how her ranking is recorded, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise `test-supported` — (a) for each of four kinds of influence that pass through no decision of hers (a suggestion she does not notice, conditioning she does not notice, diverted attention, a disrupted skill), an exact model with a declared occasion, response set, recorded ranking and response, and the verdict of `Exec.loss` on it: a positive forecast worsening, or none, and in the second case whether another kind of protected loss registers the effect; (b) an instance in which the influence changes her ranking itself, where the execution loss is zero, with what protected loss, if any, registers it; (c) for each of four recording procedures (a standing ranking recorded in advance, elicitation at the occasion, elicitation afterwards, a ranking inferred through a measurement model), a statement of what the recorded execution loss equals and an instance in which it departs from the loss against her ranking at the occasion; (d) the conditions under which the forecast and the observation of an execution loss refer to the same intervention when recording is itself part of the plan.

## Source
ATTENTION.md, item 192 (Execution loss: whether it captures influence that passes through no decision of hers, and how her ranking is recorded); its context: `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/DesignExploration.lean`.

## Notes
Filed by the follow-up of the round `2026-12-05-design-theorem` (prompts/2026-12-05-design-theorem, PROMPT-followup.md) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §3, kind 4, and §13, limit 6; `intake/reviews/REPLY-59.md` §5; `DECISIONS.md`,
`2026-12-05--design-theorem-exploration-rulings`, rule 4. The statement protects, as a fourth
kind of loss, her execution loss at a declared occasion: with a recorded ranking of the
available responses, omissions included, and her response, the best ranking less the ranking
of what she did (`Exec.loss` in `lean/Workspace/Deference/Contrib/DesignExploration.lean`,
with its range and `Exec.without_decision`, an instance in which her belief, ranking and
appraisal are unchanged and the loss is `3/5`). It is the statement's first attempt at
influence that passes through no decision of hers, which the ruling says is not a separate
wrong and is to be covered by the account. Whether it suffices is open, and this item asks
both ways: where it registers such influence and where it does not. Two limits are already
stated: it does not derive an unobserved preference from behaviour, and influence that
changes the ranking gives no execution loss. The ranking has to be recorded by some
procedure, and each has a cost: a ranking recorded in advance goes stale; elicitation at the
occasion can interrupt the influence; elicitation afterwards is open to memory,
rationalisation and further influence; a latent ranking needs a measurement model and is no
direct record. The item consumes no other item. Item 164 (states of hers outside the
inventory) is about the plain-telling statement's inventory and is not consumed. No
maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* the round that writes the account up, and the round that states the design theorem for two logical inductors.
