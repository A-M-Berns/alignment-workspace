---
id: item-204
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 204 per its deliverable shape and acceptance check: Her reference judgment worth deferring to, from her procedure."
who: agent
item: "204"
title: "Her reference judgment worth deferring to, from her procedure"
section: "Normativity line — legitimacy"
maintainer_order: 218
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for a principal who is a market, with every such hypothesis kept out of the statements that assume nothing of her: (a) a bound on the reference deficiency, the long-run advantage over acting on her report of any rule of a declared class within her resources on any covered decision problem, from her market's non-exploitation by an explicit comparison family; (b) the continuity obstacle repaired with its cost stated; (c) membership of the comparison family in the class her market's existence theorem covers, at her clocks, and the restriction it puts on the class of rules; (d) what follows for rules acting on what he published, for approximate deference, for ties and for more than one yes-or-no question."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the verification document says which of (a) to (d) it delivers and which hypotheses of each remain."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-principal-side}
  - {kind: decision, ref: 2026-12-07--principal-side-rulings}
  - {kind: decision, ref: 2026-12-07--principal-side-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-07-principal-side/REFVALUE.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/EXISTENCE.md", "lean/Workspace/Deference/Contrib/TwoInductor.lean", "lean/Workspace/Deference/Contrib/WeightedBet.lean"]
author: "@smithy-verity-opus55"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 204, Her reference judgment worth deferring to, from her procedure, is delivered in the shape its entry states: a bound on the reference deficiency for a principal who is a market, from non-exploitation by an explicit comparison family, with the continuity obstacle repaired, membership of the family in the class her market's existence theorem covers, and the consequences for what he publishes, approximate deference, ties and more than one yes-or-no question.

## Source
ATTENTION.md, item 204 (Her reference judgment worth deferring to, from her procedure); its context: `projects/normativity/legitimacy/rounds/2026-12-07-principal-side/REFVALUE.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/EXISTENCE.md`, `lean/Workspace/Deference/Contrib/TwoInductor.lean`, `lean/Workspace/Deference/Contrib/WeightedBet.lean`.

## Notes
Filed by the round `2026-12-07-principal-side` (prompts/2026-12-07-principal-side, PROMPT.md, §2 B) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`DECISIONS.md`, `2026-12-07--principal-side-rulings`. Where the adviser's guarantees are
relative to a declared reference plan, one quantity about her stands in every conclusion: the
**reference deficiency**, how far acting on her judgment under the reference plan falls short of
a rule that uses the same record. Her judgment under the reference plan is worth deferring to
when that is small for every covered decision problem and every rule in a declared class within
her resources, and the ruling asks that this be derived from her being a market and not
assumed. Nothing here constrains him beyond what the reference plan does, demands his
calibration, or compares her with herself unadvised.

(a), (b) and (d) are delivered on paper at sequence level
(`projects/normativity/legitimacy/rounds/2026-12-07-principal-side/REFVALUE.md`): if no staking
account of the comparison stake (the difference in the two acts' payoff gaps, interpolated
across a margin `m` around each switch of the selected act) exploits her market, then for every
covered decision problem and every rule of the class the reference deficiency is at most
`(D_0+D_1)/(2G)` plus half the switch size times the share of occasions on which her price is
within `m` of a switch; with a randomised report, at most `H/(4G)` for the mixture. The step from
non-exploitation to the average used rests on `TwoInductor.Quest.Hyp.stake_sum_le`,
`WeightedBet.SubLin.of_eps` and `WeightedBet.SubLin.avg`. What this item still holds: (c)
membership, which restricts the class to rules computable from her observation in time
polynomial in the reading day; the chain for a general stake as one declaration with a witness;
whether the margin term can be dropped for a market unexploited by the whole class; the realised
form of the randomised report; the randomised report for more than two answers; an outside
reading of `REFVALUE.md`.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `REFVALUE.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-principal-side`; `TWOINDUCTOR.md` and `EXISTENCE.md` in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/TwoInductor.lean`; `lean/Workspace/Deference/Contrib/WeightedBet.lean`.
*Consumed by:* the composition of the adviser's guarantees with her reference deficiency (pull request #157's round), and the round that states the design theorem for two logical inductors.
