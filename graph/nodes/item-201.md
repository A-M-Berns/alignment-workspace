---
id: item-201
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 201 per its deliverable shape and acceptance check: The chain: what is done under his plans keeps the worth her judgment has under the reference plan, up to the allowances of the three wrongs."
who: agent
item: "201"
title: "The chain: what is done under his plans keeps the worth her judgment has under the reference plan, up to the allowances of the three wrongs"
section: "Normativity line — legitimacy"
maintainer_order: 215
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for the composed rule of one adviser and a covered decision problem with its declared selector: (a) the deterministic chain: at each occasion the payoff of the act implemented is at least the payoff of the selector's act less the shortfall of her say below her judgment and the shortfall of what is done below her say, and the step from the limits of the three averages to the conclusion; (b) the chain theorem for a generated run, the payoff conclusion of trust preservation derived and not assumed; (c) a bound on the average shortfall of what is done below her say over the sampled starts, for a menu with slots that do not respect her authority by construction; (d) a guard that bounds the shortfall of her say below her judgment where a cost or a reward is attached to her answer, or a necessity result saying what such a guard must observe; (e) an instance in which every hypothesis holds jointly, with its record written out and a plan other than the reference plan in use."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the verification document says which of (a) to (e) it delivers and which hypotheses of each remain."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-composition}
  - {kind: decision, ref: 2026-12-07--legitimacy-of-the-process-rulings}
  - {kind: decision, ref: 2026-12-07--one-adviser-second-followup-design}
context: ["projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/INSTANCE.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md", "lean/Workspace/Deference/Contrib/ChainPreservation.lean", "lean/Workspace/Deference/Contrib/TrustPreservation.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 201, The chain: what is done under his plans keeps the worth her judgment has under the reference plan, up to the allowances of the three wrongs, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for the composed rule of one adviser and a covered decision problem with its declared selector: (a) the deterministic chain: at each occasion the payoff of the act implemented is at least the payoff of the selector's act less the shortfall of her say below her judgment and the shortfall of what is done below her say, and the step from the limits of the three averages to the conclusion; (b) the chain theorem for a generated run, the payoff conclusion of trust preservation derived and not assumed; (c) a bound on the average shortfall of what is done below her say over the sampled starts, for a menu with slots that do not respect her authority by construction; (d) a guard that bounds the shortfall of her say below her judgment where a cost or a reward is attached to her answer, or a necessity result saying what such a guard must observe; (e) an instance in which every hypothesis holds jointly, with its record written out and a plan other than the reference plan in use.

## Source
ATTENTION.md, item 201 (The chain: what is done under his plans keeps the worth her judgment has under the reference plan, up to the allowances of the three wrongs); its context: `projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/INSTANCE.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md`, `lean/Workspace/Deference/Contrib/ChainPreservation.lean`, `lean/Workspace/Deference/Contrib/TrustPreservation.lean`.

## Notes
Filed by the second follow-up of the round `2026-12-07-composition` (prompts/2026-12-07-composition, PROMPT-followup-2.md) under the dispatch's scope grant (its §2, E: a new item for the chain if a Lean result answers one); the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`DECISIONS.md`, `2026-12-07--legitimacy-of-the-process-rulings`, rules 2 to 4; `CHAIN.md` of
the round `2026-12-07-composition`. By ruling, legitimacy is a conclusion and never a
hypothesis: the theorem sought reads that if the adviser refrains from the wrongs (acting on a
reserved matter without her say; making her say costly or rewarded; making her judgment worse
than under the reference plan) and the other stated hypotheses hold, then the process
preserves trust; a wrong that can be excluded by construction is excluded, the others are
bounded, and the statement says which is which. The chain is that theorem carried from her
judgment through her say to the act implemented, each wrong measured by a shortfall in payoff.
No maintainer decision is waited on.

Where it stands (`CHAIN.md`). (a) is delivered: proved on its page and kernel-checked as
`chain_pt`, `chain_avg`, `chain_limit` and `chain` of
`lean/Workspace/Deference/Contrib/ChainPreservation.lean`, with the inhabitant
`Witness.inhabited`; registered as `design.chain-from-judgment-to-act`. (b): the theorem is
proved on the page at sequence level, from the payoff conclusion of trust preservation
(`TRUST.md`, Proposition T4), which has the standing it has in item 200. The page says for
each allowance whether the composed rule makes it zero by construction, bounds it or assumes
it: the judgment allowance is bounded (by construction at the level of his forecasts, in fact
in the long run); the shortfall of what is done is zero where the plan that runs acts only on
her recorded approval and is otherwise a hypothesis, which is (c); the shortfall of her say is
bounded by nothing in the rule, which is (d). Three exact necessity instances, one per link,
are on the page and under no runner (`−1/2`, `−1/3`, `−1/4`), with two instances in which no
link fails (a parity; a moved outcome). (e): `INSTANCE.md` gives an instance on paper with
twenty-five hypotheses, eighteen holding by construction, four by results on paper and three
not shown, in which a plan other than the reference plan runs with limiting frequency at least
`1/10`; its record is stipulated and not written out. Left: (b) for a generated run; (c);
(d); (e) with a record and under a runner; coercion and bribery, the worsening of her
opportunities, standing entitlements and dependency, each named on the page at the place it
would enter and guarded by nothing.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CHAIN.md`, `INSTANCE.md`, `TRUST.md` and `COMPOSITION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/ChainPreservation.lean` and `lean/Workspace/Deference/Contrib/TrustPreservation.lean`.
*Consumed by:* item 198's framework instance, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
