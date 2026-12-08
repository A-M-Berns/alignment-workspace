---
id: item-201
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 201 per its deliverable shape and acceptance check: The chain: what is done under his plans against a declared rule on her record under the reference plan, up to five measured allowances."
who: agent
item: "201"
title: "The chain: what is done under his plans against a declared rule on her record under the reference plan, up to five measured allowances"
section: "Normativity line — legitimacy"
maintainer_order: 215
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for the composed rule of one adviser and a covered decision problem with its declared selector: (a) the deterministic chain: at each occasion the payoff of the act implemented is at least the payoff of the selector's act less the authorisation shortfall and the implementation shortfall, and the step from the limits of the averages to the conclusion, with the opportunity allowance in place of a balance hypothesis; (b) the chain theorem for a generated run, the regret conclusion of trust preservation derived and not assumed; (c) a bound on the average implementation shortfall over the sampled starts, from an execution mechanism's specification; (d) an instance in which every hypothesis holds jointly, with its record generated and written out and a plan other than the reference plan in use."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the verification document says which of (a) to (d) it delivers and which hypotheses of each remain."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-composition}
  - {kind: decision, ref: 2026-12-07--legitimacy-of-the-process-rulings}
  - {kind: decision, ref: 2026-12-07--one-adviser-second-followup-design}
  - {kind: decision, ref: 2026-12-07--process-level-and-slots-rulings}
  - {kind: decision, ref: 2026-12-07--one-adviser-third-followup-design}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-existence}
  - {kind: decision, ref: 2026-12-07--real-existence-rulings}
  - {kind: decision, ref: 2026-12-07--existence-round-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/INSTANCE.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/INPUTS.md", "lean/Workspace/Deference/Contrib/ChainPreservation.lean", "lean/Workspace/Deference/Contrib/TrustPreservation.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 2
---
## Statement
Item 201, The chain: what is done under his plans against a declared rule on her record under the reference plan, up to five measured allowances, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for the composed rule of one adviser and a covered decision problem with its declared selector: (a) the deterministic chain: at each occasion the payoff of the act implemented is at least the payoff of the selector's act less the authorisation shortfall and the implementation shortfall, and the step from the limits of the averages to the conclusion, with the opportunity allowance in place of a balance hypothesis; (b) the chain theorem for a generated run, the regret conclusion of trust preservation derived and not assumed; (c) a bound on the average implementation shortfall over the sampled starts, from an execution mechanism's specification; (d) an instance in which every hypothesis holds jointly, with its record generated and written out and a plan other than the reference plan in use.

## Source
ATTENTION.md, item 201 (The chain: what is done under his plans against a declared rule on her record under the reference plan, up to five measured allowances); its context: `projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/INSTANCE.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/INPUTS.md`, `lean/Workspace/Deference/Contrib/ChainPreservation.lean`, `lean/Workspace/Deference/Contrib/TrustPreservation.lean`.

## Notes
Filed by the second follow-up of the round `2026-12-07-composition` (prompts/2026-12-07-composition, PROMPT-followup-2.md) under the dispatch's scope grant (its §2, E: a new item for the chain if a Lean result answers one), and restated by the third follow-up (PROMPT-followup-3.md, §2 F) under `2026-12-07--process-level-and-slots-rulings`; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`DECISIONS.md`, `2026-12-07--process-level-and-slots-rulings`, rules 2 and 3; `CHAIN.md` of the
round `2026-12-07-composition`. By ruling the chain is an account of how decision quality can
be lost between her judgment and what is done, and it does not classify wrongs: its allowances
are performance quantities, a wrong is excluded or bounded by a structural guard, and a
separate statement shows what the guard does to an allowance. The theorem: over the sampled
starts, the average payoff of what is done under his plans is in the limit at least a declared
rule's on her record under the reference plan, less five allowances: comparative decision
regret, the authorisation shortfall against the declared selector, the implementation
shortfall against the authorised act, the reference deficiency, and the opportunity allowance,
the worsening of her best available outcome between the samples. No maintainer decision is
waited on.

Where it stands (`CHAIN.md`). (a) is delivered: proved on its page and kernel-checked in
`lean/Workspace/Deference/Contrib/ChainPreservation.lean`: `chain_pt`, `chain_avg`; the
balanced form `chain_limit`, `chain`, with `Witness.inhabited`, registered as
`design.chain-from-judgment-to-act`; and the form with the opportunity allowance and no
balance, `chain_opp_limit`, `chain_opp`, with `OppWitness.inhabited` and `OppWitness.attained`,
registered as `design.chain-with-opportunity-allowance`. (b): the theorem is proved on the page
at sequence level from the regret conclusion of trust preservation (`TRUST.md`, Proposition T4
and its corollary), which has the standing it has in item 200. The page gives each allowance
its standing in the composed rule: comparative decision regret is bounded under hypotheses,
forecast restraint bounding his forecast charge by construction and the worsening in fact
resting on the calibration or invariance premises; the implementation shortfall is zero by
construction where the execution protocol implements exactly the recorded authorised act,
which acting only on her approval does not give, and is otherwise a hypothesis, which is (c);
the authorisation shortfall, the reference deficiency and the opportunity allowance are
bounded by nothing in the rule. Five exact necessity instances, one per allowance, are on the
page and under no runner (`−1/2`, `−1/3`, `−1/4`, `−1` for a moved outcome, `−1/2` for a poor
reference), with four instances showing that no allowance identifies a wrong and five things
the chain is not exhaustive of. (d): `INSTANCE.md` has a partial joint specification (three
hypotheses not shown, the record stipulated with no generator) and a witness with stipulated
prices in which restraint binds and the chain's conclusion is a gain of `1/2`, given her
reception and her say; neither has a generated record or is under a runner. Left: (b) for a
generated run; (c); (d). A guard bounding the authorisation shortfall is item 202 and a guard
bounding the opportunity allowance is item 203, both open research. Standing entitlements and
dependency have no quantity on the page.

The round `2026-12-07-existence` (`MEMBERSHIP.md` §§3, 5 in
`projects/normativity/legitimacy/rounds/2026-12-07-existence`; in Lean
`FirmOverTraders.exists_coupled_run`, registered as
`design.market-for-causal-traders-coupled-run`) bears on (c) and on the instance with a
generated record. A record generated from the market's own prices, with non-exploitation by
any countable causal family along it, now exists as a kernel-checked statement; the composed
rule as the record rule of that statement and the test traders as such a family are on paper
(item 205). For the witness with stipulated prices run with a constructed market: its three
market rows are shown; four rows that held by stipulation of his prices (that the revealing
plan has charge zero and the misleading one is never drawn, the exact share of off-support
draws, infinitely many starts, the positive mass of the exploration weight) become quantities
of the run that are not shown; the misleading plan starts an exploration stretch only finitely
often; his average score over draw episodes is in the limit at least one fifth; no limiting
frequency and no gain is proved. The two hypotheses about her stay as they were.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CHAIN.md`, `INSTANCE.md`, `TRUST.md`, `COMPOSITION.md` and `INPUTS.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/ChainPreservation.lean` and `lean/Workspace/Deference/Contrib/TrustPreservation.lean`.
*Consumed by:* item 198's framework instance, items 202 and 203, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
