---
id: design.chain-with-opportunity-allowance
kind: and
children: [design.chain-with-opportunity-allowance.record, design.chain-with-opportunity-allowance.bridge, design.chain-with-opportunity-allowance.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-composition}, {kind: priorities, ref: 201}, {kind: decision, ref: 2026-12-07--process-level-and-slots-rulings}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The chain from her judgment to what is done, with the opportunity allowance and no balance of the outcome: given finite samples of occasions indexed by a stage n, with a non-negative weight for each occasion of each sample; for each occasion four real payoffs, of the best act for the outcome, of the act the declared selector gives on her report, of the act she authorises and of the act implemented; two comparison sequences of real numbers, the reference sample's average best payoff and a rule's average payoff on the reference sample; and four real allowances; if for every positive margin, from some stage on, the weighted sum of the selector's regret (the best payoff less the selector's) less the rule's regret on the reference sample (the first comparison less the second) is at most the first allowance plus the margin, the first comparison less the weighted sum of the best payoffs is at most the second allowance plus the margin, the weighted sum of the shortfalls of her say below the selector's act is at most the third allowance plus the margin, and the weighted sum of the shortfalls of what is done below her say is at most the fourth allowance plus the margin: then for every positive margin, from some stage on, the weighted sum of the payoffs of what is done less the rule's average payoff is at least minus the sum of the four allowances minus the margin.

## Source
projects/normativity/CLAIMS.md, entry `design.chain-with-opportunity-allowance` (class lean-proved, status active, origin round 2026-12-07-composition; answers item 201).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md; context: projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md.
The signature of `Workspace.Deference.Contrib.ChainPreservation.chain_opp` in lean/Workspace/Deference/Contrib/ChainPreservation.lean.

## Notes
Filed by the third follow-up of the round `2026-12-07-composition` (prompts/2026-12-07-composition, PROMPT-followup-3.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 201 (ruling F2), which the result answers in part. It is the deterministic step of item 201 in the form the page states after the third follow-up: from the regret conclusion, a bound on the fall of the best payoff, and the two shortfall bounds, with no balance of the outcome. The first limit is, on the page, the regret conclusion of the round's statement of trust preservation, which the declaration takes as a hypothesis; no bound on the opportunity term or on either shortfall is in the declaration, and the page says that nothing in the composed rule bounds the opportunity allowance or the authorisation shortfall. The statement is about real sequences and finite weighted sums: that they are averages over the sampled starts of a run, and that the first payoff is the best available, are readings.
