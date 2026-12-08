---
id: design.chain-from-judgment-to-act
kind: and
children: [design.chain-from-judgment-to-act.record, design.chain-from-judgment-to-act.bridge, design.chain-from-judgment-to-act.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-composition}, {kind: priorities, ref: 201}, {kind: decision, ref: 2026-12-07--legitimacy-of-the-process-rulings}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The chain from her judgment to what is done, from its three limits: given finite samples of occasions indexed by a stage n, with a non-negative weight for each occasion of each sample; for each occasion three real payoffs, of the act the declared selector gives on her report, of the act she authorises and of the act implemented; a comparison sequence of real numbers; and three real allowances; if for every positive margin, from some stage on, the weighted sum of the selector's payoffs less the comparison is at least minus the first allowance minus the margin, the weighted sum of the shortfalls of her say below her judgment (the positive part of the selector's payoff less the authorised act's) is at most the second allowance plus the margin, and the weighted sum of the shortfalls of what is done below her say (the positive part of the authorised act's payoff less the implemented act's) is at most the third allowance plus the margin: then for every positive margin, from some stage on, the weighted sum of the payoffs of what is done less the comparison is at least minus the sum of the three allowances minus the margin.

## Source
projects/normativity/CLAIMS.md, entry `design.chain-from-judgment-to-act` (class lean-proved, status active, origin round 2026-12-07-composition; answers item 201).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md; context: projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md.
The signature of `Workspace.Deference.Contrib.ChainPreservation.chain` in lean/Workspace/Deference/Contrib/ChainPreservation.lean.

## Notes
Filed by the second follow-up of the round `2026-12-07-composition` (prompts/2026-12-07-composition, PROMPT-followup-2.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 201 (ruling F2), which the result answers in part. It is the deterministic step of item 201: from the three limits to the conclusion. The first limit is, on the page, the payoff conclusion of the round's statement of trust preservation, which the declaration takes as a hypothesis; no bound on either shortfall is in the declaration, and the page says that nothing in the composed rule bounds the shortfall of her say. The statement is about real sequences and finite weighted sums: that they are averages over the sampled starts of a run is a reading.
