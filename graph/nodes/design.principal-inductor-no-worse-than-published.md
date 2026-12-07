---
id: design.principal-inductor-no-worse-than-published
kind: and
children: [design.principal-inductor-no-worse-than-published.record, design.principal-inductor-no-worse-than-published.bridge, design.principal-inductor-no-worse-than-published.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}, {kind: priorities, ref: 197}, {kind: decision, ref: 2026-12-07--principal-inductor-direct-stake-and-access}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
A principal who is a market reading his published prices does at least as well as what he published. The principal is a market that prices, on her reading day of each episode, a binary question whose answer is recorded and reaches her deductive process within a fixed number of episodes. At some episodes a published price of the question, a rational number in the unit interval, is on record before she trades. Consider her traders that buy the question at her price in the amount by which the published price exceeds her price, and those that sell it in the amount by which her price exceeds the published price, at the episodes with a published price, one trader for each settlement account and each small stake fraction. If her prices of the questions lie in the unit interval, every stage of her process is consistent, none of those traders exploits her market, and the episodes with a published price are infinitely many, then over those episodes the long-run average of her squared error, less the squared error of the published price, plus the squared distance between the two prices, is at most zero. Nothing is assumed of the party who published.

## Source
projects/normativity/CLAIMS.md, entry `design.principal-inductor-no-worse-than-published` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 197).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md.
The signature of `Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.P1` in lean/Workspace/Deference/Contrib/TwoInductor.lean.

## Notes
Filed by the seventh follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup-7.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 197 (ruling F2), which the result answers in part. A statement about the principal's market (category II in the round's vocabulary), kept apart from the results that assume nothing of her. The stake is a direct purchase of the question at her price; the price-weighted lemma registered beside it in the same round is not used. The pair of markets and its existence are on paper.
