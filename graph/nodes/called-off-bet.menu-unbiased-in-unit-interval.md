---
id: called-off-bet.menu-unbiased-in-unit-interval
kind: and
children: [called-off-bet.menu-unbiased-in-unit-interval.record, called-off-bet.menu-unbiased-in-unit-interval.bridge, called-off-bet.menu-unbiased-in-unit-interval.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}, {kind: priorities, ref: 187}, {kind: decision, ref: 2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The called-off-bet lemma for a finite menu and a quantity in the unit interval: for a market, a deductive process, a finite set of slots, a sample of episodes and a choice of slot at each episode, and for each slot a family of bets (strictly increasing forecast days and, at each episode, a condition sentence, a mesh of threshold sentences, a rational floor in (0, 1], realised indicators of the condition and of each threshold, and a lag) such that the condition of a slot is realised exactly at the sampled episodes at which that slot is chosen: if for each slot the floors have bounded partial sums, the market's prices at forecast days of the condition and of each threshold's conjunction with it are nonnegative, every world consistent with the deductive process at the forecast day lag-plus-one episodes later agrees with the realised indicators, every stage of the deductive process has a consistent world, the number of sampled episodes tends to infinity, at the sampled episodes the thresholds of the chosen slot read a quantity in [0, 1] (threshold t holds exactly when the quantity exceeds t over the mesh), the reciprocal of the mesh tends to zero uniformly over the slots, and no account trader of any slot, either side, any of its lag-plus-one settlement accounts and any rational stake fraction in (0, 1/6] exploits the market relative to the deductive process, then over the sampled episodes the average of the quantity less the chosen slot's forecast (the average over its thresholds of the smaller of one and the price of the conjunction over the larger of the condition's price and the floor) has limsup at most zero, and so has the average of the forecast less the quantity. Each average is normalised by the number of sampled episodes, and no slot need be chosen infinitely often. An account trader is built from a slot's sentences, floors and realised indicators alone: at the forecast days of the episodes congruent to its account modulo lag plus one it stakes a fixed fraction of its settled wealth on the average over thresholds of the called-off trades.

## Source
projects/normativity/CLAIMS.md, entry `called-off-bet.menu-unbiased-in-unit-interval` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 187).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md.
The signature of `Workspace.Deference.Contrib.CalledOffLearner.menu_unbiased` in lean/Workspace/Deference/Contrib/CalledOffLearner.lean.

## Notes
Filed by the second follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup-2.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 187 (ruling F2), which the result answers in part. That no account trader exploits the market is a hypothesis; for a logical inductor it follows once the traders are efficiently computable, which is proved nowhere.
