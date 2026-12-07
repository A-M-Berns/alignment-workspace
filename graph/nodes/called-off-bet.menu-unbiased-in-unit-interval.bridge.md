---
id: called-off-bet.menu-unbiased-in-unit-interval.bridge
kind: leaf
leaf_kind: bridge
attribution: formalizer-stated
size: S
size_reason: "one signature against the page's reading"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The declaration `Workspace.Deference.Contrib.CalledOffLearner.menu_unbiased` formalizes the claim as the representation reads it: the called-off-bet lemma for a finite menu and a quantity in the unit interval, for a market, a deductive process, a finite set of slots, a sample of episodes and a choice of slot at each episode, and for each slot a family of bets (strictly increasing forecast days and, at each episode, a condition sentence, a mesh of threshold sentences, a rational floor in (0, 1], realised indicators of the condition and of each threshold, and a lag) such that the condition of a slot is realised exactly at the sampled episodes at which that slot is chosen: if for each slot the floors have bounded partial sums, the market's prices at forecast days of the condition and of each threshold's conjunction with it are nonnegative, every world consistent with the deductive process at the forecast day lag-plus-one episodes later agrees with the realised indicators, every stage of the deductive process has a consistent world, the number of sampled episodes tends to infinity, at the sampled episodes the thresholds of the chosen slot read a quantity in [0, 1] (threshold t holds exactly when the quantity exceeds t over the mesh), the reciprocal of the mesh tends to zero uniformly over the slots, and no account trader of any slot, either side, any of its lag-plus-one settlement accounts and any rational stake fraction in (0, 1/6] exploits the market relative to the deductive process, then over the sampled episodes the average of the quantity less the chosen slot's forecast (the average over its thresholds of the smaller of one and the price of the conjunction over the larger of the condition's price and the floor) has limsup at most zero, and so has the average of the forecast less the quantity. Each average is normalised by the number of sampled episodes, and no slot need be chosen infinitely often. An account trader is built from a slot's sentences, floors and realised indicators alone: at the forecast days of the episodes congruent to its account modulo lag plus one it stakes a fixed fraction of its settled wealth on the average over thresholds of the called-off trades.

## Source
projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md, §1 (conditional forecasts, his estimates) and §6, step 1; projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REVIEWS.md, the rows for answer 2 of review 61; the signature of `Workspace.Deference.Contrib.CalledOffLearner.menu_unbiased` in lean/Workspace/Deference/Contrib/CalledOffLearner.lean.
