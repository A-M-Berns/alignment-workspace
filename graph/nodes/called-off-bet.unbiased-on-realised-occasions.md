---
id: called-off-bet.unbiased-on-realised-occasions
kind: and
children: [called-off-bet.unbiased-on-realised-occasions.record, called-off-bet.unbiased-on-realised-occasions.bridge, called-off-bet.unbiased-on-realised-occasions.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}, {kind: priorities, ref: 187}, {kind: decision, ref: 2026-12-06--two-inductor-representation-signed-off}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The called-off-bet lemma, a conditional price unbiased on the occasions its condition is realised: for a market, a deductive process, strictly increasing forecast days, and for each episode a condition and a target (sentences), a rational floor in (0, 1], and realised indicators of the condition and of the target that every world consistent with the deductive process at the next forecast day agrees with: if the floors have bounded partial sums, the market's prices of the condition and of the conjunction of target and condition at each forecast day are nonnegative, every stage of the deductive process has a consistent world, the number of episodes at which the condition is realised tends to infinity, and no called-off trader of either side with a rational stake fraction in (0, 1/6] exploits the market relative to the deductive process, then over the episodes at which the condition is realised the average of the target's indicator less the forecast (the smaller of one and the price of the conjunction over the larger of the condition's price and the floor, at the forecast day) has limsup at most zero, and so has the average of the forecast less the target's indicator. Each average is normalised by the number of realised episodes. A called-off trader is built from the conditions, targets, floors and realised indicators alone: at each forecast day it stakes a fixed fraction of its settled wealth on buying the conjunction and selling forecast-many shares of the condition (one side, scaled by a gate that closes as the conjunction's price rises above the floored condition price), or on the reverse trade (the other side).

## Source
projects/normativity/CLAIMS.md, entry `called-off-bet.unbiased-on-realised-occasions` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 187).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/CURRENT.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md.
The signature of `Workspace.Deference.Contrib.CalledOffBet.Bet.unbiased` in lean/Workspace/Deference/Contrib/CalledOffBet.lean.

## Notes
Filed by the follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 187 (ruling F2), which the result answers in part: it is step 1 of the order of proof of the representation, one condition family with a binary target settled before the next forecast day. That no called-off trader exploits the market is a hypothesis; for a logical inductor it follows once the traders are efficiently computable, which is proved nowhere.
