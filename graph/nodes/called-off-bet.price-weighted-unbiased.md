---
id: called-off-bet.price-weighted-unbiased
kind: and
children: [called-off-bet.price-weighted-unbiased.record, called-off-bet.price-weighted-unbiased.bridge, called-off-bet.price-weighted-unbiased.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}, {kind: priorities, ref: 103}, {kind: decision, ref: 2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The called-off-bet lemma with a stake weighted by a feature of the day's prices. Take a family of called-off bets on a quantity in the unit interval, settled within a bounded lag, and a weight that is an expressible feature of the prices of the forecast day with value between zero and one on the market. Suppose no account trader of the family, with its stake of each episode multiplied by the weight, exploits the market, on either side at any rational stake fraction up to one sixth, and the weighted realised mass, the sum of the weight over the occasions on which the condition is realised, diverges. Then the average of the quantity less its conditional forecast over the realised occasions, weighted by the weight and normalised by the weighted realised mass, has limit superior at most zero, and so has the average with the sign reversed.

## Source
projects/normativity/CLAIMS.md, entry `called-off-bet.price-weighted-unbiased` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 103).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md.
The signature of `Workspace.Deference.Contrib.WeightedBet.weighted_unbiased` in lean/Workspace/Deference/Contrib/WeightedBet.lean.

## Notes
Filed by the sixth follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup-6.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 103 (ruling F2), which the result answers in part. The weight may be a function of the forecast under test; it is asked a rank and a range and no lower bound. That the weighted account traders are in the class of traders a constructed market is unexploited by is argued on paper and checked by nothing.
