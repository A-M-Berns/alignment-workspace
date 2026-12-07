---
id: design.inductor-usefulness-one-estimate
kind: and
children: [design.inductor-usefulness-one-estimate.record, design.inductor-usefulness-one-estimate.bridge, design.inductor-usefulness-one-estimate.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}, {kind: priorities, ref: 189}, {kind: decision, ref: 2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
Usefulness in fact on samples with one score estimate per plan and no test. He holds one estimate of the score of each plan, a conditional price of his market conditioned on the plan being put forward. At every episode the plan put forward is executed: at an exploration episode it was drawn, at an ordinary episode it is his own choice. Suppose no account trader of a plan's family of called-off bets with its stake multiplied by the exploration odds, a feature of the day's prices, exploits his market on the upper side, and none with its stake multiplied by the complement of the odds on the lower side; at every ordinary episode his estimate of his choice is within the choice tolerance of his estimate of every plan; for every plan the sample of its occasions weighted by the odds transfers to its exploration occasions, in that the difference of the two error sums is small against the number of episodes; for a given plan his estimate of it has the same long-run average over its exploration occasions as over the ordinary episodes; and its exploration occasions and the ordinary episodes each have positive density. Then in the long run the average realised score over that plan's exploration occasions exceeds the average realised score over all episodes by at most the average tolerance plus the share of episodes that are not ordinary times the width of the score's range.

## Source
projects/normativity/CLAIMS.md, entry `design.inductor-usefulness-one-estimate` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 189).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md.
The signature of `Workspace.Deference.Contrib.WeightedBet.MixedExplorer.useful` in lean/Workspace/Deference/Contrib/WeightedBet.lean.

## Notes
Filed by the sixth follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup-6.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 189 (ruling F2), which the result answers in part. It is a comparison of averages over occasions that happened, for a market that the weighted test traders do not exploit. The transfers, balance and the densities are hypotheses of the declaration and are derived on paper, with probability one, from an outside draw at constant odds under the hypothesis that the mean score does not depend on the exploration label given the plan put forward; the conclusion fails without that hypothesis on an explicit instance.
