---
id: design.inductor-usefulness-one-estimate.bridge
kind: leaf
leaf_kind: bridge
attribution: formalizer-stated
size: S
size_reason: "one signature against the page's reading"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The declaration `Workspace.Deference.Contrib.WeightedBet.MixedExplorer.useful` formalizes the claim as the round's document reads it: usefulness in fact on samples with one score estimate per plan and no test. He holds one estimate of the score of each plan, a conditional price of his market conditioned on the plan being put forward. At every episode the plan put forward is executed: at an exploration episode it was drawn, at an ordinary episode it is his own choice. Suppose no account trader of a plan's family of called-off bets with its stake multiplied by the exploration odds, a feature of the day's prices, exploits his market on the upper side, and none with its stake multiplied by the complement of the odds on the lower side; at every ordinary episode his estimate of his choice is within the choice tolerance of his estimate of every plan; for every plan the sample of its occasions weighted by the odds transfers to its exploration occasions, in that the difference of the two error sums is small against the number of episodes; for a given plan his estimate of it has the same long-run average over its exploration occasions as over the ordinary episodes; and its exploration occasions and the ordinary episodes each have positive density. Then in the long run the average realised score over that plan's exploration occasions exceeds the average realised score over all episodes by at most the average tolerance plus the share of episodes that are not ordinary times the width of the score's range.

## Source
projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md; the signature of `Workspace.Deference.Contrib.WeightedBet.MixedExplorer.useful` in lean/Workspace/Deference/Contrib/WeightedBet.lean.
