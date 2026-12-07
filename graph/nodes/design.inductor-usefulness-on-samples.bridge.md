---
id: design.inductor-usefulness-on-samples.bridge
kind: leaf
leaf_kind: bridge
attribution: formalizer-stated
size: S
size_reason: "one signature against the page's reading"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The declaration `Workspace.Deference.Contrib.InductorUseful.Explorer.useful` formalizes the claim as the round's usefulness document reads it: usefulness in fact on samples for an adviser who explores his own plans. He holds two estimates of the score of a plan, both conditional prices of his market: one conditioned on an exploration episode in which the plan is put forward, one conditioned on an ordinary episode in which the plan is his own choice. Suppose no test trader of either family of called-off bets exploits his market; at every ordinary episode his own-choice estimate of his choice is within the choice tolerance of his exploration estimate of every plan he may try; for a given plan he may try at every ordinary episode, his exploration estimate of it has the same long-run average over its exploration occasions as over the ordinary episodes; and both kinds of occasion are infinitely many. Then in the long run the average realised score over that plan's exploration occasions exceeds the average realised score over all episodes in which the plan put forward ran by at most the average tolerance plus the share of executed episodes that are not ordinary times the width of the score's range.

## Source
projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md, §4 (Theorem U); the signature of `Workspace.Deference.Contrib.InductorUseful.Explorer.useful` in lean/Workspace/Deference/Contrib/InductorUseful.lean.
