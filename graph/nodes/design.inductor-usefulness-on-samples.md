---
id: design.inductor-usefulness-on-samples
kind: and
children: [design.inductor-usefulness-on-samples.record, design.inductor-usefulness-on-samples.bridge, design.inductor-usefulness-on-samples.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}, {kind: priorities, ref: 189}, {kind: decision, ref: 2026-12-07--usefulness-plans-as-communication-and-act}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
Usefulness in fact on samples for an adviser who explores his own plans. He holds two estimates of the score of a plan, both conditional prices of his market: one conditioned on an exploration episode in which the plan is put forward, one conditioned on an ordinary episode in which the plan is his own choice. Suppose no test trader of either family of called-off bets exploits his market; at every ordinary episode his own-choice estimate of his choice is within the choice tolerance of his exploration estimate of every plan he may try; for a given plan he may try at every ordinary episode, his exploration estimate of it has the same long-run average over its exploration occasions as over the ordinary episodes; and both kinds of occasion are infinitely many. Then in the long run the average realised score over that plan's exploration occasions exceeds the average realised score over all episodes in which the plan put forward ran by at most the average tolerance plus the share of executed episodes that are not ordinary times the width of the score's range.

## Source
projects/normativity/CLAIMS.md, entry `design.inductor-usefulness-on-samples` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 189).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md.
The signature of `Workspace.Deference.Contrib.InductorUseful.Explorer.useful` in lean/Workspace/Deference/Contrib/InductorUseful.lean.

## Notes
Filed by the fifth follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup-5.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 189 (ruling F2), which the result answers in part. It is a comparison of averages over occasions that happened, for a market that the test traders do not exploit; balance is a hypothesis of the declaration and is derived on paper from an outside draw at constant odds; the choice test at ordinary episodes holds by construction only for a rule that proceeds where it passes, and the result does not show that such a rule proceeds at a positive share of episodes.
