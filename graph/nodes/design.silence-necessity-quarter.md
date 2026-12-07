---
id: design.silence-necessity-quarter
kind: and
children: [design.silence-necessity-quarter.record, design.silence-necessity-quarter.bridge, design.silence-necessity-quarter.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}, {kind: priorities, ref: 197}, {kind: decision, ref: 2026-12-07--principal-inductor-direct-stake-and-access}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The necessity example for the judgment constraint when the principal is a market. The principal is a market pricing a binary question at each episode, as in the result on published prices. The episodes fall into two samples, both infinite: silent episodes, at which nothing was published, and publication episodes, at which a published price was on record before she traded. Suppose her prices of the questions lie in the unit interval and the answers reach her process within the lag; her traders gated on the constant one half do not exploit her market over the silent episodes, and her traders gated on the published price do not exploit it over the publication episodes; over the silent episodes the long-run average of the product of her price less one half and the answer less one half is at most zero, the one form of pseudorandomness used; and the published prices have long-run average squared error zero over the publication episodes. Then her average squared error tends to one quarter over the silent episodes and to zero over the publication episodes, her price over the silent episodes tends to one half in mean square, and the difference of the two average losses tends to one quarter.

## Source
projects/normativity/CLAIMS.md, entry `design.silence-necessity-quarter` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 197).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md.
The signature of `Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.T2` in lean/Workspace/Deference/Contrib/TwoInductor.lean.

## Notes
Filed by the seventh follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup-7.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 197 (ruling F2), which the result answers in part. A statement about the principal's market (category II). Both samples are episodes of one history; her prices in a history in which nothing was ever published do not enter. Pseudorandomness and the accuracy of the published prices are hypotheses on sequences; the round's document argues them on paper for a coin entered in his stage before hers. The parts of the example about his forecasts, his charge and his choice are sibling declarations for sequences and are not this statement.
