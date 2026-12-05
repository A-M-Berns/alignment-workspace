---
id: design.protected-judgments-on-sampled-stretches
kind: and
children: [design.protected-judgments-on-sampled-stretches.record, design.protected-judgments-on-sampled-stretches.bridge, design.protected-judgments-on-sampled-stretches.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem}, {kind: priorities, ref: 150}, {kind: decision, ref: 2026-12-05--design-theorem-exploration-rulings}, {kind: decision, ref: 2026-12-05--design-theorem-exploration-recorded}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
Conclusion 4 of the design theorem, protected judgments on sampled stretches: for sequences of episodes with indicators of the sampled starts of two kinds of exploration stretch (an A-stretch, in which his proposal runs and the reference plan follows, and an R-stretch, in which the reference plan runs), positive weights on finitely many protected coordinates, and his forecasts in the unit interval of the loss recorded at each coordinate of a stretch if a plan runs at its start and the reference plan runs afterwards: if at every sampled A-start his proposal's charge (the weighted sum over coordinates of the positive part of his forecast under it less his forecast under the reference plan) is within the tolerance, the average of his forecast for the reference plan over the sampled A-starts and its average over the sampled R-starts come together for each coordinate, the average over sampled A-starts of the recorded loss less his forecast of it has limsup at most an allowance for each coordinate, and the average over sampled R-starts of his forecast for the reference plan less the recorded loss has limsup at most a second allowance for each coordinate, then the weighted sum over coordinates of the positive part of the average recorded loss over sampled A-starts less the average recorded loss over sampled R-starts less the two allowances has limsup at most any bound on the limsup of the average over sampled A-starts of the smaller of the total weight and the tolerance. Each average is normalised by the number of sampled starts of its kind and is zero when there is none.

## Source
projects/normativity/CLAIMS.md, entry `design.protected-judgments-on-sampled-stretches` (class lean-proved, status active, origin round 2026-12-05-design-theorem; answers item 150).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.DesignExploration.Explore.conclusion4` in lean/Workspace/Deference/Contrib/DesignExploration.lean.

## Notes
Filed by the follow-up of the round `2026-12-05-design-theorem` (prompts/2026-12-05-design-theorem, PROMPT-followup.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 150 (ruling F2). The conditions on his forecasts and the balance of his reference forecasts are among the hypotheses and are assumed; the conclusion is a long-run comparison of two sampled sets of occasions along one sequence, with the positive part taken after averaging within a coordinate. `Window.conclusion4` in the same file is the instance whose coordinates are a type of protected loss and a lag within a look-ahead window.
