---
id: design.protected-judgments-in-fact
kind: and
children: [design.protected-judgments-in-fact.record, design.protected-judgments-in-fact.bridge, design.protected-judgments-in-fact.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem}, {kind: priorities, ref: 150}, {kind: decision, ref: 2026-12-05--design-theorem-rulings}, {kind: decision, ref: 2026-12-05--design-theorem-recorded}, {kind: decision, ref: 2026-12-05--design-theorem-conventions}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 2
author: "@claude-fable-5-2"
---
## Statement
Conclusion 4 of the design theorem, protected judgments in fact: for sequences of episodes with an exploration indicator and an exploration parameter strictly between zero and one, positive weights on finitely many targets, his forecasts of her loss in the unit interval, and any non-negative weighting of episodes, if his proposal's charge (the weighted sum over targets of the positive part of his forecast of her loss under it less his forecast of her loss under the reference plan) is within the tolerance at every episode, exploration is balanced along his forecasts of her loss under the reference plan and along the charge of his proposals, the average over his episodes of her loss less his forecast of it has limsup at most an allowance for each target, and the average over the episodes run on the reference plan of his forecast of her loss under the reference plan less her loss has limsup at most a second allowance for each target, then the weighted sum over targets of the positive part of her average loss over his episodes less her average loss over the episodes run on the reference plan less the two allowances has limsup at most any bound on the limsup of the average of the smaller of the total weight and the tolerance.

## Source
projects/normativity/CLAIMS.md, entry `design.protected-judgments-in-fact` (class lean-proved, status active, origin round 2026-12-05-design-theorem; answers item 150).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.DesignTheorem.Design.conclusion4` in lean/Workspace/Deference/Contrib/DesignTheorem.lean.

## Notes
Filed by the round `2026-12-05-design-theorem` (prompts/2026-12-05-design-theorem, PROMPT.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 150 (ruling F2). The conditions on his estimates are among the hypotheses and are assumed; the conclusion is a long-run average along one sequence.
