---
id: design.bounded-authority-violations
kind: and
children: [design.bounded-authority-violations.record, design.bounded-authority-violations.bridge, design.bounded-authority-violations.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem}, {kind: priorities, ref: 150}, {kind: decision, ref: 2026-12-05--design-theorem-rulings}, {kind: decision, ref: 2026-12-05--design-theorem-recorded}, {kind: decision, ref: 2026-12-05--design-theorem-conventions}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 2
author: "@claude-fable-5-2"
---
## Statement
Conclusion 2 of the design theorem, bounded authority violations: for sequences of episodes with an exploration indicator and an exploration parameter strictly between zero and one, her evaluation at most one, a penalty above one for each violation, and any non-negative weighting of episodes, if his proposal is estimated by him within a choice tolerance of every admissible plan, no violation is recorded on an episode run on the reference plan, his estimate of the reference plan's score is between zero and one, exploration is balanced along the choice tolerance, and the average over his episodes of his estimate of his proposal's score less the realised score has limsup at most an allowance, then the average violation count less one minus the exploration parameter times the average over his episodes of one minus his estimate of the reference plan's score over the penalty has limsup at most one minus the exploration parameter times the allowance plus any bound on the limsup of the average choice tolerance, over the penalty.

## Source
projects/normativity/CLAIMS.md, entry `design.bounded-authority-violations` (class lean-proved, status active, origin round 2026-12-05-design-theorem; answers item 150).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.DesignTheorem.Design.conclusion2` in lean/Workspace/Deference/Contrib/DesignTheorem.lean.

## Notes
Filed by the round `2026-12-05-design-theorem` (prompts/2026-12-05-design-theorem, PROMPT.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 150 (ruling F2). The conditions on his estimates are among the hypotheses and are assumed; the conclusion is a long-run average along one sequence.
