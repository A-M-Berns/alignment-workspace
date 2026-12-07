---
id: design.inductor-learner-three-inequalities
kind: and
children: [design.inductor-learner-three-inequalities.record, design.inductor-learner-three-inequalities.bridge, design.inductor-learner-three-inequalities.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}, {kind: priorities, ref: 187}, {kind: decision, ref: 2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The three inequalities of the design theorem for a learner over a record: given slots with a reference slot, protected types and a window; the record sequences of the abstract theorem on sampled stretches (the episodes in which his proposal is executed, the sampled A-starts and R-starts, her evaluation between minus delta and one, a bounded count of violations, her losses in [0, 1], his proposals, with no sampled A-start at an episode where he proposes the reference slot); a market and a deductive process; and three families of called-off bets on thresholds, each conditioned on the event it is tested on (for the normalised score, his proposal is executed and is this slot; for each loss coordinate, a sampled A-start with his proposal this slot, and a sampled R-start), each meeting the hypotheses of the called-off-bet lemma for a menu, with meshes growing, and with no account trader of any family exploiting the market: let his estimate of a slot's score be the rescaled forecast of the first family, and his forecast of a loss under a slot be the R-start forecast for the reference slot and the A-start forecast for any other. If his proposals are admissible at sampled A-starts and, where executed, within the choice tolerance of the best admissible slot by his estimates, his reference forecasts are balanced between the two kinds of start, and the executed episodes and the starts of each kind are infinitely many, then in the limit: over executed episodes the average count of violations exceeds the average score-implied bound by at most the average choice tolerance over the penalty; for any admissible alternative the average of its estimate less the realised score over executed episodes is at most the average choice tolerance; and the weighted sum over coordinates of the positive part of the average loss over sampled A-starts less the average over sampled R-starts is at most the average degradation tolerance.

## Source
projects/normativity/CLAIMS.md, entry `design.inductor-learner-three-inequalities` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 187).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md.
The signature of `Workspace.Deference.Contrib.CalledOffLearner.Learner.T1` in lean/Workspace/Deference/Contrib/CalledOffLearner.lean.

## Notes
Filed by the second follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup-2.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 187 (ruling F2), which the result answers in part. The result is for a market that the test traders do not exploit, along a record meeting the stated conditions; that such a market exists for a causally generated record with a random coin is a target of the representation (E1′) and is not proved. The balance condition is a hypothesis and no probability is in the declaration.
