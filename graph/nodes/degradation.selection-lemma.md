---
id: degradation.selection-lemma
kind: and
children: [degradation.selection-lemma.record, degradation.selection-lemma.bridge, degradation.selection-lemma.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration}, {kind: priorities, ref: 175}, {kind: decision, ref: 2026-12-03--in-fact-as-no-identifiable-error}, {kind: decision, ref: 2026-12-03--in-fact-calibration-recorded}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The selection lemma: for a finite type of acts and any sequence of acts taken, if his price for whether he takes each act and his price for a bounded outcome times whether he takes it are each calibrated along a class of tests with values in [0, 1] that is closed under multiplication by Lipschitz [0, 1]-valued functions of those two prices, and his conditional forecast for each act is the clipped ratio of the two prices where the first is positive, or equals the outcome whenever the act is taken, then along every test of divergent weight the weighted sum of his forecast for the act taken less the outcome is of smaller order than the test's weight.

## Source
projects/normativity/CLAIMS.md, entry `degradation.selection-lemma` (class lean-proved, status active, origin round 2026-12-03-in-fact-calibration; answers item 175).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.CalibratedDegradation.selection` in lean/Workspace/Deference/Contrib/CalibratedDegradation.lean.

## Notes
Filed by the round `2026-12-03-in-fact-calibration` (prompts/2026-12-03-in-fact-calibration, PROMPT.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 175 (ruling F2). Ordinary calibration is among the hypotheses and is assumed.
