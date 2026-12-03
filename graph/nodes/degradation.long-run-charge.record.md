---
id: degradation.long-run-charge.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.EstimateDegradation.Sequence.theorem2
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: degradation.long-run-charge
---
## Statement
The declaration Workspace.Deference.Contrib.EstimateDegradation.Sequence.theorem2 is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `degradation.long-run-charge` (class lean-proved, status active, origin round 2026-12-02-degrading-her-estimates; answers item 169).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.EstimateDegradation.Sequence.theorem2` (theorem) in lean/Workspace/Deference/Contrib/EstimateDegradation.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {A : Type*} (Q : Sequence A)

    (hmax : Q.Maximises) {γ : ℝ} (hfb : Q.FeedbackWithin γ) :
        LimsupLE Q.charge (1 + γ)
