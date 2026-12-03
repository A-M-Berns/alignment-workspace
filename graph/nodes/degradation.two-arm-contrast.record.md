---
id: degradation.two-arm-contrast.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.m1
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: degradation.two-arm-contrast
---
## Statement
The declaration Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.m1 is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `degradation.two-arm-contrast` (class lean-proved, status active, origin round 2026-12-03-in-fact-calibration; answers item 179).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.ReferenceMeasurement.TwoArm.m1` (theorem) in lean/Workspace/Deference/Contrib/ReferenceMeasurement.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] (M : TwoArm A I)

    (hmax : M.Maximises) (i : I) {u : ℕ → ℝ} (hu : M.T u) (hdiv : Diverges u) :
        LeO (psum fun k => u k * (M.w i * M.contrast i k - M.V k / M.ρ)) (psum u) 0
