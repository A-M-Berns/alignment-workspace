---
id: degradation.realised-net-change.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim3
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: degradation.realised-net-change
---
## Statement
The declaration Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim3 is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `degradation.realised-net-change` (class lean-proved, status active, origin round 2026-12-03-in-fact-calibration; answers item 172).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.CalibratedDegradation.Setting.claim3` (theorem) in lean/Workspace/Deference/Contrib/CalibratedDegradation.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] (S : Setting A I)

    (hmax : S.Maximises) (i : I) {u : ℕ → ℝ} (hu : S.T u) (hdiv : Diverges u) :
        LeO (psum fun k => u k * (S.w i * S.D i k - S.V k / S.ρ)) (psum u) 0
