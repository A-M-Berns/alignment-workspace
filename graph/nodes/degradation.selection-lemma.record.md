---
id: degradation.selection-lemma.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.CalibratedDegradation.selection
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: degradation.selection-lemma
---
## Statement
The declaration Workspace.Deference.Contrib.CalibratedDegradation.selection is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `degradation.selection-lemma` (class lean-proved, status active, origin round 2026-12-03-in-fact-calibration; answers item 175).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.CalibratedDegradation.selection` (theorem) in lean/Workspace/Deference/Contrib/CalibratedDegradation.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {A : Type*} [Fintype A] [DecidableEq A]
    variable {T : (ℕ → ℝ) → Prop} {act : ℕ → A} {π : A → ℕ → ℝ} {Y : ℕ → ℝ}

    (hT : Tests T) (hπ : ActPrices T act π) (P : Priced T act π Y)
        {u : ℕ → ℝ} (hu : T u) (hdiv : Diverges u) :
        SmallO (psum fun k => u k * (P.f (act k) k - Y k)) (psum u)
