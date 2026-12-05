---
id: design.protected-judgments-in-fact.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.DesignTheorem.Design.conclusion4
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.protected-judgments-in-fact
---
## Statement
The declaration Workspace.Deference.Contrib.DesignTheorem.Design.conclusion4 is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.protected-judgments-in-fact` (class lean-proved, status active, origin round 2026-12-05-design-theorem; answers item 150).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.DesignTheorem.Design.conclusion4` (theorem) in lean/Workspace/Deference/Contrib/DesignTheorem.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {A J : Type*} [Fintype J] (D : Design A J)

    {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (h1 : D.B1)
        (h4σ : ∀ j, D.Balanced b fun k => D.Lhat j k (D.σ k))
        (h4c : D.Balanced b fun k => D.c k (D.a k)) {ξ ζ : J → ℝ} {αbar : ℝ}
        (hL2 : ∀ j, LimsupLE (D.avgHis b fun k => D.L j k - D.Lhat j k (D.a k)) (ξ j))
        (hL3 : ∀ j, LimsupLE (D.avgRef b fun k => D.Lhat j k (D.σ k) - D.L j k) (ζ j))
        (hα : LimsupLE (avg b fun k => min D.W (D.α k)) αbar) :
        LimsupLE
          (fun n => ∑ j, D.w j * max (D.avgHis b (D.L j) n - D.avgRef b (D.L j) n - ξ j - ζ j) 0)
          αbar
