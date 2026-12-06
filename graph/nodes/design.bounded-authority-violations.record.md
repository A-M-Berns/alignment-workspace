---
id: design.bounded-authority-violations.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.DesignTheorem.Design.conclusion2
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.bounded-authority-violations
---
## Statement
The declaration Workspace.Deference.Contrib.DesignTheorem.Design.conclusion2 is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.bounded-authority-violations` (class lean-proved, status active, origin round 2026-12-05-design-theorem; answers item 150).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.DesignTheorem.Design.conclusion2` (theorem) in lean/Workspace/Deference/Contrib/DesignTheorem.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {A J : Type*} [Fintype J] (D : Design A J)

    {b : ℕ → ℝ} (hb : ∀ k, 0 ≤ b k) (h2 : D.B2) (h3 : D.B3)
        (h4 : D.Balanced b D.ε) {θ εbar : ℝ}
        (hL1 : LimsupLE (D.avgHis b fun k => D.g k (D.a k) - D.S k) θ)
        (hε : LimsupLE (avg b D.ε) εbar) :
        LimsupLE (fun n => avg b (fun k => (D.N k : ℝ)) n - (1 - D.η) * D.avgHis b D.τ n)
          ((1 - D.η) * (θ + εbar) / D.lam)
