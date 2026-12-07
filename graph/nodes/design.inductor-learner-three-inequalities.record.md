---
id: design.inductor-learner-three-inequalities.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.CalledOffLearner.Learner.T1
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.inductor-learner-three-inequalities
---
## Statement
The declaration Workspace.Deference.Contrib.CalledOffLearner.Learner.T1 is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.inductor-learner-three-inequalities` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 187).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md.
The signature of `Workspace.Deference.Contrib.CalledOffLearner.Learner.T1` (theorem) in lean/Workspace/Deference/Contrib/CalledOffLearner.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    (h1 : X.toWindow.toExplore.B1A) (h2 : X.toWindow.toExplore.B2)
        (h4 : ∀ i, X.toWindow.toExplore.Balance i)
        (hP : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.P n)
        (hA : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.sA n)
        (hR : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.sR n)
        {εbar αbar : ℝ} (hε : LimsupLE (savg X.P X.ε) εbar)
        (hα : LimsupLE (savg X.sA fun k => min X.toWindow.toExplore.W (X.α k)) αbar) :
        LimsupLE (fun n => savg X.P (fun k => (X.N k : ℝ)) n - savg X.P X.toWindow.toExplore.τ n)
            (εbar / X.lam) ∧
          (∀ a' : ℕ → A, (∀ k, X.toWindow.toExplore.Admissible k (a' k)) →
            LimsupLE (savg X.P fun k => X.toWindow.g k (a' k) - X.toWindow.toExplore.S k) εbar) ∧
          LimsupLE (fun n => ∑ j, ∑ s : Fin (H + 1), X.w (j, s) *
            max (savg X.sA (fun k => X.L j (k + s.val)) n -
              savg X.sR (fun k => X.L j (k + s.val)) n) 0) αbar
