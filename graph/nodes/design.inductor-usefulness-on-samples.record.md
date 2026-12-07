---
id: design.inductor-usefulness-on-samples.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.InductorUseful.Explorer.useful
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.inductor-usefulness-on-samples
---
## Statement
The declaration Workspace.Deference.Contrib.InductorUseful.Explorer.useful is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.inductor-usefulness-on-samples` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 189).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md.
The signature of `Workspace.Deference.Contrib.InductorUseful.Explorer.useful` (theorem) in lean/Workspace/Deference/Contrib/InductorUseful.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    (x : A) (hadm : ∀ k, X.O k = true → X.adm k x) (h2 : X.B2u)
        (hbal : X.Balance x)
        (hE : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt (X.Ex x) n)
        (hO : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.O n)
        {εbar ρbar : ℝ} (hε : LimsupLE (savg X.O X.ε) εbar) (hρ : LimsupLE X.rho ρbar) :
        LimsupLE (fun n => savg (X.Ex x) X.S n - savg X.P X.S n) (εbar + ρbar * X.c0)

with, from the enclosing section, `variable {A : Type*} [Fintype A] [DecidableEq A] (X : Explorer A)`.
