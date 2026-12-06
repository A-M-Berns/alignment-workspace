---
id: design.protected-judgments-on-sampled-stretches.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.DesignExploration.Explore.conclusion4
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.protected-judgments-on-sampled-stretches
---
## Statement
The declaration Workspace.Deference.Contrib.DesignExploration.Explore.conclusion4 is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.protected-judgments-on-sampled-stretches` (class lean-proved, status active, origin round 2026-12-05-design-theorem; answers item 150).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.DesignExploration.Explore.conclusion4` (theorem) in lean/Workspace/Deference/Contrib/DesignExploration.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {A I : Type*} [Fintype I] (X : Explore A I)

    (h1 : X.B1A) (h4 : ∀ i, X.Balance i) {ξ ζ : I → ℝ} {αbar : ℝ}
        (hL2 : ∀ i, LimsupLE (savg X.sA fun k => X.ℓ i k - X.fhat i k (X.a k)) (ξ i))
        (hL3 : ∀ i, LimsupLE (savg X.sR fun k => X.fhat i k (X.σ k) - X.ℓ i k) (ζ i))
        (hα : LimsupLE (savg X.sA fun k => min X.W (X.α k)) αbar) :
        LimsupLE
          (fun n => ∑ i, X.w i * max (savg X.sA (X.ℓ i) n - savg X.sR (X.ℓ i) n - ξ i - ζ i) 0)
          αbar
