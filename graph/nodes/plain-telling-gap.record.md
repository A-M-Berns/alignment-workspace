---
id: plain-telling-gap.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.LegitimacyPlainTelling.gap
hypotheses: unread
size: S
size_reason: "one declaration"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The declaration Workspace.Deference.Contrib.LegitimacyPlainTelling.gap is accepted by the Lean kernel in the repository's Lean library.

## Source
The signature of `Workspace.Deference.Contrib.LegitimacyPlainTelling.gap` (theorem) in lean/Workspace/Deference/Contrib/LegitimacyPlainTelling.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {Ω C I V O : Type*} [Fintype Ω] [DecidableEq I] [DecidableEq O]

    (P : Problem Ω C I ℝ Bool) (hopts : P.opts = {true, false}) (hdec : P.declined = ∅)
        {lam s : ℝ} (hl : 0 ≤ lam) (hs : 0 ≤ s) {c t : C} {ω : Ω} (d₀ : ℝ) (w : I → ℝ)
        (hev : P.eval t ω = P.eval c ω)
        (hAff : ∀ v : I → ℝ,
          P.eval c ω v true - P.eval c ω v false = d₀ + ∑ i ∈ P.matters, w i * v i)
        (hB : ∀ i ∈ P.matters, P.BetweenViews 0 c t ω i)
        (hr : P.Regrets (s + lam) c ω) (hnr : ¬ P.Regrets s t ω) :
        P.Short lam c ω ∨ P.Short lam t ω ∨
          |P.rate c ω ∅ true - P.rate c ω ∅ false| ≤ lam ∨ P.Offsetting w t ω
