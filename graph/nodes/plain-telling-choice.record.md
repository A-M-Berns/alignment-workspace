---
id: plain-telling-choice.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.LegitimacyChoice.legit_choice_near_telling
hypotheses: unread
size: S
size_reason: "one declaration"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The declaration Workspace.Deference.Contrib.LegitimacyChoice.legit_choice_near_telling is accepted by the Lean kernel in the repository's Lean library.

## Source
The signature of `Workspace.Deference.Contrib.LegitimacyChoice.legit_choice_near_telling` (theorem) in lean/Workspace/Deference/Contrib/LegitimacyChoice.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {Ω C I O : Type*} [Fintype Ω] [DecidableEq I] [DecidableEq O]

    (P : Problem Ω C I ℝ O) (hdec : P.declined = ∅) {τ r : ℝ}
        {c t : C} (hL : P.Legit 0 τ 0 c) (hna : ¬ P.asked c) (ht : t ∈ P.tells) {ω : Ω}
        (hω : 0 < P.μ ω) (hE : P.eval t ω = P.eval c ω) (d₀ : O → ℝ) (w : O → I → ℝ)
        (hAff : ∀ a ∈ P.opts, ∀ v : I → ℝ, P.eval c ω v a = d₀ a + ∑ i ∈ P.matters, w a i * v i)
        (hres : ∀ a ∈ P.opts, P.residual (w a) t ω ≤ r) :
        P.rateAs c t ω (P.act t ω) - (2 * r + τ) ≤ P.rateAs c t ω (P.act c ω)
