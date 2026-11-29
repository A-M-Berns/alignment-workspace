---
id: her-record-join.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.permitted_of_legit
hypotheses: unread
size: S
size_reason: "one declaration"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The declaration Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.permitted_of_legit is accepted by the Lean kernel in the repository's Lean library.

## Source
The signature of `Workspace.Deference.Contrib.LegitimacyAdmissible.Decision.permitted_of_legit` (theorem) in lean/Workspace/Deference/Contrib/LegitimacyAdmissible.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {Ω C I O : Type*} [Fintype Ω] [DecidableEq I] [DecidableEq O] {d : ℕ}
    variable (D : Decision Ω C I O d)

    {Γ : List (Case d)} {τ : ℝ} (hL : D.P.Legit 0 τ 0 D.c)
        (hna : ¬ D.P.asked D.c) (hω : 0 < D.P.μ D.ω) (hact : D.P.act D.c D.ω = D.P.act D.t D.ω)
        (hno : D.TellingUnderstates ∨ D.TellingOverstates)
        (hpt : Permitted Γ (D.caseUnder D.t)) (hph : Permitted Γ D.caseByHim) :
        Permitted Γ (D.caseUnder D.c)
