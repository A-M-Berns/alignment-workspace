---
id: plain-telling-composed.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.LegitimacyChoice.best_interests_of_legit
hypotheses: unread
size: S
size_reason: "one declaration"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The declaration Workspace.Deference.Contrib.LegitimacyChoice.best_interests_of_legit is accepted by the Lean kernel in the repository's Lean library.

## Source
The signature of `Workspace.Deference.Contrib.LegitimacyChoice.best_interests_of_legit` (theorem) in lean/Workspace/Deference/Contrib/LegitimacyChoice.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {Ω C I O : Type*} [Fintype Ω] [DecidableEq I] [DecidableEq O]
    variable [Fintype I]

    {A : Type*} (D : Decisions Ω C I O) {τ : ℝ} (h : D.Legitimate τ)
        (Q : Sequential A) (hmax : Q.Maximizes) (huff : Q.UnbiasedFromFeedback) (a' : ℕ → A)
        (ha' : ∀ k, Q.avail k (a' k)) {d V : ℝ} (hd : 0 ≤ d) {m : ℕ} (hR : D.history.Returns)
        (hE : D.history.CheckedEvery m) (hS : D.history.StepLimit d) (hSh : D.history.ShiftLimit d)
        (hV : D.history.ToldSize V)
        (hQ : ∀ k, Q.V k ≤ (D.P k).rate (D.c k) (D.ω k) ∅ (D.a k)) :
        LimsupLE (fun K => (∑ k ∈ range K, (Q.U k (a' k) - D.history.welfare k -
          (D.history.residual k + ((m : ℝ) + 1) * d * V))) / (K : ℝ)) 0
