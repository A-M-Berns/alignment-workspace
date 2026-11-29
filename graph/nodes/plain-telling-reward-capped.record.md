---
id: plain-telling-reward-capped.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.LegitimacyReward.History.best_interests_capped
hypotheses: unread
size: S
size_reason: "one declaration"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The declaration Workspace.Deference.Contrib.LegitimacyReward.History.best_interests_capped is accepted by the Lean kernel in the repository's Lean library.

## Source
The signature of `Workspace.Deference.Contrib.LegitimacyReward.History.best_interests_capped` (theorem) in lean/Workspace/Deference/Contrib/LegitimacyReward.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {I : Type*} [Fintype I] (H : History I)

    {A : Type*} (Q : Sequential A) (hmax : Q.Maximizes)
        (huff : Q.UnbiasedFromFeedback) (a' : ℕ → A) (ha' : ∀ k, Q.avail k (a' k)) {d V : ℝ}
        (hd : 0 ≤ d) {m : ℕ} (hR : H.Returns) (hE : H.CheckedEvery m) (hS : H.StepLimit d)
        (hV : H.ToldSize V) (hQ : ∀ k, Q.V k ≤ H.capped k) :
        LimsupLE (fun K => (∑ k ∈ range K, (Q.U k (a' k) - H.welfare k - m * d * V)) / (K : ℝ)) 0
