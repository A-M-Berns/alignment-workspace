---
id: called-off-bet.price-weighted-unbiased.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.WeightedBet.weighted_unbiased
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: called-off-bet.price-weighted-unbiased
---
## Statement
The declaration Workspace.Deference.Contrib.WeightedBet.weighted_unbiased is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `called-off-bet.price-weighted-unbiased` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 103).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md.
The signature of `Workspace.Deference.Contrib.WeightedBet.weighted_unbiased` (theorem) in lean/Workspace/Deference/Contrib/WeightedBet.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    (h : T.Hyp P DP) (hW : ∀ k, (W k).rank ≤ T.d k)
        (hw : ∀ k, 0 ≤ (W k).denote P ∧ (W k).denote P ≤ 1)
        (hne : ∀ up, WNoExploit T W hW P DP up)
        {Y : ℕ → ℝ} (hY : ∀ k, T.r k = true → 0 ≤ Y k ∧ Y k ≤ 1) (hreads : T.Reads Y)
        (hmesh : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, 1 / (T.mesh k : ℝ) ≤ γ)
        (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ M (wmass T P W) n) :
        LimsupLE (avg (wmass T P W) (fun k => Y k - T.forecast P k)) 0 ∧
          LimsupLE (avg (wmass T P W) (fun k => T.forecast P k - Y k)) 0

with, from the enclosing section, `variable {T : TBet} {P : History} {DP : DeductiveProcess} {W : ℕ → EF}`.
