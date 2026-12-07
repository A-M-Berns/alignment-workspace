---
id: called-off-bet.menu-unbiased-in-unit-interval.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.CalledOffLearner.menu_unbiased
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: called-off-bet.menu-unbiased-in-unit-interval
---
## Statement
The declaration Workspace.Deference.Contrib.CalledOffLearner.menu_unbiased is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `called-off-bet.menu-unbiased-in-unit-interval` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 187).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md.
The signature of `Workspace.Deference.Contrib.CalledOffLearner.menu_unbiased` (theorem) in lean/Workspace/Deference/Contrib/CalledOffLearner.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {A : Type*} [Fintype A] [DecidableEq A] (Tm : A → TBet) {P : History}
        {DP : DeductiveProcess} {s : ℕ → Bool} {a : ℕ → A}
        (hr : ∀ c k, (Tm c).r k = true ↔ (s k = true ∧ a k = c))
        (hyp : ∀ c, (Tm c).Hyp P DP)
        (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n)
        (hne : ∀ c (up : Bool) j, j < (Tm c).lag + 1 → ∀ ε : ℚ, 0 < ε → ε ≤ 1 / 6 →
          ¬ (((Tm c).acct up j).trader ε).Exploits P DP)
        (Y : ℕ → ℝ) (hY : ∀ k, s k = true → 0 ≤ Y k ∧ Y k ≤ 1) (hreads : ∀ c, (Tm c).Reads Y)
        (hmesh : ∀ γ > 0, ∃ K : ℕ, ∀ k ≥ K, ∀ c, 1 / ((Tm c).mesh k : ℝ) ≤ γ) :
        LimsupLE (savg s (fun k => Y k - (Tm (a k)).forecast P k)) 0 ∧
          LimsupLE (savg s (fun k => (Tm (a k)).forecast P k - Y k)) 0
