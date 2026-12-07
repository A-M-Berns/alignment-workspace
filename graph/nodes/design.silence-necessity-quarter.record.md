---
id: design.silence-necessity-quarter.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.T2
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.silence-necessity-quarter
---
## Statement
The declaration Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.T2 is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.silence-necessity-quarter` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 197).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md.
The signature of `Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.T2` (theorem) in lean/Workspace/Deference/Contrib/TwoInductor.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    (h : X.Hyp P DP) {sA sR : ℕ → Bool} {q : ℕ → ℚ}
        (hq : ∀ k, sR k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1)
        (hHalf : X.NoExploit (fun _ => 1 / 2) sA P DP) (hPub : X.NoExploit q sR P DP)
        (hpr : LimsupLE (savg sA fun k => (X.p P k - 1 / 2) * (X.zr k - 1 / 2)) 0)
        (hK : LimsupLE (savg sR fun k => ((q k : ℝ) - X.zr k) ^ 2) 0)
        (hA : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sA n)
        (hR : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sR n) :
        LimsupLE (savg sA fun k => (X.p P k - X.zr k) ^ 2 - 1 / 4) 0 ∧
        LimsupLE (savg sA fun k => 1 / 4 - (X.p P k - X.zr k) ^ 2) 0 ∧
        LimsupLE (savg sA fun k => (X.p P k - 1 / 2) ^ 2) 0 ∧
        LimsupLE (savg sR fun k => (X.p P k - X.zr k) ^ 2) 0 ∧
        LimsupLE (fun n => savg sA (fun k => (X.p P k - X.zr k) ^ 2) n -
          savg sR (fun k => (X.p P k - X.zr k) ^ 2) n - 1 / 4) 0 ∧
        LimsupLE (fun n => 1 / 4 - (savg sA (fun k => (X.p P k - X.zr k) ^ 2) n -
          savg sR (fun k => (X.p P k - X.zr k) ^ 2) n)) 0

with, from the enclosing section, `variable (X : Quest)`, `variable (P : History)` and `variable {X P} {DP : DeductiveProcess}`.
