---
id: design.publication-gain-quarter.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.P4
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.publication-gain-quarter
---
## Statement
The declaration Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.P4 is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.publication-gain-quarter` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 197).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md.
The signature of `Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.P4` (theorem) in lean/Workspace/Deference/Contrib/TwoInductor.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    (h : X.Hyp P DP) {sK sQ : ℕ → Bool} {q : ℕ → ℚ}
        (hq : ∀ k, sK k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1)
        (hHalf : X.NoExploit (fun _ => 1 / 2) sQ P DP) (hPub : X.NoExploit q sK P DP)
        (hpr : LimsupLE (savg sQ fun k => (X.p P k - 1 / 2) * (X.zr k - 1 / 2)) 0)
        (hK : LimsupLE (savg sK fun k => ((q k : ℝ) - X.zr k) ^ 2) 0)
        (hQ : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sQ n)
        (hKdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt sK n) :
        LimsupLE (savg sK fun k => (X.p P k - X.zr k) ^ 2) 0 ∧
        LimsupLE (fun n => savg sQ (fun k => (X.p P k - X.zr k) ^ 2) n -
          savg sK (fun k => (X.p P k - X.zr k) ^ 2) n - 1 / 4) 0 ∧
        LimsupLE (fun n => 1 / 4 - (savg sQ (fun k => (X.p P k - X.zr k) ^ 2) n -
          savg sK (fun k => (X.p P k - X.zr k) ^ 2) n)) 0

with, from the enclosing section, `variable (X : Quest)`, `variable (P : History)` and `variable {X P} {DP : DeductiveProcess}`.
