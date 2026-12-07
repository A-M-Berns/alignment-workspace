---
id: design.principal-inductor-no-worse-than-published.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.P1
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.principal-inductor-no-worse-than-published
---
## Statement
The declaration Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.P1 is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.principal-inductor-no-worse-than-published` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 197).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md.
The signature of `Workspace.Deference.Contrib.TwoInductor.Quest.Hyp.P1` (theorem) in lean/Workspace/Deference/Contrib/TwoInductor.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    (h : X.Hyp P DP) {q : ℕ → ℚ} {s : ℕ → Bool}
        (hq : ∀ k, s k = true → 0 ≤ (q k : ℝ) ∧ (q k : ℝ) ≤ 1) (hne : X.NoExploit q s P DP)
        (hdiv : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt s n) :
        LimsupLE (savg s fun k =>
          (X.p P k - X.zr k) ^ 2 - ((q k : ℝ) - X.zr k) ^ 2 + ((q k : ℝ) - X.p P k) ^ 2) 0

with, from the enclosing section, `variable (X : Quest)`, `variable (P : History)` and `variable {X P} {DP : DeductiveProcess}`.
