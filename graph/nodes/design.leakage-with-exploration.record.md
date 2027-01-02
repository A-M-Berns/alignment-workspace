---
id: design.leakage-with-exploration.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.LeakageHarm.leakage_explore
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.leakage-with-exploration
---
## Statement
The declaration Workspace.Deference.Contrib.LeakageHarm.leakage_explore is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.leakage-with-exploration` (class lean-proved, status active, origin round 2027-01-02-conduct-window-and-her-act; answers item 235).
Documentation: verification: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/LEAKAGE.md; context: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.LeakageHarm.leakage_explore` (theorem) in lean/Workspace/Deference/Contrib/LeakageHarm.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    (x : ℕ → Bool) (p Q X τ : ℕ → ℝ) {g : ℝ} (hg : 0 < g)
        (hQ : ∀ k, 0 ≤ Q k ∧ Q k ≤ 1) (hX : ∀ k, 0 ≤ X k ∧ X k ≤ 1)
        (hd : ∀ k, p k ≠ Q k → g ≤ |Q k - p k|) (hτ : ∀ k, 0 ≤ τ k)
        (hguard : ∀ k, x k = false → leak (Q k - p k) (X k - Q k) ≤ τ k) (n : ℕ) :
        ∑ k ∈ Finset.range n, lk (p k) (Q k) (X k) ≤
          2 * cnt x n + ∑ k ∈ Finset.range n, 2 * τ k / g
