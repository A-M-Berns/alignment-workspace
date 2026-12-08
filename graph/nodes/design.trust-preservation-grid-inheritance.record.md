---
id: design.trust-preservation-grid-inheritance.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.TrustPreservation.inherit
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.trust-preservation-grid-inheritance
---
## Statement
The declaration Workspace.Deference.Contrib.TrustPreservation.inherit is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.trust-preservation-grid-inheritance` (class lean-proved, status active, origin round 2026-12-07-composition; answers item 200).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md; context: projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md.
The signature of `Workspace.Deference.Contrib.TrustPreservation.inherit` (theorem) in lean/Workspace/Deference/Contrib/TrustPreservation.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {G : ℕ} (hG : 0 < G) {A R : ℕ → Bool → ℝ}
        (hA0 : ∀ k y, 0 ≤ A k y) (hA1 : av G A (fun _ _ => 1) = 1)
        (hR0 : ∀ k y, 0 ≤ R k y) (hR1 : av G R (fun _ _ => 1) = 1)
        {L : ℕ → Bool → ℝ} (h : ProperOn G L) (hL1 : L G true = 0) (hL0 : L 0 false = 0)
        {d : ℕ → ℝ}
        (hd : ∀ i < G, av G A (cellLoss i ((i : ℝ) / G)) - av G R (cellLoss i ((i : ℝ) / G)) ≤ d i) :
        av G A L - av G R L
          ≤ ∑ i ∈ range G, wt L i * d i + 2 * (∑ i ∈ range G, wt L i) / G
