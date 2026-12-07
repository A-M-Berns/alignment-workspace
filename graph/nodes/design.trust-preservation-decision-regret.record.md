---
id: design.trust-preservation-decision-regret.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.TrustPreservation.regret_inherit
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.trust-preservation-decision-regret
---
## Statement
The declaration Workspace.Deference.Contrib.TrustPreservation.regret_inherit is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.trust-preservation-decision-regret` (class lean-proved, status active, origin round 2026-12-07-composition; answers item 200).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md; context: projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md.
The signature of `Workspace.Deference.Contrib.TrustPreservation.regret_inherit` (theorem) in lean/Workspace/Deference/Contrib/TrustPreservation.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {G : ℕ} (hG : 0 < G) (A R : ℕ → Bool → ℝ) {u : α → Bool → ℝ}
        {sel : ℕ → α} (h : BestResp G u sel) {dlo dhi : ℕ → ℝ}
        (hlo : ∀ i < G,
          av G A (cellLoss i ((i : ℝ) / G)) - av G R (cellLoss i ((i : ℝ) / G)) ≤ dlo i)
        (hhi : ∀ i < G,
          av G A (cellLoss i (((i : ℝ) + 1) / G)) - av G R (cellLoss i (((i : ℝ) + 1) / G))
            ≤ dhi i) :
        av G A (regret G u sel) - av G R (regret G u sel)
          ≤ ∑ i ∈ range G, wt (regret G u sel) i *
              ((1 - sh G (regret G u sel) i) * dlo i + sh G (regret G u sel) i * dhi i)

with `α : Type*` a variable of the section.
