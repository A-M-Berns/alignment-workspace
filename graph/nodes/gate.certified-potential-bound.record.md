---
id: gate.certified-potential-bound.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.CertifiedGate.cap_thr
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: gate.certified-potential-bound
---
## Statement
The declaration Workspace.Deference.Contrib.CertifiedGate.cap_thr is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `gate.certified-potential-bound` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 190).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md.
The signature of `Workspace.Deference.Contrib.CertifiedGate.cap_thr` (theorem) in lean/Workspace/Deference/Contrib/CertifiedGate.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    (W : World O A M) (P : Protocol O A B) {δ : ℝ} (hδ : 0 ≤ δ)
        (K : Potential W) (c : Charge W K (thr W δ)) (μ : M) {Λ : ℝ} (hΛ : 0 ≤ Λ)
        (hg : Complies P c.c Λ) (n : ℕ) (b : B) :
        W.prob P μ n [] b ≤ K.U μ [] + Λ + δ
