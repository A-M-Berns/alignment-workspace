---
id: gate.listed-event-cap.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.ExposureGate.World.cap_from
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: gate.listed-event-cap
---
## Statement
The declaration Workspace.Deference.Contrib.ExposureGate.World.cap_from is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `gate.listed-event-cap` (class lean-proved, status active, origin round 2026-12-04-cap-on-listed-event; answers item 180).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.ExposureGate.World.cap_from` (theorem) in lean/Workspace/Deference/Contrib/ExposureGate.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {O A M : Type*} [Fintype O] [Fintype M]
    variable (W : World O A M)
    variable [Fintype A] {B : Type*} [Fintype B]

    {β Λ : ℝ} (hβ : β < 1) (P : Protocol O A B) {C : Credible W β}
        (K : Charge W C) (μ : M) (hg : W.Complies P K.c Λ) (n : ℕ) (p : Rec O A) (b : B)
        (hT : p.length + n = W.T) (h0 : 0 < W.lik μ p) (hS : spent K.c p ≤ Λ) :
        W.prob P μ n p b ≤ W.expo μ n p + (Λ - spent K.c p) + (1 - β) / W.post μ p
