---
id: gate.partial-coverage-bound.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.NoCoverageGeneral.cap_family
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: gate.partial-coverage-bound
---
## Statement
The declaration Workspace.Deference.Contrib.NoCoverageGeneral.cap_family is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `gate.partial-coverage-bound` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 196).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/NOCOVERAGE.md.
The signature of `Workspace.Deference.Contrib.NoCoverageGeneral.cap_family` (theorem) in lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {ι : Sort*} (P : Protocol O A B) (κ : ι → Rec O A → A → O → ℝ)
        (hκ : ∀ i, IsKer (κ i)) {E : Rec O A → Prop} {U : ι → Rec O A → ℝ}
        (hU : ∀ i p, indE E p ≤ U i p) {c : Rec O A → A → ℝ}
        (hc : ∀ i p a, stepRise (κ i) (U i) p a ≤ c p a) {Λ : ℝ} (hΛ : 0 ≤ Λ)
        (hg : Complies P c Λ) (i : ι) (n : ℕ) (b : B) : pr P (κ i) E n [] b ≤ U i [] + Λ

with, from the enclosing section, `variable {O A : Type*} [Fintype O]` and `variable [Fintype A] {B : Type*} [Fintype B]`.
