---
id: gate.no-coverage-surgery-bound.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.NoCoverageGeneral.surg_lower
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: gate.no-coverage-surgery-bound
---
## Statement
The declaration Workspace.Deference.Contrib.NoCoverageGeneral.surg_lower is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `gate.no-coverage-surgery-bound` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 196).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/NOCOVERAGE.md.
The signature of `Workspace.Deference.Contrib.NoCoverageGeneral.surg_lower` (theorem) in lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    (P : Protocol O A B) {κ ρ : Rec O A → A → O → ℝ} (hκ : IsKer κ)
        (hρ : IsKer ρ) {E : Rec O A → Prop} (hE : ∀ p x, E p → E (x :: p))
        {S : Rec O A → A → Prop} {q : ℝ}
        (hbad : ∀ p a, S p a → q ≤ ∑ o, ρ p a o * indE E ((a, o) :: p)) :
        ∀ n p b, q * hit P κ S n p b ≤ pr P (surg κ ρ S) E n p b

with, from the enclosing section, `variable {O A : Type*} [Fintype O]` and `variable [Fintype A] {B : Type*} [Fintype B]`.
