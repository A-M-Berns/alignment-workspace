---
id: honesty.finite-sample-bound.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.HonestyFromNonManipulation.honesty_bound_general
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: honesty.finite-sample-bound
---
## Statement
The declaration Workspace.Deference.Contrib.HonestyFromNonManipulation.honesty_bound_general is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `honesty.finite-sample-bound` (class lean-proved, status active, origin round 2027-01-01-honesty-from-nonmanipulation; answers item 225).
Documentation: verification: projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/PROOFS.md; context: projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.HonestyFromNonManipulation.honesty_bound_general` (theorem) in lean/Workspace/Deference/Contrib/HonestyFromNonManipulation.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {ι : Type*} (s : Finset ι) (w r q X : ι → ℝ) {Δ σ α : ℝ}
        (hw : ∀ i ∈ s, 0 ≤ w i) (hdir : ∀ i ∈ s, Δ ≤ q i - r i) (hσ0 : 0 < σ) (hσ : σ ≤ Δ)
        (hα : ∑ i ∈ s, w i * charge (r i) (q i) (X i) ≤ α * ∑ i ∈ s, w i) :
        ∑ i ∈ s, w i * |X i - q i| ≤
          2 * (α / σ + σ / 2) * ∑ i ∈ s, w i + |∑ i ∈ s, w i * (X i - q i)|
