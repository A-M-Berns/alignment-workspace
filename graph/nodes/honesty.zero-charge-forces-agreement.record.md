---
id: honesty.zero-charge-forces-agreement.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.HonestyFromNonManipulation.honesty_of_zero_charge
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: honesty.zero-charge-forces-agreement
---
## Statement
The declaration Workspace.Deference.Contrib.HonestyFromNonManipulation.honesty_of_zero_charge is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `honesty.zero-charge-forces-agreement` (class lean-proved, status active, origin round 2027-01-01-honesty-from-nonmanipulation; answers item 225).
Documentation: verification: projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/PROOFS.md; context: projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.HonestyFromNonManipulation.honesty_of_zero_charge` (theorem) in lean/Workspace/Deference/Contrib/HonestyFromNonManipulation.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {ι : Type*} (s : Finset ι) (w X : ι → ℝ) {a b : ℝ}
        (hab : a < b) (hw : ∀ i ∈ s, 0 ≤ w i)
        (hmean : ∑ i ∈ s, w i * X i = b * ∑ i ∈ s, w i)
        (hzero : ∑ i ∈ s, w i * charge a b (X i) = 0) :
        ∀ i ∈ s, 0 < w i → X i = b
