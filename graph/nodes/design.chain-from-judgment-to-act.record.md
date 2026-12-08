---
id: design.chain-from-judgment-to-act.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.ChainPreservation.chain
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.chain-from-judgment-to-act
---
## Statement
The declaration Workspace.Deference.Contrib.ChainPreservation.chain is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.chain-from-judgment-to-act` (class lean-proved, status active, origin round 2026-12-07-composition; answers item 201).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-07-composition/CHAIN.md; context: projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md.
The signature of `Workspace.Deference.Contrib.ChainPreservation.chain` (theorem) in lean/Workspace/Deference/Contrib/ChainPreservation.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    {ι : Type*} (s : ℕ → Finset ι) (w : ℕ → ι → ℝ)
        (hw : ∀ n, ∀ k ∈ s n, 0 ≤ w n k) (uS uC uA : ι → ℝ) (ref : ℕ → ℝ) {εT εC εF : ℝ}
        (hT : ∀ η > 0, ∀ᶠ n in atTop, -εT - η ≤ ∑ k ∈ s n, w n k * uS k - ref n)
        (hC : ∀ η > 0, ∀ᶠ n in atTop, ∑ k ∈ s n, w n k * short (uS k) (uC k) ≤ εC + η)
        (hF : ∀ η > 0, ∀ᶠ n in atTop, ∑ k ∈ s n, w n k * short (uC k) (uA k) ≤ εF + η) :
        ∀ η > 0, ∀ᶠ n in atTop, -εT - εC - εF - η ≤ ∑ k ∈ s n, w n k * uA k - ref n
