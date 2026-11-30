---
id: her-record-new-kind.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.LegitimacyRecord.new_kind_permits
hypotheses: unread
size: S
size_reason: "one declaration"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The declaration Workspace.Deference.Contrib.LegitimacyRecord.new_kind_permits is accepted by the Lean kernel in the repository's Lean library.

## Source
The signature of `Workspace.Deference.Contrib.LegitimacyRecord.new_kind_permits` (theorem) in lean/Workspace/Deference/Contrib/LegitimacyRecord.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {d : ℕ}

    {Γ : List (Case d)} (hΓr : Rationalizable Γ) {W L : List (Form d)}
        {w : Form d} (hw : w ∈ W) (hL : ∀ l ∈ L, kind l ≠ kind w)
        (hΓ : ∀ c ∈ Γ, ∀ l ∈ c.losers, kind l ≠ kind w) : Permitted Γ ⟨W, L⟩
