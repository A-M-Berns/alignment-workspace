---
id: degradation.bounded-by-pay-advantage.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.EstimateDegradation.Menu.theorem1
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: degradation.bounded-by-pay-advantage
---
## Statement
The declaration Workspace.Deference.Contrib.EstimateDegradation.Menu.theorem1 is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `degradation.bounded-by-pay-advantage` (class lean-proved, status active, origin round 2026-12-02-degrading-her-estimates; answers item 168).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.EstimateDegradation.Menu.theorem1` (theorem) in lean/Workspace/Deference/Contrib/EstimateDegradation.lean, verbatim, binders included, after the section variables in scope (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    variable {A I : Type*} [Fintype I] (M : Menu A I)

    {a b : A} (ha : M.Maximises a) (hb : M.Honest b) :
        M.V b ≤ M.V a ∧ M.W a ≤ (M.V a - M.V b) / M.ρ ∧ (M.V a - M.V b) / M.ρ ≤ 1 / M.ρ
