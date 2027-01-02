---
id: design.leakage-worst-bet.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.LeakageHarm.dval_neg_iff
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.leakage-worst-bet
---
## Statement
The declaration Workspace.Deference.Contrib.LeakageHarm.dval_neg_iff is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.leakage-worst-bet` (class lean-proved, status active, origin round 2027-01-02-conduct-window-and-her-act; answers item 235).
Documentation: verification: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/LEAKAGE.md; context: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.LeakageHarm.dval_neg_iff` (theorem) in lean/Workspace/Deference/Contrib/LeakageHarm.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    (p Q X : ℝ) : (∃ t, dval p Q X t < 0) ↔ (Q - p) * (X - Q) < 0
