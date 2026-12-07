---
id: gate.no-coverage-forces-reference.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.CertifiedGate.NoCoverage.forces_reference
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: gate.no-coverage-forces-reference
---
## Statement
The declaration Workspace.Deference.Contrib.CertifiedGate.NoCoverage.forces_reference is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `gate.no-coverage-forces-reference` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 196).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md.
The signature of `Workspace.Deference.Contrib.CertifiedGate.NoCoverage.forces_reference` (theorem) in lean/Workspace/Deference/Contrib/CertifiedGate.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    (d : Rec Bool Bool → Bool) (n : ℕ) (h : Rec Bool Bool) (b β : ℝ)
        (hbq : b < q) (hβ : β ≤ b)
        (hb : ∀ e, (Signal.world (env q r hq0 hq1 hr0 hr1 e)).prob (det d) () (n + 1) h () ≤ β) :
        d h = (Signal.world (env q r hq0 hq1 hr0 hr1 true)).ref h

with, from the enclosing section, `variable (q r : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)`.
