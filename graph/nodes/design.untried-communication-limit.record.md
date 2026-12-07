---
id: design.untried-communication-limit.record
kind: leaf
leaf_kind: record
statement_of_record: Workspace.Deference.Contrib.InductorUseful.Limit.never_tried
hypotheses: unread
size: S
size_reason: "one declaration against the registry"
version: 1
author: "@claude-fable-5-2"
registry_id: design.untried-communication-limit
---
## Statement
The declaration Workspace.Deference.Contrib.InductorUseful.Limit.never_tried is accepted by the Lean kernel in the repository's Lean library.

## Source
projects/normativity/CLAIMS.md, entry `design.untried-communication-limit` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 189).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md.
The signature of `Workspace.Deference.Contrib.InductorUseful.Limit.never_tried` (theorem) in lean/Workspace/Deference/Contrib/InductorUseful.lean, verbatim, binders included (ruling F1, 2026-10-23: the hypotheses are unread, and this text is what a reader files them from):

    com .other ≠ com .ref ∧ com .own = com .ref ∧
          (∀ k, ¬ learner.toWindow.toExplore.Admissible k .other) ∧
          (∀ k, learner.a k ≠ .other) ∧
          (∀ k, learner.V k = (out (run k)).1 ∧ learner.L () k = (out (run k)).2) ∧
          (∀ k, run k ≠ .other) ∧
          (∀ x, x ≠ Slot.other → (out x).1 < (out .other).1 ∧ (out .other).2 < (out x).2)

The declaration has no binders.
