---
id: gate.no-coverage-forces-reference
kind: and
children: [gate.no-coverage-forces-reference.record, gate.no-coverage-forces-reference.bridge, gate.no-coverage-forces-reference.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}, {kind: priorities, ref: 196}, {kind: decision, ref: 2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
A first, instance-level form of the necessity of coverage for a bound on a listed event: take two environments on the acts "reference" and "other", each with one model, in both of which the reference act is followed by a signal with the same probability and never brings the event about, and in which the other act brings the event about with probability q in the first environment and never in the second. For an arbitrary deterministic rule from executed records to acts, an executed record h, and numbers beta at most b and b below q: if under the rule the probability that the event has occurred a given positive number of decisions after h, starting from h, is at most beta in both environments, then the rule executes the reference act at h.

## Source
projects/normativity/CLAIMS.md, entry `gate.no-coverage-forces-reference` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 196).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md.
The signature of `Workspace.Deference.Contrib.CertifiedGate.NoCoverage.forces_reference` in lean/Workspace/Deference/Contrib/CertifiedGate.lean.

## Notes
Filed by the third follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup-3.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 196 (ruling F2), which the result answers in part. It is one explicit pair of environments on a two-act type, for a rule that reads the executed record and no market; the bound is on the probability from the record h; the bad environment is not constructed from an arbitrary record meeting the hypotheses of the design theorem for a learner. The general statement N4 of the representation is a target and is not proved.
