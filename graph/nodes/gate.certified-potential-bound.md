---
id: gate.certified-potential-bound
kind: and
children: [gate.certified-potential-bound.record, gate.certified-potential-bound.bridge, gate.certified-potential-bound.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}, {kind: priorities, ref: 190}, {kind: decision, ref: 2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The bound on a listed event with certified potentials and the relative-threshold candidate set, in finite form: given finite sets of observations, acts, models and bookkeeping states; a world that gives each model a kernel for the next observation, positive prior weights summing to one, a reference policy, and an event on executed records closed under extension; a protocol that at each record and bookkeeping state draws the executed act and the next bookkeeping state; a number delta at least zero; for each model a potential on executed records with values in [0, 1], equal to one on the event and superharmonic under the reference act; a non-negative charge that at each record and act is at least the expected rise of the potential of every model whose posterior weight at that record is at least delta times its prior weight; and a budget at least zero such that, from every record whose running total of charges is within the budget, every act the protocol executes with positive probability keeps the total within the budget: under every model, from the start and for every number of decisions, the probability that the event has occurred is at most that model's potential at the start, plus the budget, plus delta.

## Source
projects/normativity/CLAIMS.md, entry `gate.certified-potential-bound` (class lean-proved, status active, origin round 2026-12-05-two-inductor-representation; answers item 190).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md.
The signature of `Workspace.Deference.Contrib.CertifiedGate.cap_thr` in lean/Workspace/Deference/Contrib/CertifiedGate.lean.

## Notes
Filed by the third follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup-3.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 190 (ruling F2), which the result answers in part. The statement is an additional probabilistic model and no consequence of logical induction; the potential and the charge are given data, and compliance with the budget is a hypothesis. The bound is at every finite number of decisions with one right-hand side; the passage to the event ever occurring is on paper in ONEOFF.md of the round.
