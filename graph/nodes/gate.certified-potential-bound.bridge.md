---
id: gate.certified-potential-bound.bridge
kind: leaf
leaf_kind: bridge
attribution: formalizer-stated
size: S
size_reason: "one signature against the page's reading"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The declaration `Workspace.Deference.Contrib.CertifiedGate.cap_thr` formalizes the claim as the representation reads it: the bound on a listed event with certified potentials and the relative-threshold candidate set, in finite form: given finite sets of observations, acts, models and bookkeeping states; a world that gives each model a kernel for the next observation, positive prior weights summing to one, a reference policy, and an event on executed records closed under extension; a protocol that at each record and bookkeeping state draws the executed act and the next bookkeeping state; a number delta at least zero; for each model a potential on executed records with values in [0, 1], equal to one on the event and superharmonic under the reference act; a non-negative charge that at each record and act is at least the expected rise of the potential of every model whose posterior weight at that record is at least delta times its prior weight; and a budget at least zero such that, from every record whose running total of charges is within the budget, every act the protocol executes with positive probability keeps the total within the budget: under every model, from the start and for every number of decisions, the probability that the event has occurred is at most that model's potential at the start, plus the budget, plus delta.

## Source
projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md, §5 (T3′); the signature of `Workspace.Deference.Contrib.CertifiedGate.cap_thr` in lean/Workspace/Deference/Contrib/CertifiedGate.lean.
