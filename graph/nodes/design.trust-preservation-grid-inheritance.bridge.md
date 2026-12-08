---
id: design.trust-preservation-grid-inheritance.bridge
kind: leaf
leaf_kind: bridge
attribution: formalizer-stated
size: S
size_reason: "one signature against the page's reading"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The declaration `Workspace.Deference.Contrib.TrustPreservation.inherit` formalizes the claim as the round's page on trust preservation reads it: the inheritance inequality for judgments of fact, in finite form: given a grid size G at least one; reports that are indices k from 0 to G, read as k/G; outcomes true and false; a loss that is a real function of a report and an outcome and is proper on the grid (reporting i/G minimises, among grid reports, the expected loss under the probability i/G) and is zero at the report G with outcome true and at the report 0 with outcome false; two samples, each a non-negative weight on the pairs of a report and an outcome with total weight one; for each cell i below G, the regret of the cell bet priced at the grid point i/G (the price when the outcome is false and the report exceeds i/G, one minus the price when the outcome is true and the report does not exceed i/G, zero otherwise); and for each cell a number that the difference of that regret's averages over the first and the second sample does not exceed: the difference of the loss's averages over the first and the second sample is at most the sum over cells of the cell's weight times its number, plus twice the sum of the weights divided by G, where the weight of a cell is the loss's decrease at outcome true plus its increase at outcome false across the cell.

## Source
projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md, §2 (Lemmas T1 and T2, Proposition T3) and §6; the signature of `Workspace.Deference.Contrib.TrustPreservation.inherit` in lean/Workspace/Deference/Contrib/TrustPreservation.lean.
