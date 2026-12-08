---
id: design.trust-preservation-decision-regret.bridge
kind: leaf
leaf_kind: bridge
attribution: formalizer-stated
size: S
size_reason: "one signature against the page's reading"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The declaration `Workspace.Deference.Contrib.TrustPreservation.regret_inherit` formalizes the claim as the round's page reads it: inheritance for decision problems on a judgment of fact, exact at both endpoints: given a grid size G at least one; reports that are indices k from 0 to G, read as k/G; outcomes true and false; two weightings of the pairs of a report and an outcome; a decision problem, a real payoff of an act and an outcome, over any set of acts; a selector, a function from reports to acts that at each grid report is a best response to the probability the report names; the regret of the selector's act at a report, against the selector's acts at the two certain reports; for each cell i below G, the regret of the cell bet priced at i/G and at (i+1)/G (the price when the outcome is false and the report exceeds i/G, one minus the price when the outcome is true and the report does not exceed i/G, zero otherwise); and for each cell two numbers that the differences of those two regrets' averages over the first and the second weighting do not exceed: the difference of the selector's regret's averages over the first and the second weighting is at most the sum over cells of the regret's cell weight times the combination of the two numbers by the cell's share, where the weight of a cell is the regret's decrease at outcome true plus its increase at outcome false across the cell and the share is the position of the cell's price between its two endpoints.

## Source
projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md, §2 (Lemma T2, Corollary T1′, Proposition T3) and §6; the signature of `Workspace.Deference.Contrib.TrustPreservation.regret_inherit` in lean/Workspace/Deference/Contrib/TrustPreservation.lean.
