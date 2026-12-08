---
id: design.trust-preservation-decision-regret
kind: and
children: [design.trust-preservation-decision-regret.record, design.trust-preservation-decision-regret.bridge, design.trust-preservation-decision-regret.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-composition}, {kind: priorities, ref: 200}, {kind: decision, ref: 2026-12-07--legitimacy-of-the-process-rulings}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
Inheritance for decision problems on a judgment of fact, exact at both endpoints: given a grid size G at least one; reports that are indices k from 0 to G, read as k/G; outcomes true and false; two weightings of the pairs of a report and an outcome; a decision problem, a real payoff of an act and an outcome, over any set of acts; a selector, a function from reports to acts that at each grid report is a best response to the probability the report names; the regret of the selector's act at a report, against the selector's acts at the two certain reports; for each cell i below G, the regret of the cell bet priced at i/G and at (i+1)/G (the price when the outcome is false and the report exceeds i/G, one minus the price when the outcome is true and the report does not exceed i/G, zero otherwise); and for each cell two numbers that the differences of those two regrets' averages over the first and the second weighting do not exceed: the difference of the selector's regret's averages over the first and the second weighting is at most the sum over cells of the regret's cell weight times the combination of the two numbers by the cell's share, where the weight of a cell is the regret's decrease at outcome true plus its increase at outcome false across the cell and the share is the position of the cell's price between its two endpoints.

## Source
projects/normativity/CLAIMS.md, entry `design.trust-preservation-decision-regret` (class lean-proved, status active, origin round 2026-12-07-composition; answers item 200).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md; context: projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md.
The signature of `Workspace.Deference.Contrib.TrustPreservation.regret_inherit` in lean/Workspace/Deference/Contrib/TrustPreservation.lean.

## Notes
Filed by the second follow-up of the round `2026-12-07-composition` (prompts/2026-12-07-composition, PROMPT-followup-2.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 200 (ruling F2), which the result answers in part. It is part (a) of item 200 in the form the page now states it: both endpoint prices of each cell, and the regret of a decision problem under a selector that reads the report alone. The statement is about two finite weightings and no limit; that two samples of a run meet its hypotheses on the cell bets is not in the declaration, and neither is the reference deficiency. The declaration says nothing of a decision enacted by a rule that reads more than the report, of a decision on a state that is not one binary question, or of a report off the grid.
