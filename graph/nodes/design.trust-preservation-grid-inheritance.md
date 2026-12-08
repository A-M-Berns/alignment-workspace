---
id: design.trust-preservation-grid-inheritance
kind: and
children: [design.trust-preservation-grid-inheritance.record, design.trust-preservation-grid-inheritance.bridge, design.trust-preservation-grid-inheritance.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-composition}, {kind: priorities, ref: 200}, {kind: decision, ref: 2026-12-07--trust-preservation-and-expected-charge-rulings}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The inheritance inequality for judgments of fact, in finite form: given a grid size G at least one; reports that are indices k from 0 to G, read as k/G; outcomes true and false; a loss that is a real function of a report and an outcome and is proper on the grid (reporting i/G minimises, among grid reports, the expected loss under the probability i/G) and is zero at the report G with outcome true and at the report 0 with outcome false; two samples, each a non-negative weight on the pairs of a report and an outcome with total weight one; for each cell i below G, the regret of the cell bet priced at the grid point i/G (the price when the outcome is false and the report exceeds i/G, one minus the price when the outcome is true and the report does not exceed i/G, zero otherwise); and for each cell a number that the difference of that regret's averages over the first and the second sample does not exceed: the difference of the loss's averages over the first and the second sample is at most the sum over cells of the cell's weight times its number, plus twice the sum of the weights divided by G, where the weight of a cell is the loss's decrease at outcome true plus its increase at outcome false across the cell.

## Source
projects/normativity/CLAIMS.md, entry `design.trust-preservation-grid-inheritance` (class lean-proved, status active, origin round 2026-12-07-composition; answers item 200).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md; context: projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md.
The signature of `Workspace.Deference.Contrib.TrustPreservation.inherit` in lean/Workspace/Deference/Contrib/TrustPreservation.lean.

## Notes
Filed by the first follow-up of the round `2026-12-07-composition` (prompts/2026-12-07-composition, PROMPT-followup.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 200 (ruling F2), which the result answers in part: it is part (a) of that item, the deterministic core. The statement is about two finite weighted samples and no limit; that two samples of a run meet its hypothesis on the cell bets is the third inequality of the learner theorem for those losses, which is not in the declaration. The declaration says nothing of expectation under a prior, of a report off the grid, or of a judgment that is not a report on a binary question that resolves.
