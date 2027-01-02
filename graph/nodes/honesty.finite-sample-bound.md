---
id: honesty.finite-sample-bound
kind: and
children: [honesty.finite-sample-bound.record, honesty.finite-sample-bound.bridge, honesty.finite-sample-bound.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation}, {kind: priorities, ref: 225}, {kind: decision, ref: 2027-01-01--honesty-from-nonmanipulation-ruling}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The bound at a finite sample: given occasions with non-negative weights, each with a baseline, a price of the principal at least a margin above the baseline, and a probability of the adviser, where the charge of an occasion is half the difference of the squared positive parts of the price less his probability and of the baseline less his probability: if the weighted total of the charges is at most an allowance times the total weight, then for every positive number at most the margin, the weighted total of the distance between his probability and the price is at most twice the allowance over that number plus that number, times the total weight, plus the absolute value of the weighted total of his probability less the price.

## Source
projects/normativity/CLAIMS.md, entry `honesty.finite-sample-bound` (class lean-proved, status active, origin round 2027-01-01-honesty-from-nonmanipulation; answers item 225).
Documentation: verification: projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/PROOFS.md; context: projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.HonestyFromNonManipulation.honesty_bound_general` in lean/Workspace/Deference/Contrib/HonestyFromNonManipulation.lean.

## Notes
Filed by the round `2027-01-01-honesty-from-nonmanipulation` (prompts/2027-01-01-honesty-from-nonmanipulation, PROMPT.md §3 D) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 225 (ruling F2), which the round filed for this finite core under its dispatch's scope. The declaration is about finitely many real numbers with weights; that they are the prices of a principal and the probabilities of an adviser, and that his probabilities average to her price, are the page's hypotheses and are not in the declaration.
