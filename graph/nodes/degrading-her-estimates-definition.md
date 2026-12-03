---
id: degrading-her-estimates-definition
kind: leaf
leaf_kind: assumption
attribution: author-stated
supersedes: plain-telling-statement
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates}, {kind: decision, ref: 2026-12-02--non-manipulation-as-not-degrading-her-estimates}, {kind: decision, ref: 2026-12-02--degrading-her-estimates-recorded}, {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration}, {kind: decision, ref: 2026-12-03--in-fact-as-no-identifiable-error}, {kind: decision, ref: 2026-12-03--in-fact-calibration-recorded}, {kind: decision, ref: 2026-12-03--any-reference-policy}, {kind: decision, ref: 2026-12-03--reference-measurement-recorded}]
author: "@claude-fable-5-2"
size: M
size_reason: "one statement page and the definition in two Lean files"
version: 3
---
## Statement
An adviser manipulates her, in the sense the legitimacy line defends against, exactly when he degrades her estimates: for some listed quantity, his forecast of the change in her loss against the outcome, between the reference act, the act his declared reference policy names at that decision, and his act, is positive. The quantities are her squared error on each fact her decision turns on against the fact's outcome, her squared error on what each option is worth to her against its realised worth, the realised worth of what she chooses, and what her choice costs her by her own ratings.

## Source
projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md, §§2 and 3, the governing statement of the quantities, and §9, the reference policy; `Workspace.Deference.Contrib.CalibratedDegradation.LossChange.lossChange` and `Workspace.Deference.Contrib.CalibratedDegradation.LossChange.degrades_iff` in lean/Workspace/Deference/Contrib/CalibratedDegradation.lean; projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md, §5, for the relation to the target; `Workspace.Deference.Contrib.EstimateDegradation.Menu.Degrades` in lean/Workspace/Deference/Contrib/EstimateDegradation.lean; DECISIONS.md, `2026-12-03--in-fact-as-no-identifiable-error`, rule 2, and `2026-12-03--any-reference-policy`, rules 1 to 3; DECISIONS.md, `2026-12-02--non-manipulation-as-not-degrading-her-estimates`, rule 1, under which it is the line's working account.

## Notes
Filed by the round `2026-12-02-degrading-her-estimates` (prompts/2026-12-02-degrading-her-estimates, PROMPT.md). The working account of non-manipulation; a surrogate for the definition of Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025), kept distinct from it, with intention not formalised. The Statement is the exact biconditional and is not the account's claim: the statement page's §5 lists what the definition counts that the target does not (any degradation he forecasts, intended or not) and what the target counts that it does not (an equal and opposite swap, a part-correction stopped where it suits him, a mistake below the bridge margin, states outside the inventory, attempts he expects to fail). Where her states are not random by his forecast, his forecast of the change in her loss on a fact or a rating is the increase of her squared distance from his estimate, and the definition is `Menu.Degrades` on the inventory of `EstimateDegradation` (`LossChange.degrades_iff`); where they are random the two differ by a covariance term and the loss-change form governs. The reference policy is declared in advance, names at every decision an act he is always permitted to take, and is a zero point for charging departures and no standard of good conduct; "he does nothing" is one such policy, and the one the Lean inventory is written for. The five results filed beside it bound the degradation of a score maximiser, by his forecasts and in fact; none establishes the definition.
