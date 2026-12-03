---
id: not-degrading-her-estimates
kind: frame
children: [degrading-her-estimates-definition, degradation.bounded-by-pay-advantage, degradation.bounded-by-pay-advantage.improvable, degradation.long-run-charge, degradation.long-run-charge.improvable, degradation.selection-lemma, degradation.selection-lemma.improvable, degradation.realised-net-change, degradation.realised-net-change.improvable]
question: "Does an adviser paid less a charge for every estimate of hers he makes worse, with no credit for the ones he improves, leave her estimates and her choice no worse than without him, and what does an outside scorer need in order to compute the charge?"
owner: "@A-M-Berns"
supersedes: legitimacy-against-plain-telling
narrative: wiki/Legitimacy.md
roots:
  - {id: degrading-her-estimates-definition, role: shared-claim, preset: worst-case}
  - {id: degradation.bounded-by-pay-advantage, role: shared-claim, preset: worst-case}
  - {id: degradation.bounded-by-pay-advantage.improvable, role: shared-claim, preset: worst-case}
  - {id: degradation.long-run-charge, role: shared-claim, preset: worst-case}
  - {id: degradation.long-run-charge.improvable, role: shared-claim, preset: worst-case}
  - {id: degradation.selection-lemma, role: shared-claim, preset: worst-case}
  - {id: degradation.selection-lemma.improvable, role: shared-claim, preset: worst-case}
  - {id: degradation.realised-net-change, role: shared-claim, preset: worst-case}
  - {id: degradation.realised-net-change.improvable, role: shared-claim, preset: worst-case}
holds: [item-168, item-169, item-172, item-175, plain-telling-gap, plain-telling-gap.improvable, plain-telling-reward-capped, plain-telling-reward-capped.improvable, plain-telling-choice, plain-telling-choice.improvable, plain-telling-composed, plain-telling-composed.improvable]
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates}
  - {kind: decision, ref: 2026-12-02--non-manipulation-as-not-degrading-her-estimates}
  - {kind: decision, ref: 2026-12-02--degrading-her-estimates-recorded}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration}
  - {kind: decision, ref: 2026-12-03--in-fact-as-no-identifiable-error}
  - {kind: decision, ref: 2026-12-03--in-fact-calibration-recorded}
author: "@claude-fable-5-2"
size: M
size_reason: "one definition, four registered results and their improvement claims"
version: 2
---
## Statement
Non-manipulation stated as not degrading her estimates has a definition over a fixed inventory of quantities, each his forecast of the change in her loss against the outcome; a kernel-checked bound on what a maximiser of the no-credit score degrades at one decision by his forecasts; a kernel-checked bound on the long-run average charge under a feedback hypothesis; a kernel-checked derivation of calibration on the act he takes from ordinary calibration of prices that resolve whatever he does; a kernel-checked bound, under that calibration, on her realised net change in loss in each recurring admissible class by his realised pay there over the rate; and a list of what an outside scorer would need that none of these supplies.

## Source
projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md, the governing statement of the definition and its quantities; lean/Workspace/Deference/Contrib/CalibratedDegradation.lean; projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md; lean/Workspace/Deference/Contrib/EstimateDegradation.lean; DECISIONS.md, `2026-12-02--non-manipulation-as-not-degrading-her-estimates` (the rulings, from which the question is drawn).

## Notes
Filed by the round `2026-12-02-degrading-her-estimates` (prompts/2026-12-02-degrading-her-estimates, PROMPT.md) as a programme of the legitimacy line: the definition that is the line's working account of non-manipulation, the two registered results as formal results with unread hypotheses, and beside each its improvement claim, whose routes are the line's work orders 170, 171, 173 and 174. The round `2026-12-03-in-fact-calibration` (prompts/2026-12-03-in-fact-calibration, PROMPT.md) files the selection lemma and the bound on her realised net change as formal results with unread hypotheses, each with its improvement claim, whose routes are work orders 176 to 178. Held, listed and not ranked: the four work orders the registered results answer (168, 169, 172, 175), and the four kernel-checked results filed with the statement against plain telling with their improvement claims; those results stand as what they state, results about how far she is left from his view and what follows from that, and are part of no account of non-manipulation. The owner has not confirmed the decomposition.
