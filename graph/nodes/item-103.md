---
id: item-103
kind: leaf
leaf_kind: task
action: "Execute item 103 per its deliverable shape and acceptance check: A decision theory for logical inductors without the split between a belief market and a choice learner."
who: agent
item: "103"
title: "A decision theory for logical inductors without the split between a belief market and a choice learner"
section: "Deference line — second wave"
maintainer_order: 96
difficulty: "open"
project: deference
dispatchable: true
item_status: open
deliverable: "a single learner over the inductor that satisfies the extension's decision interface (evaluations of the stated form; a maximizer off exploration; exploration in the permitted set; overestimation `B(K) = o(K)`) with explicit accounting of `B(K)`; Lean where the pinned formalization admits it, paper-level elsewhere with named hypotheses."
acceptance: "`python3 tests/run.py` green; Lean audits clean; the extension's rate theorem instantiated on the learner (`realized_rate`) with its `B(K)` discharged rather than assumed."
work:
  - {kind: decision, ref: 2026-09-27--decision-theory-logical-inductors-without-belief}
  - {kind: decision, ref: 2026-12-07--usefulness-plans-as-communication-and-act}
  - {kind: decision, ref: 2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate}
author: "@smithy-verity"
size: M
size_reason: "one item entry of 253 words"
version: 1
---
## Statement
A solution to item 103 ships the learner with its accounting, or the obstruction.

## Source
ATTENTION.md, item 103 (A decision theory for logical inductors without the split between a belief market and a choice learner); its context: the phase-2 round's `SPEC.md` §6 and `REPORT.md`; `KernelExtension.lean`; `Continuation-BRIA.md` §9 (the LI coupling); items 86, 90, 102.

## Notes
Transcribed by the map-as-canonical round (prompts/2026-10-22-map-as-canonical); the entry's text is the Item section below, rendered back into ATTENTION.md by checkers/attention_render.py. The Statement is drawn from the entry's own deliverable line.

## Item
The kernel's extension (`projects/deference/rounds/2026-09-27-corrigibility-kernel-phase2/SPEC.md`
§6) realizes the decision interface twice — Continuation BRIA beside the inductor, and a
maximizer over the inductor with exploration restricted to the permitted set — and both
keep the split the pinned Logical Induction paper leaves open: the market prices sentences,
a separate learner chooses, and the coupling is a named hypothesis (unbiasedness from
feedback; the auction's budget accounting).  The known pathologies of argmax over the
inductor's own-action conditionals live in that split.  Wanted: a principled decision
theory for logical inductors with no separate choice learner.  The candidate direction:
claims of the form "if chosen, this option scores `x`" as securities of the inductor,
settled only when the option is chosen, with a choice rule that forces tests of options
promised to be better — the bounded-inductive-rationality criterion stated inside the
market rather than beside it.

A finding of the round `2026-12-05-two-inductor-representation`, fifth follow-up
(`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md`,
§6, N2 and N3; `lean/Workspace/Deference/Contrib/InductorUseful.lean`), bears on the candidate
direction. For securities of the form "if this option is put forward and executed, it scores
`x`", a market that no called-off trader exploits has forecasts that are right on average over
the occasions on which the condition was realised, and over no sub-sample of them. One such
forecast per option, pooled over the occasions on which the option was explored and those on
which it was chosen, does not give that the chooser does as well as an explored option: an
explicit instance has exact pooled calibration, a maximising choice and balanced exploration,
and a shortfall above the cost of exploration. Two forecasts per option, one conditioned on
exploration and one on being chosen, give the comparison (`Explorer.useful`) under a test
that the chooser applies before proceeding, and a market can fail that test at every decision
while meeting every hypothesis.

The lemma that removes the test is proved
(`lean/Workspace/Deference/Contrib/WeightedBet.lean`; `USEFULNESS.md` §§4A and 4B of that
round). `weighted_unbiased`, registered as `called-off-bet.price-weighted-unbiased`: for a
market that no called-off trader exploits whose stake is multiplied by a feature of the day's
prices valued in `[0, 1]`, a conditional forecast is right on average over the realised
occasions weighted by that feature; the feature may be a function of the forecast itself.
With it one forecast per option serves both sides: `MixedExplorer.useful`, registered as
`design.inductor-usefulness-one-estimate`, for a chooser who at every decision either explores
a drawn option or draws his choice from a distribution that is continuous in the day's prices
and supported on the options within a tolerance of the best, with the traders weighted by the
odds that a decision is an exploration given the prices and the option. The choice rule is
randomised and continuous because a rule that puts all weight on the best option makes those
odds no continuous function of prices. What a solution of this item still has to supply for
that market: (a) the overestimation accounting `B(K)` of the deliverable, of which the
weighted calibration is the long-run form with no rate; (b) that the weighted traders are in
the class the market is built against, argued on paper there under a computability condition
on the weight; (c) the comparison with the explored occasions takes as a hypothesis that the
outcome's mean does not depend on whether a decision was an exploration, given the option,
and fails without it on an explicit instance; (d) a vanishing exploration rate, under which
only a comparison weighted by the exploration probability holds.

*Deliverable shape:* a single learner over the inductor that satisfies the extension's
decision interface (evaluations of the stated form; a maximizer off exploration;
exploration in the permitted set; overestimation `B(K) = o(K)`) with explicit accounting of
`B(K)`; Lean where the pinned formalization admits it, paper-level elsewhere with named
hypotheses.
*Acceptance check:* `python3 tests/run.py` green; Lean audits clean; the extension's rate
theorem instantiated on the learner (`realized_rate`) with its `B(K)` discharged rather
than assumed.
*Context:* the phase-2 round's `SPEC.md` §6 and `REPORT.md`; `KernelExtension.lean`;
`Continuation-BRIA.md` §9 (the LI coupling); items 86, 90, 102.
*Consumed by:* the extension's exploration realization; item 102's re-scoped question.
*A solution ships:* the learner with its accounting, or the obstruction.
