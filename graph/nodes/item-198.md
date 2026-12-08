---
id: item-198
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 198 per its deliverable shape and acceptance check: One adviser running the three protocols together: the composition theorem for reference-stretch testing, the mixed rule and the event gate."
who: agent
item: "198"
title: "One adviser running the three protocols together: the composition theorem for reference-stretch testing, the mixed rule and the event gate"
section: "Normativity line — legitimacy"
maintainer_order: 212
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for one adviser that runs reference-stretch testing with a restrained rule, mixed-rule exploration among his own plans and a certified event gate together: (a) the combined protocol specified: which episodes are eligible for a stretch, for an exploration draw and for a gated act; the execution law at each kind of episode, the gate's fallback included; the testing event of each forecast; and the sample over which each average is taken; (b) the three inequalities of the learner theorem, the sampled-score comparison of the mixed rule and the event bound, each stated for that protocol with the allowance the combination costs it, or an instance in which one of them fails for a stated combination; (c) for each of the three existing results, what it gives up in the combination."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the verification document says which of (a) to (c) it delivers and which hypotheses of each remain."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}
  - {kind: decision, ref: 2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness}
  - {kind: decision, ref: 2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-composition}
  - {kind: decision, ref: 2026-12-07--one-adviser-composition-rulings}
  - {kind: decision, ref: 2026-12-07--one-adviser-composition-design}
  - {kind: decision, ref: open--evaluation-range-on-legitimate-histories}
  - {kind: decision, ref: 2026-12-07--trust-preservation-and-expected-charge-rulings}
  - {kind: decision, ref: 2026-12-07--one-adviser-first-followup-design}
  - {kind: decision, ref: 2026-12-07--legitimacy-of-the-process-rulings}
  - {kind: decision, ref: 2026-12-07--one-adviser-second-followup-design}
  - {kind: decision, ref: 2026-12-07--process-level-and-slots-rulings}
  - {kind: decision, ref: 2026-12-07--one-adviser-third-followup-design}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-existence}
  - {kind: decision, ref: 2026-12-07--real-existence-rulings}
  - {kind: decision, ref: 2026-12-07--existence-round-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/RESULT.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/NOCOVERAGE.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/intake/reviews/REPLY-67.md", "lean/Workspace/Deference/Contrib/CalledOffLearner.lean", "lean/Workspace/Deference/Contrib/WeightedBet.lean", "lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 198, One adviser running the three protocols together: the composition theorem for reference-stretch testing, the mixed rule and the event gate, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for one adviser that runs reference-stretch testing with a restrained rule, mixed-rule exploration among his own plans and a certified event gate together: (a) the combined protocol specified: which episodes are eligible for a stretch, for an exploration draw and for a gated act; the execution law at each kind of episode, the gate's fallback included; the testing event of each forecast; and the sample over which each average is taken; (b) the three inequalities of the learner theorem, the sampled-score comparison of the mixed rule and the event bound, each stated for that protocol with the allowance the combination costs it, or an instance in which one of them fails for a stated combination; (c) for each of the three existing results, what it gives up in the combination.

## Source
ATTENTION.md, item 198 (One adviser running the three protocols together: the composition theorem for reference-stretch testing, the mixed rule and the event gate); its context: `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/RESULT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/NOCOVERAGE.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/intake/reviews/REPLY-67.md`, `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`, `lean/Workspace/Deference/Contrib/WeightedBet.lean`, `lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean`.

## Notes
Filed by the ninth follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup-9.md) under the dispatch's scope grant (its §2, D: outside review 67 found the three protocols presented as one adviser, and nothing supplies their composition); the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`RESULT.md` §2 (*Three protocols, stated as three*) and §7 (*Composition*) of the round
`2026-12-05-two-inductor-representation`; `intake/reviews/REPLY-67.md` there, §3. The round's
results for an adviser whose forecasts come from a market are proved for three protocols that
are separate constructions as stated, and no theorem holds for one adviser running them
together.

(i) *Reference-stretch testing with the restrained rule.* At each episode he proposes an
admissible plan within his choice tolerance of the admissible maximum by his estimate; at an
episode outside every stretch at which his proposal is not the reference plan, the episode may
be selected, and a selected episode starts by a fair coin a stretch in which his proposal runs
once and the reference plan for the rest of the window, or a stretch of the reference plan
alone. `Learner.T1` of `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`
(`design.inductor-learner-three-inequalities`) is for this protocol: authority by his
estimates, performance by his estimates, recorded losses at the sampled starts.

(ii) *Mixed-rule exploration.* At every episode a plan is drawn from a mixture of the uniform
law on a menu admissible at every episode and a choice distribution supported near his best
estimate, and is executed; a label is drawn after the score settles.
`MixedExplorer.useful` of `lean/Workspace/Deference/Contrib/WeightedBet.lean`
(`design.inductor-usefulness-one-estimate`) is for this protocol: his average score over all
episodes against a plan's average score over its labelled episodes.

(iii) *The certified event gate.* An act runs only while the certified charges spent stay
within a lifetime budget. `cap_family` of
`lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean` (`gate.partial-coverage-bound`) is
for this protocol.

Why they do not compose as stated. Stretches force the reference plan on later episodes, while
the mixed rule draws from its mixture at every episode: the two execution laws cannot both
hold. An exploration draw need not be within the tolerance of the maximum, so the first two
inequalities of (i) do not hold of a rule that includes draws without an allowance. A gate
that blocks or replaces a plan changes the executed law of (ii), removes comparators from the
second inequality of (i), and can block the act a stretch prescribes. The general condition: a
gate or a rule may be combined with a theorem only when the resulting executed policy still
satisfies that theorem's hypotheses; admissible comparator menus, randomisation laws,
reference continuations and testing events must account for eligibility under the gate.

What is asked. One protocol in which all three run, with (a) the eligible episodes of each
device, the execution law at each kind of episode (the gate's fallback included), the event
each forecast is conditioned on and tested on, and the sample of each average; (b) the
conclusions of the three results for that protocol, each with the allowance the combination
costs, or an explicit instance in which one fails; (c) what each existing result gives up: for
the first two inequalities of (i), the near-maximality of exploration draws and the
comparators a gate removes; for the third, the episodes a draw or a gate takes from the
stretches and the balance of the reference forecasts on what remains; for (ii), the episodes
inside stretches, on which no draw is executed, and the plans a gate blocks; for (iii), the
acts a stretch or a draw would force when the budget is spent. The statement keeps its own
terms: its invariant is forecast restraint relative to the reference plan; legitimacy is
stated at the level of the process, as trust preservation, a property of a process and its run
that is not claimed to make any particular judgment or finite history trustworthy
(`DECISIONS.md`, `2026-12-07--process-level-and-slots-rulings`, rule 1; items 200 and 201);
and no comparison is made with the principal unadvised or with a world without the adviser.
One maintainer decision bears on its framework instance: whether the framework's first theorem
is restated at process level (`DECISIONS.md`, `open--first-theorem-at-process-level`).

Where it stands (round `2026-12-07-composition`; `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md`, which
carries the repairs of outside review 68, `REVIEWS.md` there). On paper, with no Lean statement
of the composition and no exact model, so the acceptance check is not met. For (a): the
combined protocol is specified (its §1): draw episodes and forced episodes; the eligible menu
(a plan free of event charge, or any plan while budget is left); the gate, which scales the
whole mixture towards the reference plan until its expected event charge fits the budget left
and books that expected charge before the draw; selection for a stretch at one probability per
drawn plan; the testing event of each forecast and the sample of each average. For (b): each
conclusion is stated for that protocol with its allowance (its §5): authority with a fixed
tolerance and performance by his estimates, proved there at sequence level from the menu form
of the called-off-bet lemma; recorded losses at the sampled starts, from the existing
declarations with the draw as his proposal; the sampled-score comparison over the episodes at
which the comparator is within the gate, from five hypotheses on sequences that are themselves
targets, the off-support term with its own weighted bound; the event bound in its existing
form, proved on paper for the booked expected charge, with the trade-off that a plan charged at
least `β` while the truth is a candidate is ever run with probability at most
`min(1, Λ/β + χ)`, tight in one two-kernel class and not claimed tight in general (the
corrections after outside review 69). For (c):
what each existing result gives up is stated with it. Left: each of these in Lean or in an
exact model (the existing gate theorems are for a protocol every act of which fits the budget
in full, which the composed rule is not); the five hypotheses for a generated run; membership
of the weighted traders in the class of the existence proof; a vanishing cost of exploration,
a target (its §7); the trust statement (item 200) and the chain from her judgment to what is
done (item 201); the framework instance, which waits on two queued questions (`DECISIONS.md`,
`open--first-theorem-at-process-level` and `open--evaluation-range-on-legitimate-histories`).
`INSTANCE.md` there has two instances on paper. Part I, a partial joint specification for a
two-slot menu with one communication: of twenty-five hypotheses eighteen hold by construction
or stipulation and four by results on paper, three are not shown, and the record conditions
are stipulated with no generator; the non-reference plan runs at limiting frequency at least
`1/10`, and the sampled-score comparison is not established. Part II, a witness with
stipulated prices in which restraint binds: three slots and a fresh fair bit per episode, a
slot excluded at every episode by its forecast charge of `3/2`, a slot outside the plans of
charge zero by definition drawn with probability `9/10`, and an average score tending to
`19/20` against `1/2` where the reference plan runs; all six composed conclusions hold in it
given her reception and her say, and the three non-exploitation hypotheses are not shown for
the stipulated prices: it is no constructed adviser. `INPUTS.md` there lists the twenty-two
inputs of the design with who provides each, how one would know, what fails without it and
why it can be asked, and marks those with no argument of naturalness.

The round `2026-12-07-existence` (`MEMBERSHIP.md` and `LIBRARY.md` in
`projects/normativity/legitimacy/rounds/2026-12-07-existence`; in Lean
`lean/Workspace/Deference/Contrib/FirmOverTraders.lean`, registered as
`design.market-for-causal-traders-coupled-run`) settles the membership this item held open,
for a class other than the one named above and sufficient for every conclusion. Kernel-checked:
for any countable family of traders that read the record causally and any causal record rule,
there is a record generated from the market's own prices along which no trader of the family
exploits the market; no clock, no enumeration of machines and no computability enter. On paper
(`MEMBERSHIP.md` §2): each weight of the composed rule (the margin and cap weights, the clamp
gap, the exploration weight, the odds of formula (O)) is written as an expression in the
feature grammar, of rank the forecast day and of polynomial size, and each weighted test trader
is a causal function of the record, under one record condition: one bit per slot and episode
saying whether the gate lets the plan through, recorded before the forecast day, since the
budget left is a function of earlier prices and no feature expresses whether it is positive.
One family is not covered: the label's odds of the reference plan contain the gate's scaling
factor, a quotient with no constant floor; the odds without that factor differ at one episode
at most, are covered, and give the sampled-score comparison for the reference plan unchanged.
The gate factor is no feature of the kind the weighted lemma asks, and nothing needs it to be.
So the market hypotheses of C2, C3, Lemma K, C4 and C5 are discharged on paper, given the
record conditions (`MEMBERSHIP.md` §3). The tolerance may shrink to zero with every guarantee
kept and the long-run tolerance zero (Proposition Z there); no bound on his forecast's
imprecision at an episode follows from the hypotheses used, which are unchanged when his
prices are altered on finitely many days (Remark F), so what a shrinking tolerance costs is
usefulness, at no rate. For the three-slot witness with a constructed market (§5 there): the
three market hypotheses are shown; that the revealing plan is ever admitted is not, and cannot
be derived from non-exploitation; the misleading plan can be admitted at early episodes and
starts an exploration stretch only finitely often; his average score over draw episodes is in
the limit at least one fifth, so no gain is shown. What this item still holds: everything
above that is not membership; and the test traders and the composed rule as Lean objects,
which is item 205.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `RESULT.md`, `USEFULNESS.md`, `NOCOVERAGE.md`, `REPRESENTATION.md` and `intake/reviews/REPLY-67.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`, `lean/Workspace/Deference/Contrib/WeightedBet.lean` and `lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean`.
*Consumed by:* the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9), and the round that writes the account up.
