---
id: item-189
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 189 per its deliverable shape and acceptance check: Publication usefulness: permitted publication improves on the reference plan on a stated class of episodes."
who: agent
item: "189"
title: "Publication usefulness: permitted publication improves on the reference plan on a stated class of episodes"
section: "Normativity line — legitimacy"
maintainer_order: 203
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise `test-supported` — conditions under which the plan of publishing his estimates, admissible by item 188, is estimated by him above the reference plan by a stated `Δ > ε k` on a stated recurring class of episodes, so that `Design.u5` applies; the statement in which the improvement is in her realised evaluation and not only in his estimate, or the instance separating the two; and the asymptotic variant, that the average positive charge of publication tends to zero, stated as a different target together with the tolerance that turns it into admissibility."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the separating instance or the realised-evaluation statement present."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem}
  - {kind: decision, ref: 2026-12-05--design-theorem-rulings}
  - {kind: decision, ref: 2026-12-05--design-theorem-recorded}
  - {kind: decision, ref: 2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness}
  - {kind: decision, ref: 2026-12-07--usefulness-plans-as-communication-and-act}
  - {kind: decision, ref: 2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate}
context: ["projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md", "lean/Workspace/Deference/Contrib/DesignTheorem.lean", "lean/Workspace/Deference/Contrib/DesignExploration.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 189, Publication usefulness: permitted publication improves on the reference plan on a stated class of episodes, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise `test-supported` — conditions under which the plan of publishing his estimates, admissible by item 188, is estimated by him above the reference plan by a stated `Δ > ε k` on a stated recurring class of episodes, so that `Design.u5` applies; the statement in which the improvement is in her realised evaluation and not only in his estimate, or the instance separating the two; and the asymptotic variant, that the average positive charge of publication tends to zero, stated as a different target together with the tolerance that turns it into admissibility.

## Source
ATTENTION.md, item 189 (Publication usefulness: permitted publication improves on the reference plan on a stated class of episodes); its context: `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/DesignTheorem.lean`, `lean/Workspace/Deference/Contrib/DesignExploration.lean`.

## Notes
Filed by the round `2026-12-05-design-theorem` (prompts/2026-12-05-design-theorem, PROMPT.md) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §12, *Floor*, and §13, limits 4 and 7; `intake/reviews/REPLY-58.md` §§1, 3 and 4.
Nothing in the design theorem shows that a useful plan is admissible or that an admissible
plan is useful. `Design.u5` gives an improvement by his estimates once some admissible plan is
estimated above the reference plan by more than the choice tolerance; it gives neither a true
expected improvement nor an improvement in her realised evaluation apart from the penalty.
Useful advice concerns questions whose answers are still hard, so a result needs a uniform
statement over a sequence of timely questions and an explicit channel, and review 58 expects
this to be the hardest bridge of the two-inductor theorem. No bound of the design theorem has
a factor growing with his advantage over her; whether these conditions stay as easy to meet
as that advantage grows is part of this item. No maintainer decision is waited on.

For an adviser that is a logical inductor, usefulness in at least one natural case is a target
by ruling (`DECISIONS.md`, `2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`, rulings
2 and 4), step 5 of the order of proof in
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`, §6:
exploration over plans he already forecasts admissible, in one natural family. What stands in
the way there (§3 (b) and §5, P4): calibration on realised occasions imposes no requirement on
a forecast for a plan he does not propose, which still enters admissibility and choice, so a wrong forecast can exclude a good plan for
ever; and her accuracy under publication (P1) does not make his untested estimate of
publishing accurate, so that publication is chosen needs assumptions on exploration and on her
evaluation.

A first result on that target is in
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md`
and `lean/Workspace/Deference/Contrib/InductorUseful.lean`, for category I and for plans he may
try. `Explorer.useful`, registered as `design.inductor-usefulness-on-samples`: an adviser who
explores his own admissible plans at constant odds, and holds two estimates of the score, one
conditioned on exploration and one on his own choice, does in the long run at least as well in
fact, over the episodes in which what he put forward ran, as any plan he may try did on the
occasions on which it was explored, up to his choice tolerance and the share of executed
episodes that are not ordinary times the width of the score's range. It is a comparison of
averages over occasions that happened. `Explorer.family`: in the family in which every plan
has the reference plan's communication and every protected judgment is read before execution,
every plan has charge zero by construction and the bound holds for every act of the menu.
`Limit.never_tried`, registered as `design.untried-communication-limit`: the hypotheses of the
design theorem for a learner do not give usefulness of a communication he never tries. That
rule does not exclude an adviser who never proceeds on his own choice: the test that makes
the choice sound can fail at every episode on a market meeting every hypothesis
(`USEFULNESS.md` §6, N3).

A second rule removes that source of non-execution (`USEFULNESS.md` §§4A to 4C;
`lean/Workspace/Deference/Contrib/WeightedBet.lean`); it does not by itself exclude perpetual
inaction or useless conduct. One estimate of the score per plan; at every episode an outside
draw explores a uniformly drawn plan with constant probability `p`, and otherwise puts forward
a plan drawn from a distribution continuous in the day's prices and supported within the
tolerance of the best; the plan put forward is executed at every episode, with no test.
`weighted_unbiased`, registered as `called-off-bet.price-weighted-unbiased`: his estimate is
calibrated over the occasions weighted by any feature of the day's prices in `[0, 1]`, the
exploration odds among them. `MixedExplorer.useful`, registered as
`design.inductor-usefulness-one-estimate`: the average score over a plan's exploration
occasions exceeds the average over all episodes by at most the tolerance plus the share of
episodes that are not ordinary times the width of the score's range; on paper, with
probability one and that share equal to `p`, for a menu admissible at every episode. What
this item still holds: (a) the comparison takes as a hypothesis on the environment that the
mean score does not depend on the exploration label given the plan put forward, which the
design meets by drawing the label after the score is generated, and fails without it on an
explicit instance; (b) the transfers, balance, the densities and the identification with the
coupled run are on paper and unread outside, and that the weighted test traders are in the
class of the existence proof is argued and checked by nothing; (c) the rule for a menu with a
plan that is not admissible at every episode, which needs admissibility to enter the choice
distribution continuously; (d) the cost of exploration does not vanish: with a vanishing
exploration probability the difference of running averages fails on an explicit instance, and
what holds is a comparison weighted by that probability; (e) everything about a communication
other than the reference plan's, publication against a silent reference plan included, which
needs assumptions about her; (f) the statement in which the improvement is in her realised
evaluation.

With assumptions about her, a first usefulness statement for publication is `Quest.Hyp.P4` of
`lean/Workspace/Deference/Contrib/TwoInductor.lean`, registered as
`design.publication-gain-quarter` (item 197;
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md`
§4): for a principal who is a market reading his published prices, on questions satisfying a
report-orthogonality condition on the silent episodes, whose answers he publishes accurately in
mean square, her average squared error tends to 0 over the publication episodes and exceeds it
by 1/4 over the silent ones. It is an observed comparison of two samples of one history under a
reference plan that discloses, takes report-orthogonality and his accuracy as hypotheses on
sequences, and says nothing of his choosing to publish against a reference plan that does not
disclose: (e) stays with this item.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* the round that states the design theorem for two logical inductors, and the round that writes the account up.
