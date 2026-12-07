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
the way there (§3 (b) and §5, P4): a forecast for a plan he does not propose is held to nothing
and still enters admissibility and choice, so a wrong forecast can exclude a good plan for
ever; and her accuracy under publication (P1) does not make his untested estimate of
publishing accurate, so that publication is chosen needs assumptions on exploration and on her
evaluation. No statement of the target is written.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* the round that states the design theorem for two logical inductors, and the round that writes the account up.
