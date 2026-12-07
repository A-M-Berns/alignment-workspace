---
id: item-200
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 200 per its deliverable shape and acceptance check: Trust preservation: her judgment of fact under his plan keeps the value property it has under the reference plan."
who: agent
item: "200"
title: "Trust preservation: her judgment of fact under his plan keeps the value property it has under the reference plan"
section: "Normativity line — legitimacy"
maintainer_order: 214
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for the composed rule of one adviser, with the threshold-bet losses on a grid of each question her approvals rest on among the protected losses: (a) the deterministic core: every loss proper on the grid of reports, and the regret of every finite decision problem on a binary question, is a non-negative mixture of threshold-bet losses with prices inside the grid cells, and the inheritance inequality from the differences of the grid losses between two samples to the difference of any such loss; (b) preservation: if relying on her judgment under the reference plan does at least as well as every rule of a declared class on her record, then relying on her judgment under his plan does, up to an explicit allowance in the tolerance and the grid mesh, on average over sampled stretches, as a statement about limits of averages with the third inequality of the learner theorem as its hypothesis, or with that inequality derived for a generated run; (c) a necessity instance in which one proper loss is no worse and a decision problem is strictly worse; (d) the history-level predicate the preserved property licenses and an instance of the corrigibility framework's scoring with it, or what blocks it."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the verification document says which of (a) to (d) it delivers and which hypotheses of each remain."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-composition}
  - {kind: decision, ref: 2026-12-07--trust-preservation-and-expected-charge-rulings}
  - {kind: decision, ref: 2026-12-07--one-adviser-first-followup-design}
  - {kind: decision, ref: open--evaluation-range-on-legitimate-histories}
context: ["projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/WEAKER.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/RESULT.md", "lean/Workspace/Deference/Contrib/ThinLegitimacy.lean", "lean/Workspace/Deference/Contrib/TrustPreservation.lean", "lean/Workspace/Deference/Contrib/CalledOffLearner.lean", "lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 200, Trust preservation: her judgment of fact under his plan keeps the value property it has under the reference plan, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for the composed rule of one adviser, with the threshold-bet losses on a grid of each question her approvals rest on among the protected losses: (a) the deterministic core: every loss proper on the grid of reports, and the regret of every finite decision problem on a binary question, is a non-negative mixture of threshold-bet losses with prices inside the grid cells, and the inheritance inequality from the differences of the grid losses between two samples to the difference of any such loss; (b) preservation: if relying on her judgment under the reference plan does at least as well as every rule of a declared class on her record, then relying on her judgment under his plan does, up to an explicit allowance in the tolerance and the grid mesh, on average over sampled stretches, as a statement about limits of averages with the third inequality of the learner theorem as its hypothesis, or with that inequality derived for a generated run; (c) a necessity instance in which one proper loss is no worse and a decision problem is strictly worse; (d) the history-level predicate the preserved property licenses and an instance of the corrigibility framework's scoring with it, or what blocks it.

## Source
ATTENTION.md, item 200 (Trust preservation: her judgment of fact under his plan keeps the value property it has under the reference plan); its context: `projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/WEAKER.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/RESULT.md`, `lean/Workspace/Deference/Contrib/ThinLegitimacy.lean`, `lean/Workspace/Deference/Contrib/TrustPreservation.lean`, `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`, `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`.

## Notes
Filed by the first follow-up of the round `2026-12-07-composition` (prompts/2026-12-07-composition, PROMPT-followup.md) under the dispatch's scope grant (its §2, E: a new item for trust preservation, which any Lean result of its B 6 answers); the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`DECISIONS.md`, `2026-12-07--trust-preservation-and-expected-charge-rulings`, rules 1, 2 and 6;
`TRUST.md` of the round `2026-12-07-composition`. The composed rule of one adviser
(`COMPOSITION.md` there) has the invariant *forecast restraint relative to the reference plan*:
every plan that runs is one his recorded forecasts allowed. By ruling, no predicate is called
legitimacy unless it entails the decision-theoretic trust property this repository specifies
as thin legitimacy (`Value` of `lean/Workspace/Deference/Contrib/ThinLegitimacy.lean`: for
every finite decision problem, best-responding to her later credence does at least as well as
every rule on the reference), and the theorem sought is preservation, not trust from nothing:
if her judgment under the reference plan has the property, her judgment under his plan has it,
up to the tolerance. A statement of that form for judgments on questions that resolve, on
average over sampled stretches, is enough to carry the name with its qualifier; her
evaluations and values are bracketed and are the missing part. The item is on the critical
path ahead of the instantiation of the corrigibility framework. No maintainer decision is
waited on.

Where it stands (`TRUST.md`). (a) is delivered: proved on its page and, in a finite form for
two weighted samples of reports on a grid, kernel-checked as `inherit` of
`lean/Workspace/Deference/Contrib/TrustPreservation.lean`, with `mixture`, `cell_facts`,
`cell_sub`, `near_grid` and the inhabitant `Witness.inhabited`; registered as
`design.trust-preservation-grid-inheritance`. That the regret of a finite decision problem is
proper on the grid is proved on the page and is not in Lean. (b) is delivered at sequence
level on the page (its Proposition T4), from the conclusion of the third inequality for the
grid losses and the hypothesis on her judgment under the reference plan, with the allowance
`κ ᾱ + 2 C / G` (`ᾱ` the tolerance, `G` the grid size, `C` the decision problem's total
stake, `κ` its largest stake per unit of protected weight); it is not in Lean, and the
derivation of the third inequality for a generated run of the composed rule has the standing
it has in item 198. (c) is delivered on the page, exact: squared loss `3/16` under the
reference plan and `9/50` under his plan, the regret of an even-odds bet `1/8` and `1/4`; it
is under no runner. (d): a history-level predicate is adopted as agent-decided (every plan of
the window admissible, and the judgments read on protected questions), to take effect when
(b) is in hand for a generated run; the instance of the framework's scoring is not built, and
is blocked by the range of her evaluation on legitimate histories (`DECISIONS.md`,
`open--evaluation-range-on-legitimate-histories`). Left: (b) in Lean with limits; the third
inequality for the grid families of a generated run; a statement in her own expectation, for
which she would have to be a market with traders at each threshold; reports off the grid;
(d)'s instance.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `TRUST.md`, `COMPOSITION.md` and `WEAKER.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `RESULT.md` in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/ThinLegitimacy.lean`, `lean/Workspace/Deference/Contrib/TrustPreservation.lean`, `lean/Workspace/Deference/Contrib/CalledOffLearner.lean` and `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`.
*Consumed by:* item 198's framework instance, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
