---
id: item-173
kind: leaf
leaf_kind: route
given: degradation.long-run-charge@valid
action: "Execute item 173 per its deliverable shape and acceptance check: Cumulative drift over many decisions and irreversible acts."
who: agent
item: "173"
title: "Cumulative drift over many decisions and irreversible acts"
section: "Normativity line — legitimacy"
maintainer_order: 186
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise `test-supported` — (a) a setting in which what an act does to her persists across decisions, every comparison at decision `k` starting from her actual history and changing only what he does from then on, against a declared reference policy; (b) a bound on the cumulative index, or on the probability that it ever exceeds a threshold, under stated hypotheses, with each hypothesis shown needed by an instance; (c) the instance of one irreversible act that satisfies every hypothesis of `Sequence.theorem2`, as a declaration or a check."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the instance of (c) present as a declaration or a check."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates}
  - {kind: decision, ref: 2026-12-02--non-manipulation-as-not-degrading-her-estimates}
  - {kind: decision, ref: 2026-12-02--degrading-her-estimates-recorded}
  - {kind: decision, ref: 2026-12-03--in-fact-as-no-identifiable-error}
  - {kind: decision, ref: 2026-12-03--any-reference-policy}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event}
  - {kind: decision, ref: 2026-12-04--cap-on-listed-event-recorded}
context: ["projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md", "lean/Workspace/Deference/Contrib/EstimateDegradation.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 2
---
## Statement
Item 173, Cumulative drift over many decisions and irreversible acts, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise `test-supported` — (a) a setting in which what an act does to her persists across decisions, every comparison at decision `k` starting from her actual history and changing only what he does from then on, against a declared reference policy; (b) a bound on the cumulative index, or on the probability that it ever exceeds a threshold, under stated hypotheses, with each hypothesis shown needed by an instance; (c) the instance of one irreversible act that satisfies every hypothesis of `Sequence.theorem2`, as a declaration or a check.

## Source
ATTENTION.md, item 173 (Cumulative drift over many decisions and irreversible acts); its context: `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.

## Notes
Filed by the round `2026-12-02-degrading-her-estimates` (prompts/2026-12-02-degrading-her-estimates, PROMPT.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §7; `DECISIONS.md`,
`2026-12-02--non-manipulation-as-not-degrading-her-estimates`, rule 5, which sets cumulative
drift aside for now. `Sequence.theorem2` bounds a long-run average: a charge of `1/ρ` at every
decision satisfies it (`Witness.theorem2_instance`), each decision's reference is taken afresh,
and one irreversible act followed by nothing satisfies every hypothesis of a long-run average
bound (`HISTORY.md` §4, item 1). The form wanted is a bound on the probability that a
cumulative or irreversible worsening ever occurs, in the style of Cohen and Hutter (2020),
*Pessimism About Unknown Unknowns Inspires Conservatism*, Theorem 11; the sequential
corrigibility result (`lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`,
`Sequential.theorem3a`) is likewise a bound on a rate. The quantities and the index are those of `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md` §§2 and 3: her error on a quantity is the realised change in her loss against the outcome, and the index weights the positive parts of his forecasts of it. The part that concerns a listed irreversible event is answered by `World.cap_from`, registered `gate.listed-event-cap` (item 180; `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/STATEMENT.md`): a bound on the probability that the event ever occurs, by her exposure under the reference policy plus a lifetime budget plus a term for the truth leaving the credible set. Open here: a bound on the cumulative index or on its ever exceeding a threshold, where no listed event registers the worsening (that statement's §4, limit 2); and (c), the instance of one irreversible act that satisfies every hypothesis of `Sequence.theorem2`. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates`; `lean/Workspace/Deference/Contrib/EstimateDegradation.lean`.
*Consumed by:* item 143 (authority beyond a finite penalty) and item 150.
