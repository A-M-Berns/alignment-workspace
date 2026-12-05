---
id: item-193
kind: leaf
leaf_kind: route
given: design.protected-judgments-on-sampled-stretches@valid
action: "Execute item 193 per its deliverable shape and acceptance check: Effects beyond the window: a summably weighted unending horizon, and judgments read and not yet settled as coordinates."
who: agent
item: "193"
title: "Effects beyond the window: a summably weighted unending horizon, and judgments read and not yet settled as coordinates"
section: "Normativity line — legitimacy"
maintainer_order: 207
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise `test-supported` — (a) the charge with coordinates a type and every lag `s ≥ 0` and weights of finite sum, with conclusion 4 for it: either a theorem over a countable coordinate type, with the uniform control on the tail that it needs stated as a hypothesis, or the truncation to a window `H` with the weighted tail as an explicit error term; what zero tolerance and a positive tolerance then permit at a distant lag, with an instance in which a small distant weight admits a large distant forecast worsening; (b) what exploration the forecasts at lag `s` need (how long a stretch, how many completed observations) and what a window growing with the episode would need beyond convergence at each fixed lag; (c) coordinates for a judgment already read and not yet settled, lags `−D` to `H` for a settlement delay `D`, with forecasts that hold the recorded judgment fixed and vary later conduct, and the instance of `Drift.without_common_tail` charged under them; (d) for each of (a) and (c), whether `Explore.conclusion4` applies as it stands with the enlarged coordinate type, and what its hypotheses then ask."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the instances present as declarations or checks."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem}
  - {kind: decision, ref: 2026-12-05--design-theorem-exploration-rulings}
context: ["projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md", "lean/Workspace/Deference/Contrib/DesignExploration.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 193, Effects beyond the window: a summably weighted unending horizon, and judgments read and not yet settled as coordinates, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise `test-supported` — (a) the charge with coordinates a type and every lag `s ≥ 0` and weights of finite sum, with conclusion 4 for it: either a theorem over a countable coordinate type, with the uniform control on the tail that it needs stated as a hypothesis, or the truncation to a window `H` with the weighted tail as an explicit error term; what zero tolerance and a positive tolerance then permit at a distant lag, with an instance in which a small distant weight admits a large distant forecast worsening; (b) what exploration the forecasts at lag `s` need (how long a stretch, how many completed observations) and what a window growing with the episode would need beyond convergence at each fixed lag; (c) coordinates for a judgment already read and not yet settled, lags `−D` to `H` for a settlement delay `D`, with forecasts that hold the recorded judgment fixed and vary later conduct, and the instance of `Drift.without_common_tail` charged under them; (d) for each of (a) and (c), whether `Explore.conclusion4` applies as it stands with the enlarged coordinate type, and what its hypotheses then ask.

## Source
ATTENTION.md, item 193 (Effects beyond the window: a summably weighted unending horizon, and judgments read and not yet settled as coordinates); its context: `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/DesignExploration.lean`.

## Notes
Filed by the follow-up of the round `2026-12-05-design-theorem` (prompts/2026-12-05-design-theorem, PROMPT-followup.md) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §3, *Settlement*, §9 and §13, limit 5; `intake/reviews/REPLY-59.md` §§1 and 2.
The charge of the design theorem covers a finite look-ahead window: coordinates are a type of
protected loss and a lag from `0` to `H`, and a loss is taken to be determined by conduct up
to the end of its window. Outside it by the statement's own account: an effect at a lag
beyond `H`; an outcome that conduct after the window can still move, which is how the drift
bound fails without a common continuation (`Drift.without_common_tail` in
`lean/Workspace/Deference/Contrib/DesignExploration.lean`); damage inherited from before the
window. `REPLY-59.md` §2 gives two extensions and keeps them apart from the main theorem: a
charge summed over every lag with summable weights, under which strictly positive weights
forbid forecast worsening at every finite lag at zero tolerance and small distant weights
permit large distant harms at a positive tolerance; and coordinates for judgments read and
not yet settled, which change the scope of the account. A window that grows needs uniform
control over the included coordinates and enough completed observations at the new lags;
convergence at each fixed lag does not give a theorem. `Explore.conclusion4` is stated for a
finite coordinate type. The item consumes none. Item 173 (cumulative drift over many
decisions and irreversible acts) asks for a bound on the probability that a cumulative
worsening ever occurs, for the priced account, and item 185 for the cap on a listed event
over an unbounded horizon; neither is about the lags of the charge, and neither is consumed.
No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* the round that states the design theorem for two logical inductors, and item 187, whose forecasts at each lag this changes.
