---
id: item-185
kind: leaf
leaf_kind: route
given: gate.listed-event-cap@valid
action: "Execute item 185 per its deliverable shape and acceptance check: The cap for an unbounded horizon and a countable class, in Lean."
who: agent
item: "185"
title: "The cap for an unbounded horizon and a countable class, in Lean"
section: "Normativity line — legitimacy"
maintainer_order: 198
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` — the Lemma and Claims 1 and 2 of `STATEMENT.md` for a countable class of models with positive weights summing to one and an unbounded horizon: exposure as the probability that the record ever enters the event under the reference policy restarted at a record; the bound on the probability that the event has occurred by decision `k`, uniform in `k`; either by passing to the limit in the horizon from `World.cap_from`, with the monotonicity in the horizon that needs, or on a measure over infinite records."
acceptance: "The `lean` job green: the file builds, each theorem under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option, no `axiom` declaration, with a term inhabiting each hypothesis package."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event}
  - {kind: decision, ref: 2026-12-04--cap-on-listed-event-next}
  - {kind: decision, ref: 2026-12-04--cap-on-listed-event-recorded}
context: ["projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/VERIFICATION.md", "lean/Workspace/Deference/Contrib/ExposureGate.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 185, The cap for an unbounded horizon and a countable class, in Lean, is delivered in the shape its entry states: `lean-proved` — the Lemma and Claims 1 and 2 of `STATEMENT.md` for a countable class of models with positive weights summing to one and an unbounded horizon: exposure as the probability that the record ever enters the event under the reference policy restarted at a record; the bound on the probability that the event has occurred by decision `k`, uniform in `k`; either by passing to the limit in the horizon from `World.cap_from`, with the monotonicity in the horizon that needs, or on a measure over infinite records.

## Source
ATTENTION.md, item 185 (The cap for an unbounded horizon and a countable class, in Lean); its context: `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/ExposureGate.lean`.

## Notes
Filed by the round `2026-12-04-cap-on-listed-event` (prompts/2026-12-04-cap-on-listed-event, PROMPT.md) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §§2.1 to 2.3 are on paper, passed by review 49; §2.5 and
`lean/Workspace/Deference/Contrib/ExposureGate.lean` are the finite form, with finite types of
observations, acts, models and bookkeeping states and a horizon `T` at which exposure is the
indicator of the event. A limit in `T` needs exposure at horizon `T` non-decreasing in `T`,
which extension-closure gives, and a charge that covers the drift of the limiting exposure. The
bound given the executed record alone, an average over bookkeeping states, is also not in
Lean. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event`; `lean/Workspace/Deference/Contrib/ExposureGate.lean`.
*Consumed by:* item 186.
