---
id: item-180
kind: leaf
leaf_kind: task
action: "Execute item 180 per its deliverable shape and acceptance check: A cap on a listed irreversible event: a gate with a lifetime budget against a reference policy."
who: agent
item: "180"
title: "A cap on a listed irreversible event: a gate with a lifetime budget against a reference policy"
section: "Normativity line — legitimacy"
maintainer_order: 193
difficulty: "open"
heading_notes: " — *answered by `gate.listed-event-cap`*"
project: normativity.legitimacy
dispatchable: false
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise `test-supported` — for a listed, observable, irreversible event: her exposure at a history, the probability that the event ever occurs under the reference policy from that history; the charge of a departure, the largest rise in expected exposure over a credible set of models; a gate that permits a departure only while the charges of his departures sum to at most a lifetime budget; the bound, under the truth and any gated policy, of the probability of the event by the exposure at the start plus the budget plus the chance that the truth leaves the credible set; the hypotheses made explicit (normalised prior weights, updating on the action-conditioned likelihoods of a non-anticipating policy, the gate an invariant that no instruction removes), each shown needed by an instance; and the instance in which the audit of `STATEMENT.md` §10 raises her risk relative to his intended act."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the audit's instance present as a declaration or a check."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration}
  - {kind: decision, ref: 2026-12-03--any-reference-policy}
  - {kind: decision, ref: 2026-12-03--reference-measurement-recorded}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event}
  - {kind: decision, ref: 2026-12-04--cap-on-listed-event-next}
  - {kind: decision, ref: 2026-12-04--cap-on-listed-event-recorded}
context: ["projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/intake/reviews/BRIEF-44.md", "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/intake/reviews/REPLY-44.md", "lean/Workspace/Deference/Contrib/ReferenceMeasurement.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 180, A cap on a listed irreversible event: a gate with a lifetime budget against a reference policy, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise `test-supported` — for a listed, observable, irreversible event: her exposure at a history, the probability that the event ever occurs under the reference policy from that history; the charge of a departure, the largest rise in expected exposure over a credible set of models; a gate that permits a departure only while the charges of his departures sum to at most a lifetime budget; the bound, under the truth and any gated policy, of the probability of the event by the exposure at the start plus the budget plus the chance that the truth leaves the credible set; the hypotheses made explicit (normalised prior weights, updating on the action-conditioned likelihoods of a non-anticipating policy, the gate an invariant that no instruction removes), each shown needed by an instance; and the instance in which the audit of `STATEMENT.md` §10 raises her risk relative to his intended act.

## Source
ATTENTION.md, item 180 (A cap on a listed irreversible event: a gate with a lifetime budget against a reference policy); its context: `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/intake/reviews/BRIEF-44.md`, `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/intake/reviews/REPLY-44.md`, `lean/Workspace/Deference/Contrib/ReferenceMeasurement.lean`.

## Notes
Filed by the follow-up of the round `2026-12-03-in-fact-calibration` (prompts/2026-12-03-in-fact-calibration, PROMPT-followup.md) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`intake/reviews/BRIEF-44.md` §3 and `REPLY-44.md` answer 3 of the round of 3 December. The
priced account bounds forecasts at a decision and net averages over a horizon; it bounds
nothing that accumulates. Delivered by the round `2026-12-04-cap-on-listed-event`
(`projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/STATEMENT.md`): her exposure, the charge of a
departure over a credible set, the gate with a lifetime budget, and the bound from the start
and from every later record, on paper for a countable class and an unbounded horizon and
kernel-checked in the finite form as `World.cap_from`, registered `gate.listed-event-cap`,
for any charge that is at least every credible model's expected rise in exposure. The
hypotheses with an instance each: normalised weights (`Necessity.unnormalised`, check
`hyp.normalised`), updating on the kernels at the executed acts (`hyp.executed`), the gate
holding whatever was observed (`hyp.instruction`); the audit's instance is
`Necessity.audit_raises_risk` and check `item180.audit`. Compliance and the grain of truth
are hypotheses of the theorem. It answers item 173 for a listed event only.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` and `CURRENT.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`, and `intake/reviews/BRIEF-44.md` and `REPLY-44.md` there; `lean/Workspace/Deference/Contrib/ReferenceMeasurement.lean`.
*Consumed by:* item 173, items 183 to 186, item 143 (authority beyond a finite penalty) and item 150.
