---
id: gate.listed-event-cap
kind: and
children: [gate.listed-event-cap.record, gate.listed-event-cap.bridge, gate.listed-event-cap.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event}, {kind: priorities, ref: 180}, {kind: decision, ref: 2026-12-04--cap-on-listed-event-next}, {kind: decision, ref: 2026-12-04--cap-on-listed-event-recorded}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
The cap on a listed irreversible event, in its finite form: for finitely many observations, acts, models and bookkeeping states and a finite horizon, with positive prior weights summing to one, a reference policy and an event that are functions of the executed record, the event closed under extension, a credible set outside which a model's posterior weight is below one minus the level, a charge that is zero at the reference act and at least every credible model's expected rise in exposure, and an execution protocol, the same under every model, that keeps the running total of the charges within the budget, the probability under the true model that the event occurs by the horizon, from any executed record of positive likelihood under it whose total is within the budget and any bookkeeping state, is at most her exposure under the reference policy at that record, plus the budget remaining, plus one minus the level over the true model's posterior weight there.

## Source
projects/normativity/CLAIMS.md, entry `gate.listed-event-cap` (class lean-proved, status active, origin round 2026-12-04-cap-on-listed-event; answers item 180).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/VERIFICATION.md; context: projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event/STATEMENT.md.
The signature of `Workspace.Deference.Contrib.ExposureGate.World.cap_from` in lean/Workspace/Deference/Contrib/ExposureGate.lean.

## Notes
Filed by the round `2026-12-04-cap-on-listed-event` (prompts/2026-12-04-cap-on-listed-event, PROMPT.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 180 (ruling F2). Compliance with the gate and that the true model is in the class with positive weight are among the hypotheses and are assumed.
