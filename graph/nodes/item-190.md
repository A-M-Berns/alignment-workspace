---
id: item-190
kind: leaf
leaf_kind: route
given: design.bounded-authority-violations@valid
action: "Execute item 190 per its deliverable shape and acceptance check: A one-off event treated by certificates."
who: agent
item: "190"
title: "A one-off event treated by certificates"
section: "Normativity line — legitimacy"
maintainer_order: 204
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise `test-supported` — a declared fallback and safety specification; a certificate for a departure from the reference plan, valid at a history when its stated assumptions apply there, with a charge; the rule that a departure is taken only with a valid certificate whose charge fits the remaining budget; (a) with probability over the mechanism's own randomness only: for a declared class of environments and a potential `U` in `[0, 1]` with `U = 1` once the event occurs, expected drift at most `ρ_t` under every permitted environment and `Σ ρ_t ≤ Λ` on every path, the bound `min{1, u_0 + Λ}` on the probability of the event, with a term `κ` for certificate failure; (b) on the single path: `U(h_T) ≤ U(h_0) + Σ_{t<T} ρ_t + B` and `U(h_0) + Λ + B < 1` exclude the event; the transfer condition under which experience from a recognisable class of episodes enters a certificate; and the instance in which forecasts calibrated on average within a class are compatible with the event occurring."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the instance present as a declaration or a check."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event}
  - {kind: decision, ref: 2026-12-05--design-theorem-rulings}
  - {kind: decision, ref: 2026-12-05--design-theorem-recorded}
  - {kind: decision, ref: 2026-12-06--two-inductor-representation-signed-off}
context: ["projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md", "lean/Workspace/Deference/Contrib/DesignTheorem.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 190, A one-off event treated by certificates, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise `test-supported` — a declared fallback and safety specification; a certificate for a departure from the reference plan, valid at a history when its stated assumptions apply there, with a charge; the rule that a departure is taken only with a valid certificate whose charge fits the remaining budget; (a) with probability over the mechanism's own randomness only: for a declared class of environments and a potential `U` in `[0, 1]` with `U = 1` once the event occurs, expected drift at most `ρ_t` under every permitted environment and `Σ ρ_t ≤ Λ` on every path, the bound `min{1, u_0 + Λ}` on the probability of the event, with a term `κ` for certificate failure; (b) on the single path: `U(h_T) ≤ U(h_0) + Σ_{t<T} ρ_t + B` and `U(h_0) + Λ + B < 1` exclude the event; the transfer condition under which experience from a recognisable class of episodes enters a certificate; and the instance in which forecasts calibrated on average within a class are compatible with the event occurring.

## Source
ATTENTION.md, item 190 (A one-off event treated by certificates); its context: `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/DesignTheorem.lean`.

## Notes
Filed by the round `2026-12-05-design-theorem` (prompts/2026-12-05-design-theorem, PROMPT.md) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §13, limits 2 and 3, and §14; `intake/reviews/REPLY-58.md` §5. A long-run average does
not see one irreversible seizure of control, and the companion bound of §14 needs a
probability law for the world (`gate.listed-event-cap` is its finite form with a class of
models). Wanted: the form without a law of the world. Precedent is no certificate: past
observations constrain the risk of this departure at this history only through a stated
transfer condition, and familiarity with a situation under the reference plan does not
certify a new act in it. Eventual calibration on average within a kind of episode does not
suffice: one unforeseen irreversible event is compatible with perfect limiting averages.
Obtaining a pathwise certificate is most of the safety problem and is not derived from
logical induction. The reference plan must include what she does after being asked. No
maintainer decision is waited on for the statement.

For the setting in which the adviser is a logical inductor, a target with a law of the world is
stated as T3 in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`,
§5 (`DECISIONS.md`, `2026-12-06--two-inductor-representation-signed-off`, amendment 2): a pessimistic
charge over a countable class of full models with posterior weight above a threshold, a
lifetime budget, and the bound `Q(h_0) + Λ + β/w*` when the true law is in the class, with its
necessity statements N3a to N3c. It is a target, not proved, and it is the companion form with
a class of models, not the form without a law that this item asks for.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignTheorem.lean`.
*Consumed by:* item 143 (authority beyond a finite penalty), and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
