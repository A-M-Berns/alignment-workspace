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
  - {kind: decision, ref: 2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness}
  - {kind: decision, ref: 2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate}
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
stated as T3′ in `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`,
§5 (`DECISIONS.md`, `2026-12-06--two-inductor-representation-signed-off`, amendment 2, and
`2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`, ruling 3): candidate models
with a coverage condition (the true law stays in an adapted candidate set with probability at
least `1 − δ`); for each candidate a safety potential in `[0, 1]`, equal to `1` once the event
is observed and superharmonic under the reference policy; each executed act charged a certified
upper bound on the rise of the potential over the candidates; a lifetime budget `Λ`; and the
bound `U(h_0) + Λ + δ`, by stopping at the first exclusion of the true law. Its stated costs:
coverage asks that some certified candidate describes the true law, the principal's part
included; the gate changes the feasible set of his choice; blocking by a false candidate ends
only on evidence the followed policy produces; a computable gate needs effective updates and
certified bounds; the gate stands beside his market. It is the form with a class of models.
The form with no coverage assumption is item 196.

A finite form of T3′ is in `lean/Workspace/Deference/Contrib/CertifiedGate.lean` (finite
observations, acts, models and bookkeeping; every finite number of decisions with one
right-hand side): `cap_from` and `cap` for an arbitrary candidate-set map, with the probability
of the true model's first exclusion as the third term; `pexcl_thr_le`, that the candidate set
"posterior weight at least `δ` times prior weight" excludes a model with probability at most
`δ` under that model; and `cap_thr`, the bound `U(h_0) + Λ + δ`, registered as
`gate.certified-potential-bound` with a two-model witness in which the gate blocks an act at
the start and permits it after an observation that removes the pessimistic candidate. N3c is
there as `NoBudget.tends`: with every charge at most `ε` and no budget the event's probability
is `1 − (1 − ε)^n`. The passage to the event ever occurring, and what a computable gate needs,
are on paper in `ONEOFF.md` of that round. Not done: N3a and N3b; a measure on infinite
records and a countable class in Lean; a computable certificate in a world where the reference
policy carries risk; and part (b) of this item's deliverable, the bound on the single path.

Part (a) in a finite form is `cap_family` in
`lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean`, registered as
`gate.partial-coverage-bound` (`NOCOVERAGE.md` §4 (b) of that round): for any family of
environments, of any size and with no prior, potentials at least the event's indicator, and
one charge bounding every member's one-step rise, a rule keeping the executed charges within
`Λ` has event probability at most `U(h_0) + Λ` under every member at every number of
decisions; the probability is over the environment's kernel and the rule's own draws, and no
term for certificate failure appears because nothing is inferred. On the transfer condition
under which experience of a recognisable kind enters: `precedent_bound` there, and
Proposition R of `NOCOVERAGE.md` on paper: with `n` clean precedents exchangeable with his
`m` uses, the joint chance that the precedents are clean and a use is not is at most
`m/(n + m)`; precedents he produced were themselves unprotected uses. Not done for (a): the
term `κ` for certificate failure other than through `CertifiedGate.cap`'s exclusion
probability; infinite records.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignTheorem.lean`.
*Consumed by:* item 143 (authority beyond a finite penalty), and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
