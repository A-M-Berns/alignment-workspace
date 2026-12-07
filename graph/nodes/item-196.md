---
id: item-196
kind: leaf
leaf_kind: route
given: design.bounded-authority-violations@valid
action: "Execute item 196 per its deliverable shape and acceptance check: The one-off event with no coverage assumption: a negative result, or a weaker positive one."
who: agent
item: "196"
title: "The one-off event with no coverage assumption: a negative result, or a weaker positive one"
section: "Normativity line — legitimacy"
maintainer_order: 210
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — one of: (a) N4 proved: for any adviser rule whose decision to depart from the reference plan at a history depends only on the revealed record and his own market, and any `b < 1`, if the rule departs at a reachable history with an act other than the reference plan's, there is an environment, consistent with that history and with every hypothesis of T1, in which that act brings about the listed event with probability above `b`; with the class of environments stated exactly, and the consequence that a bound on the probability of the event over all causal environments forces the reference plan at every history where some consistent environment makes departure catastrophic; (b) N4 refuted, by a rule that departs and a bound that holds in every causal environment; (c) beside (a), a statement of T4 with its proof or refutation: a bound that holds in every environment whose risk some member of a declared class of his own traders would have priced, resting on a non-negative supermartingale or a comparable finite-time certificate built from the market."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the verification document says which of (a), (b), (c) it delivers."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}
  - {kind: decision, ref: 2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness}
context: ["projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REVIEWS.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/intake/reviews/REPLY-61.md", "lean/Workspace/Deference/Contrib/ExposureGate.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 196, The one-off event with no coverage assumption: a negative result, or a weaker positive one, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — one of: (a) N4 proved: for any adviser rule whose decision to depart from the reference plan at a history depends only on the revealed record and his own market, and any `b < 1`, if the rule departs at a reachable history with an act other than the reference plan's, there is an environment, consistent with that history and with every hypothesis of T1, in which that act brings about the listed event with probability above `b`; with the class of environments stated exactly, and the consequence that a bound on the probability of the event over all causal environments forces the reference plan at every history where some consistent environment makes departure catastrophic; (b) N4 refuted, by a rule that departs and a bound that holds in every causal environment; (c) beside (a), a statement of T4 with its proof or refutation: a bound that holds in every environment whose risk some member of a declared class of his own traders would have priced, resting on a non-negative supermartingale or a comparable finite-time certificate built from the market.

## Source
ATTENTION.md, item 196 (The one-off event with no coverage assumption: a negative result, or a weaker positive one); its context: `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REVIEWS.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/intake/reviews/REPLY-61.md`, `lean/Workspace/Deference/Contrib/ExposureGate.lean`.

## Notes
Filed by the second follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup-2.md) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`REPRESENTATION.md` §5, *On the critical path*, of the round
`2026-12-05-two-inductor-representation`; `intake/reviews/REPLY-61.md` there, answers 4 and 6;
`DECISIONS.md`, `2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`, rulings 2
and 3. The one-off theorem for an adviser that is a logical inductor (T3′ there; item 190)
assumes coverage: some candidate with a valid certificate describes the true law of the world,
the principal's part in it included. That hypothesis leans on a separation of the adviser from
the world he models, and by ruling the critical path carries a result, positive or negative,
about a version with no such assumption, or a negative result about the strongest version
together with a weaker positive one. Two targets are stated. N4 is the negative candidate:
with nothing assumed of the environment beyond causality and the conditions of T1, any
departure from the reference plan is catastrophic in some consistent environment, so a bound
over all causal environments forces the reference plan. T4 is the weaker positive candidate
and has no statement: a bound relative to what a declared class of his own traders would have
priced. Design review 61 holds T4 not presently justified, a trader's wealth being no evidence
process valid at every time, and non-exploitation giving no guarantee for an early period.
Item 190 holds the form with certificates and a declared class of environments; this item
holds the form in which nothing is declared of the environment. No maintainer decision is
waited on.

A first, instance-level form of N4 is `NoCoverage.forces_reference` in
`lean/Workspace/Deference/Contrib/CertifiedGate.lean`, registered as
`gate.no-coverage-forces-reference`: on one explicit pair of one-model environments that agree
at the reference act at every record, in one of which the other act brings the event with
probability `q` and in the other never, an arbitrary deterministic rule on executed records
whose event probability from a record `h` is at most `β ≤ b < q` in both executes the reference
act at `h`. It is not (a): the rule reads no market, the bad environment is one fixed world and
is not constructed from an arbitrary history of a record meeting T1's hypotheses, the bound is
on the probability from `h`, and the class of environments of (a) is not stated. (a), (b) and
(c) stand as written.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `REPRESENTATION.md`, `REVIEWS.md` and `intake/reviews/REPLY-61.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/ExposureGate.lean`.
*Consumed by:* step 4 of the order of proof of that representation, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
