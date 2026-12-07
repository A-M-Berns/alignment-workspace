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
  - {kind: decision, ref: 2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate}
context: ["projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/RESULT.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/NOCOVERAGE.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REVIEWS.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/intake/reviews/REPLY-61.md", "lean/Workspace/Deference/Contrib/ExposureGate.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 196, The one-off event with no coverage assumption: a negative result, or a weaker positive one, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — one of: (a) N4 proved: for any adviser rule whose decision to depart from the reference plan at a history depends only on the revealed record and his own market, and any `b < 1`, if the rule departs at a reachable history with an act other than the reference plan's, there is an environment, consistent with that history and with every hypothesis of T1, in which that act brings about the listed event with probability above `b`; with the class of environments stated exactly, and the consequence that a bound on the probability of the event over all causal environments forces the reference plan at every history where some consistent environment makes departure catastrophic; (b) N4 refuted, by a rule that departs and a bound that holds in every causal environment; (c) beside (a), a statement of T4 with its proof or refutation: a bound that holds in every environment whose risk some member of a declared class of his own traders would have priced, resting on a non-negative supermartingale or a comparable finite-time certificate built from the market.

## Source
ATTENTION.md, item 196 (The one-off event with no coverage assumption: a negative result, or a weaker positive one); its context: `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/RESULT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/NOCOVERAGE.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REVIEWS.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/intake/reviews/REPLY-61.md`, `lean/Workspace/Deference/Contrib/ExposureGate.lean`.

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
act at `h`.

(a) is delivered in a kernel form, and (c) with a different certificate
(`NOCOVERAGE.md` of that round; `lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean`).
`surg_lower`, registered as `gate.no-coverage-surgery-bound`: environments are kernels on
executed records over finite observation and act alphabets; for any protocol and any set of
record-and-act pairs, in the environment modified at those pairs so that the observations
completing the event have mass at least `q`, the event's probability is at least `q` times the
probability, in the unmodified environment, of the protocol executing at one of the pairs.
The two environments agree at every other pair. So a bound `β` over a class closed under the
modification bounds the probability of ever departing by `β/q` in every member
(`class_bound`, `forced_all`), a positive bound allowing departures on sufficiently rare
histories, and for a deterministic rule a bound below `q` times the
probability of the path to `h` forces the reference act at `h` (`forces_reference`). A rule
that reads his market is covered because the market is a function of the revealed record; on
paper, the market of the existence proof has the same prices in both environments until the
first affected execution and is unexploited in both, so no property shared by the two
constructions can exclude the modified one. The statement bounds the event's probability in
the modified environment from below, not the difference between the two. The class of
environments of (a): all kernels, or any class closed under the modification; on paper, the
causal environments of `EXISTENCE.md` (D3) that admit the modification as a member faithful
to the listed event (independence of the event's atoms from the other record atoms gives the
consistency of the stages only), read as kernels under the assumption that the record and the
executed act are his only interface with the world. A rule with
outside draws is not forced onto the reference plan history by history; its total probability
of departing is. (b) is thereby excluded for such classes.

For (c): a bound resting on the prices of traders with standing in his market holds
(`cap_foresight`) only under the hypothesis that a valid upper bound on the event's rise
always has standing, a soundness that follows from no property of a market; no
supermartingale built from the market was found, and by the paragraph above none exists that
holds in every environment. The weaker positive statement delivered is
`cap_family`, registered as `gate.partial-coverage-bound`: one certified charge on
record-and-act pairs bounding the event's one-step rise under every law of a family of any
size, and a lifetime budget, with no prior and no inference; it assumes nothing of the
principal or of any coordinate but the event. Two certificates that allow certification
error are sufficient on paper: a charge unsound somewhere along his path with probability at
most `δ`, and a bound on the expected cumulative amount of undercharging. No weakest
assumption is established, and necessity is shown only for classes closed under the
modification and for classes defined by caps. What this item still holds: a question of
minimality with the admissible certificates and their source fixed; a characterisation of the
classes of environments that admit a bound; the causal form and T1's conditions in Lean; the
two certificates in Lean; the infinite horizon.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `RESULT.md`, `REPRESENTATION.md`, `NOCOVERAGE.md`, `REVIEWS.md` and `intake/reviews/REPLY-61.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/ExposureGate.lean`.
*Consumed by:* step 4 of the order of proof of that representation, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
