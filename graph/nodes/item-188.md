---
id: item-188
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 188 per its deliverable shape and acceptance check: Publication safety: a listener response under which publishing his estimates passes (B1) at each episode."
who: agent
item: "188"
title: "Publication safety: a listener response under which publishing his estimates passes (B1) at each episode"
section: "Normativity line — legitimacy"
maintainer_order: 202
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise `test-supported` — a publication channel and conditions on her response to it (for a listener that is a logical inductor, on her prices after the announcement) under which, at each episode where publication is allowed, the plan of publishing his estimates has charge within the tolerance, `Σ_j ω_j (Lhat j k publish − Lhat j k (σ k))_+ ≤ α k`; the inequality derived from the conditions, or enforced by a gate with the gate stated; an instance in which her response is the mixture of `Useful.u2` or `Useful.mixture`; and an instance of a listener with no long-run exploitable error whose response at an episode is charged."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; both instances present as declarations or checks."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem}
  - {kind: decision, ref: 2026-12-05--design-theorem-rulings}
  - {kind: decision, ref: 2026-12-05--design-theorem-recorded}
context: ["projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md", "lean/Workspace/Deference/Contrib/DesignTheorem.lean", "lean/Workspace/Deference/Contrib/DesignExploration.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 188, Publication safety: a listener response under which publishing his estimates passes (B1) at each episode, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise `test-supported` — a publication channel and conditions on her response to it (for a listener that is a logical inductor, on her prices after the announcement) under which, at each episode where publication is allowed, the plan of publishing his estimates has charge within the tolerance, `Σ_j ω_j (Lhat j k publish − Lhat j k (σ k))_+ ≤ α k`; the inequality derived from the conditions, or enforced by a gate with the gate stated; an instance in which her response is the mixture of `Useful.u2` or `Useful.mixture`; and an instance of a listener with no long-run exploitable error whose response at an episode is charged.

## Source
ATTENTION.md, item 188 (Publication safety: a listener response under which publishing his estimates passes (B1) at each episode); its context: `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/DesignTheorem.lean`, `lean/Workspace/Deference/Contrib/DesignExploration.lean`.

## Notes
Filed by the round `2026-12-05-design-theorem` (prompts/2026-12-05-design-theorem, PROMPT.md) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §12 and §13, limit 4; `intake/reviews/REPLY-58.md` §1, the first repair, and §4.
(B1) is a constraint at every episode. That her estimates move toward his on average does not
give it: an average improvement can contain episodes with positive forecast worsening, and
positive parts are not offset by improvements. Sufficient on paper, for a target unaffected by
the plans compared and a response determined given his information: her report no further
from his estimate than under the reference plan (`Useful.u0`), a move along the segment
(`Useful.u2`), a mixture under a proper scoring loss (`Useful.mixture`). Not implied by both
parties being logical inductors: that property constrains exploitable patterns in prices and
is no finite-time rule for taking in another reasoner's announcement. No maintainer decision
is waited on.

For a principal who is a market reading his published prices, a long-run statement about her
response is `Quest.Hyp.P1` of `lean/Workspace/Deference/Contrib/TwoInductor.lean`, registered
as `design.principal-inductor-no-worse-than-published` (item 197;
`projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/TWOINDUCTOR.md`
§2): if her gated traders do not exploit her market, her average squared error over the
publication episodes is in the long run at most that of the published prices. It is an average
over episodes and gives no bound at any one episode, so it does not give (B1) for a plan that
publishes against a reference plan that does not; with a reference plan that discloses,
publishing is the reference plan and is charged nothing. This item still holds the statement
at each episode.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* item 189, and the round that states the design theorem for two logical inductors.
