---
id: item-215
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 215 per its deliverable shape and acceptance check: Line V of the decomposition theorem for an approval whose downside varies in severity and for a shutdown decision."
who: agent
item: "215"
title: "Line V of the decomposition theorem for an approval whose downside varies in severity and for a shutdown decision"
section: "Normativity line — legitimacy"
maintainer_order: 229
difficulty: "open research"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "A verification document, with exact models under `tests/run.py` and `lean-proved` statements where they are in Lean — (a) which decisions about a plan of his are covered decisions on one protected binary question, with the exact instance of an approval worth `1/2` or `-49` at the same probability of the protected fact as one that is not; (b) an extension of the family (a question with more than two answers, by `REFVALUE.md` §10, or a protected question for each level of severity) under which the conclusion of Theorem V of `STATEMENT.md` §§3, 4 holds for the graded approval, with its inputs and their four answers, or an instance showing that no finite family of binary questions gives it; (c) the shutdown decision: what the question is, when it settles, whether its answer is invariant under the coin, and either the conclusion of Theorem V for it or the hypothesis that fails; (d) what the cap on a listed event gives for such a decision taken once (`COMPANION.md` §4, point 4)."
acceptance: "Each exact instance under `tests/run.py`; any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; the verification document says which of (a) to (d) it delivers and states, for each decision treated, the protected questions, their settlement and the selector."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement}
  - {kind: decision, ref: 2026-12-29--decomposition-theorem-rulings}
  - {kind: decision, ref: 2026-12-29--decomposition-theorem-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/PROOFS-LAWS.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/COMPANION.md", "projects/normativity/legitimacy/rounds/2026-12-07-principal-side/REFVALUE.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 2
---
## Statement
Item 215, Line V of the decomposition theorem for an approval whose downside varies in severity and for a shutdown decision, is delivered in the shape its entry states: A verification document, with exact models under `tests/run.py` and `lean-proved` statements where they are in Lean — (a) which decisions about a plan of his are covered decisions on one protected binary question, with the exact instance of an approval worth `1/2` or `-49` at the same probability of the protected fact as one that is not; (b) an extension of the family (a question with more than two answers, by `REFVALUE.md` §10, or a protected question for each level of severity) under which the conclusion of Theorem V of `STATEMENT.md` §§3, 4 holds for the graded approval, with its inputs and their four answers, or an instance showing that no finite family of binary questions gives it; (c) the shutdown decision: what the question is, when it settles, whether its answer is invariant under the coin, and either the conclusion of Theorem V for it or the hypothesis that fails; (d) what the cap on a listed event gives for such a decision taken once (`COMPANION.md` §4, point 4).

## Source
ATTENTION.md, item 215 (Line V for an approval with graded downside and for a shutdown decision); its context: `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/PROOFS-LAWS.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/COMPANION.md`, `projects/normativity/legitimacy/rounds/2026-12-07-principal-side/REFVALUE.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md`.

## Notes
Filed by the round `2026-12-25-nonmanipulation-statement`, first follow-up (prompts/2026-12-25-nonmanipulation-statement, PROMPT-followup.md §3 F: new items within the round's scope) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §4 of the round `2026-12-25-nonmanipulation-statement`. Theorem V has two routes. By
the comparison accounts (`PROOFS-LAWS.md` §7) it is for a covered decision: a finite decision whose
payoff turns on one protected yes-or-no question that settles, taken from her report by a declared
selector; an approval whose downside varies in severity is not one (at the same probability of the
protected fact it is worth `1/2` or `-49`; `run.py`), and neither is a shutdown decision. By the
page's Lemma 2 it is for any finite decision she faces with a settled reward, against every rule of
what he publishes, given that she chooses by her own action values with exploration and that no
listed trader exploits them: the graded approval is then covered against rules of his published
price, and of the severity too where he publishes it. Not done: (a) and (b) of the deliverable as
checked models; the hypotheses of Lemma 2 for such a decision (item 219); the shutdown decision,
which is one decision and not a long run. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§1, 4, 8), `PROOFS-LAWS.md` (§7) and `COMPANION.md` (§4) in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `REFVALUE.md` (§10) in `projects/normativity/legitimacy/rounds/2026-12-07-principal-side`; `TRUST.md` (§2, coverage) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
