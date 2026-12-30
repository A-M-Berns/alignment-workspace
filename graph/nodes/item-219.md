---
id: item-219
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 219 per its deliverable shape and acceptance check: A principal who chooses by her own expected-value securities with exploration: the traders that make her securities right on the takes that were not her choice, the comparison with a fixed act at a vanishing rate of exploring, and the lemma in Lean."
who: agent
item: "219"
title: "A principal who chooses by her own expected-value securities with exploration: the traders that make her securities right on the takes that were not her choice, the comparison with a fixed act at a vanishing rate of exploring, and the lemma in Lean"
section: "Normativity line — legitimacy"
maintainer_order: 233
difficulty: "open research"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "A verification document with exact models under `tests/run.py`, and `lean-proved` statements where they are in Lean — for Lemma 2 of `STATEMENT.md` §1 of the round `2026-12-25-nonmanipulation-statement` (with exploration, no fixed act does better on a class her traders pick out): (a) for the hypothesis (N2), that each of her action values has vanishing signed mean error over the takes of its act at which her securities recommended another act: a named listed family of traders, with weights that are features of the day's prices in the sense of `WeightedBet.weighted_unbiased`, whose non-exploitation gives it or a form of it sufficient for the lemma, or a market unexploited by every such trader in which the lemma's conclusion fails; (b) the conclusion in plain averages for a rate of exploring that tends to zero on the class: a condition on the family of classes under which it holds, or a market meeting (N1) and (N2) on every class of a named family in which it fails; (c) the lemma at sequence level in Lean, from hypotheses on indicator sequences in the manner of `InductorUseful.Explorer.useful`, and the step from an outside draw to those hypotheses on paper or in Lean; (d) what remains of the lemma where the world reads her prices (the hypothesis (Fix) fails), against the public sources of `RELATED.md` work 22."
acceptance: "Each exact instance under `tests/run.py`; each Lean declaration audits to the three axioms and is registered with a hypothesis witness; the verification document says which of (a) to (d) it delivers, names the trader family each proof lists, and marks a property got by listing one more trader as a provisional form."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement}
  - {kind: decision, ref: 2026-12-29--decomposition-theorem-securities-design}
  - {kind: decision, ref: 2026-12-29--decomposition-theorem-securities-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/PROOFS.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/RELATED.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/run.py", "lean/Workspace/Deference/Contrib/InductorUseful.lean", "lean/Workspace/Deference/Contrib/WeightedBet.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 219, A principal who chooses by her own expected-value securities with exploration: the traders that make her securities right on the takes that were not her choice, the comparison with a fixed act at a vanishing rate of exploring, and the lemma in Lean, is delivered in the shape its entry states: A verification document with exact models under `tests/run.py`, and `lean-proved` statements where they are in Lean — for Lemma 2 of `STATEMENT.md` §1 of the round `2026-12-25-nonmanipulation-statement` (with exploration, no fixed act does better on a class her traders pick out): (a) for the hypothesis (N2), that each of her action values has vanishing signed mean error over the takes of its act at which her securities recommended another act: a named listed family of traders, with weights that are features of the day's prices in the sense of `WeightedBet.weighted_unbiased`, whose non-exploitation gives it or a form of it sufficient for the lemma, or a market unexploited by every such trader in which the lemma's conclusion fails; (b) the conclusion in plain averages for a rate of exploring that tends to zero on the class: a condition on the family of classes under which it holds, or a market meeting (N1) and (N2) on every class of a named family in which it fails; (c) the lemma at sequence level in Lean, from hypotheses on indicator sequences in the manner of `InductorUseful.Explorer.useful`, and the step from an outside draw to those hypotheses on paper or in Lean; (d) what remains of the lemma where the world reads her prices (the hypothesis (Fix) fails), against the public sources of `RELATED.md` work 22.

## Source
ATTENTION.md, item 219 (Her decision theory: the hypothesis on takes that were not her choice, a vanishing rate, Lean); its context: `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/PROOFS.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/RELATED.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/run.py`, `lean/Workspace/Deference/Contrib/InductorUseful.lean`, `lean/Workspace/Deference/Contrib/WeightedBet.lean`.

## Notes
Filed by the round `2026-12-25-nonmanipulation-statement`, third follow-up (prompts/2026-12-25-nonmanipulation-statement, PROMPT-followup-3.md §4 E: items for whatever the page leaves as targets) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §§1 and 4 and `PROOFS.md` §3 of the round `2026-12-25-nonmanipulation-statement`. The page's
second lemma says that a principal who takes the act whose expected-value security is highest, and
explores uniformly at a constant rate on a class of occasions her traders pick out, does on that class as
well as each fixed act, less the rate times one minus the reciprocal of the number of acts. It is proved
on paper from four hypotheses. Two are about her draw and the world. One is the merged calibration lemma
for her securities. The fourth, that each security is right on average over the takes at which it was not
her choice, is read from the day's prices by a hard comparison, which is not a feature of prices in the
pinned library: it is a hypothesis, and an exact instance shows the lemma fails without it (she earns
`7/10`, a fixed act `17/18`). At a vanishing rate the lemma gives the comparison only in averages
weighted by her rate, and an exact instance has the plain average fail (`3/4` against `1/2`). Line V of
the page rests on the lemma. No maintainer decision is waited on. Nothing is delivered beyond the paper
proof and the two instances.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§1, 2, 4), `PROOFS.md` (§§3, 6), `RELATED.md` (§6) and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `InductorUseful.lean` and `WeightedBet.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
