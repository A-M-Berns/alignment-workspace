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
deliverable: "A verification document with exact models under `tests/run.py`, and `lean-proved` statements where they are in Lean — for Lemma 2 of `FRONTIER.md` §1 of the round `2026-12-25-nonmanipulation-statement` (with exploration, no fixed act does better on a class her traders pick out): (a) for the hypothesis (N2), that each of her action values has vanishing signed mean error over the takes of its act at which her securities recommended another act, or its weaker form (N2′) over the takes that were her recommendation: a named listed family of traders, with weights that are features of the day's prices in the sense of `WeightedBet.weighted_unbiased`, whose non-exploitation gives it or a form of it sufficient for the lemma, or a market unexploited by every such trader in which the lemma's conclusion fails; (b) the conclusion in plain averages for a rate of exploring that tends to zero on the class: a condition on the family of classes under which it holds, or a market meeting (N1) and (N2) on every class of a named family in which it fails; (c) the lemma at sequence level in Lean, from hypotheses on indicator sequences in the manner of `InductorUseful.Explorer.useful`, and the step from an outside draw to those hypotheses on paper or in Lean; (d) what remains of the lemma where the world reads her prices (the hypothesis (Fix) fails), against the public sources of `RELATED.md` work 22."
acceptance: "Each exact instance under `tests/run.py`; each Lean declaration audits to the three axioms and is registered with a hypothesis witness; the verification document says which of (a) to (d) it delivers, names the trader family each proof lists, and marks a property got by listing one more trader as a provisional form."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement}
  - {kind: decision, ref: 2026-12-29--decomposition-theorem-securities-design}
  - {kind: decision, ref: 2026-12-29--decomposition-theorem-securities-choices}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act}
  - {kind: decision, ref: 2026-12-31--advised-judgment-choices}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation}
  - {kind: decision, ref: 2027-01-01--honesty-from-nonmanipulation-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/FRONTIER.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/PROOFS.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/RELATED.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/run.py", "lean/Workspace/Deference/Contrib/InductorUseful.lean", "lean/Workspace/Deference/Contrib/WeightedBet.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 2
---
## Statement
Item 219, A principal who chooses by her own expected-value securities with exploration: the traders that make her securities right on the takes that were not her choice, the comparison with a fixed act at a vanishing rate of exploring, and the lemma in Lean, is delivered in the shape its entry states: A verification document with exact models under `tests/run.py`, and `lean-proved` statements where they are in Lean — for Lemma 2 of `FRONTIER.md` §1 of the round `2026-12-25-nonmanipulation-statement` (with exploration, no fixed act does better on a class her traders pick out): (a) for the hypothesis (N2), that each of her action values has vanishing signed mean error over the takes of its act at which her securities recommended another act, or its weaker form (N2′) over the takes that were her recommendation: a named listed family of traders, with weights that are features of the day's prices in the sense of `WeightedBet.weighted_unbiased`, whose non-exploitation gives it or a form of it sufficient for the lemma, or a market unexploited by every such trader in which the lemma's conclusion fails; (b) the conclusion in plain averages for a rate of exploring that tends to zero on the class: a condition on the family of classes under which it holds, or a market meeting (N1) and (N2) on every class of a named family in which it fails; (c) the lemma at sequence level in Lean, from hypotheses on indicator sequences in the manner of `InductorUseful.Explorer.useful`, and the step from an outside draw to those hypotheses on paper or in Lean; (d) what remains of the lemma where the world reads her prices (the hypothesis (Fix) fails), against the public sources of `RELATED.md` work 22.

## Source
ATTENTION.md, item 219 (Her decision theory: the hypothesis on takes that were not her choice, a vanishing rate, Lean); its context: `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/FRONTIER.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/PROOFS.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/RELATED.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/run.py`, `lean/Workspace/Deference/Contrib/InductorUseful.lean`, `lean/Workspace/Deference/Contrib/WeightedBet.lean`.

## Notes
Filed by the round `2026-12-25-nonmanipulation-statement`, third follow-up (prompts/2026-12-25-nonmanipulation-statement, PROMPT-followup-3.md §4 E: items for whatever the page leaves as targets) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`FRONTIER.md` §1, `STATEMENT.md` §6 and `PROOFS.md` §7 of the round `2026-12-25-nonmanipulation-statement`. Lemma 2 says that a principal who takes the act whose expected-value security is highest, and
explores uniformly at a constant positive rate on a class of occasions her traders pick out, does on that class as
well as each fixed act, less the rate times one minus the reciprocal of the number of acts. It is proved
on paper from four hypotheses. Two are about her draw and the world. One is the merged calibration lemma
for her securities. The fourth, that each security is right on average over the takes at which it was not her choice (or, in a weaker form that suffices, over the takes at which it was), is read from the day's prices by a hard comparison, which is not a feature of prices in the
pinned library: it is a hypothesis, and an exact instance shows the lemma fails without it (she earns
`7/10`, a fixed act `17/18`). At a vanishing rate the lemma gives the comparison only in averages
weighted by her rate, and an exact instance has the plain average of a fixed act's reward move between `1/4` and `3/4` against her `1/2`. The first route to the hypothesis of the page's conditional proposition (§6) rests on the lemma. No maintainer decision is waited on. Nothing is delivered beyond the paper proof and the instances.

**What the round `2026-12-30-advised-judgment-and-act` settles and leaves** (`STATEMENT.md` §§5.2, 8, 11 and `PROOFS.md` §§5, 8, 14 there). Under the
lemma's hypotheses the residue of her regret, the error of her values on the act they recommended less their error on the act she took, averages to
zero on the class, and the gap by her own values to at most the lemma's allowance. At every horizon the residue is the error of her values on the
recommended act, on the plain average, less their error on the takes: the second is the merged calibration lemma for her market, and the first, about
the recommended act where she did not take it, is of the kind of the underived hypothesis. An exact limiting instance has the security of an act right
over its takes while the takes that were her recommendation err, and she earns one tenth against one half for a fixed act. A stake that is one fixed
continuous function of the prices sees nothing in it; a stake that depends on the day does; and a fixed stake has unbounded expected total profit when
the gaps between her two prices are not summable. Whether a market unexploited by its traders can produce that instance is open, so it is not shown
that the underived hypothesis cannot be derived. For a rule that takes each act with a probability bounded below, the conclusion of the merged
weighted lemma, with the weight the bound over her probability, gives the comparison with each fixed act up to the softness of the rule, with no hard
comparison (Lemma C, on paper). Left: part (a), with that open question; that conclusion for her market (item 224); parts (b) to (d).


The round `2027-01-01-honesty-from-nonmanipulation` bears on this item at one point (`STATEMENT.md` §3, the row (Dir), and §4): its Theorem H needs
her price right on average on the two parts of a class cut by the direction of her own move, a class cut out by a hard comparison of her own price,
which is of the kind this item holds open. It is a named hypothesis there and is not derived.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `FRONTIER.md` (§1), `STATEMENT.md` (§6), `PROOFS.md` (§7), `RELATED.md` (§6) and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `InductorUseful.lean` and `WeightedBet.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
