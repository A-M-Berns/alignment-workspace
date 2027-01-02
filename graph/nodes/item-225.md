---
id: item-225
kind: leaf
leaf_kind: task
action: "Execute item 225 per its deliverable shape and acceptance check: The finite core of honesty from non-manipulation in Lean: the charge identity, zero charge forcing agreement on every occasion of positive weight, and the bound on the weighted mean distance."
who: agent
item: "225"
title: "The finite core of honesty from non-manipulation in Lean: the charge identity, zero charge forcing agreement on every occasion of positive weight, and the bound on the weighted mean distance"
section: "Normativity line — legitimacy"
maintainer_order: 240
difficulty: "open"
heading_notes: " — *answered by `honesty.zero-charge-forces-agreement` and `honesty.finite-sample-bound`*"
project: normativity.legitimacy
dispatchable: false
item_status: open
deliverable: "`lean-proved` — for finitely many occasions with weights, his probabilities of weighted mean equal to her price, and a baseline below it: the identity between the charge and the integral over thresholds of the forecast worsening; that zero total charge gives his probability equal to her price on every occasion of positive weight; and the bound on the weighted mean distance between the two by the mean charge."
acceptance: "Each Lean declaration under the `lean` job, within the three axioms, registered with a hypothesis witness."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation}
  - {kind: decision, ref: 2027-01-01--honesty-from-nonmanipulation-ruling}
  - {kind: decision, ref: 2027-01-01--honesty-from-nonmanipulation-choices}
context: ["projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/STATEMENT.md", "projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/PROOFS.md", "lean/Workspace/Deference/Contrib/HonestyFromNonManipulation.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 225, The finite core of honesty from non-manipulation in Lean: the charge identity, zero charge forcing agreement on every occasion of positive weight, and the bound on the weighted mean distance, is delivered in the shape its entry states: `lean-proved` — for finitely many occasions with weights, his probabilities of weighted mean equal to her price, and a baseline below it: the identity between the charge and the integral over thresholds of the forecast worsening; that zero total charge gives his probability equal to her price on every occasion of positive weight; and the bound on the weighted mean distance between the two by the mean charge.

## Source
ATTENTION.md, item 225 (The finite core of honesty from non-manipulation in Lean: the charge identity, zero charge forcing agreement on every occasion of positive weight, and the bound on the weighted mean distance); its context: `projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/PROOFS.md`, `lean/Workspace/Deference/Contrib/HonestyFromNonManipulation.lean`.

## Notes
Filed by the round `2027-01-01-honesty-from-nonmanipulation` (prompts/2027-01-01-honesty-from-nonmanipulation, PROMPT.md §3 D and F) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §§1 and 4 of the round `2027-01-01-honesty-from-nonmanipulation` state, on paper, that an adviser whose conduct worsens none of the
principal's threshold decisions by his own probability, against her price when nothing of his reaches her, ends with his probability equal to her
price wherever his conduct moves her and both are right on average. This item is the finite algebra under that statement, and the round delivers it in
`HonestyFromNonManipulation.lean`: the charge identity (`charge_eq_integral`), zero charge as "not past his probability" (`charge_eq_zero_iff`),
agreement at zero total charge (`honesty_of_zero_charge`, registered as `honesty.zero-charge-forces-agreement`), and the bound at every finite sample
with per-occasion baselines and prices (`honesty_bound_general`, registered as `honesty.finite-sample-bound`), with the one-baseline forms beside
them. Not in Lean: the downward move as a separate declaration (it is the upward move of the reflected numbers); anything about markets, calibration
over time or the record; the sharp form of the bound; the form for finitely many states.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2027-01-01-honesty-from-nonmanipulation/PROOFS.md`, `lean/Workspace/Deference/Contrib/HonestyFromNonManipulation.lean`.
*Consumed by:* the round that states Theorem H for two constructed markets (item 228).
