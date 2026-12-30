---
id: item-216
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 216 per its deliverable shape and acceptance check: The finite statements of the decomposition theorem in Lean: incentive, the largest menu on which no objective has a harmful maximiser, the guard at his information, the three-term identity, and what a narrower family protects."
who: agent
item: "216"
title: "The finite statements of the decomposition theorem in Lean: incentive, the largest menu on which no objective has a harmful maximiser, the guard at his information, the three-term identity, and what a narrower family protects"
section: "Normativity line — legitimacy"
maintainer_order: 230
difficulty: "substantial"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "Lean declarations in a contribution namespace, class `lean-proved`, each with an inhabitation witness — over a finite grid and laws with rational weights: (a) Theorem I1 of `PROOFS.md` §2 (on a convex set of laws an expected objective carries no incentive to harm a decision iff it is a constant minus a non-negative multiple of the decision's regret) and its form for a fixed prior; (b) Theorem I2 (b) on the laws with a fixed prior; (c) Proposition G1 from `TrustPreservation.mixture_two`, and Proposition G2; (d) Proposition G3: under the factorisation hypothesis, zero charge iff the quantile coupling keeps the reading of her price between the reference's and his probability; (e) Proposition G4; (f) the identity of Proposition D, and the identity between the two readings of Proposition Inv with its form in expectation under (NI); (g) the statement on what a narrower family protects (`FRONTIER.md` §3) by a finite Farkas lemma."
acceptance: "Each declaration under the `lean` job, sorry-free, within the three axioms, with `#print axioms` and an inhabitation witness; a table mapping each declaration to its statement in `PROOFS.md` or `FRONTIER.md` and saying which of (a) to (g) is delivered; registration of the headline declarations in the line's claims registry in the same pull request."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement}
  - {kind: decision, ref: 2026-12-29--decomposition-theorem-rulings}
  - {kind: decision, ref: 2026-12-29--decomposition-theorem-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/PROOFS.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/FRONTIER.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/run.py", "lean/Workspace/Deference/Contrib/TrustPreservation.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 4
---
## Statement
Item 216, The finite statements of the decomposition theorem in Lean: incentive, the largest menu on which no objective has a harmful maximiser, the guard at his information, the three-term identity, and what a narrower family protects, is delivered in the shape its entry states: Lean declarations in a contribution namespace, class `lean-proved`, each with an inhabitation witness — over a finite grid and laws with rational weights: (a) Theorem I1 of `PROOFS.md` §2 (on a convex set of laws an expected objective carries no incentive to harm a decision iff it is a constant minus a non-negative multiple of the decision's regret) and its form for a fixed prior; (b) Theorem I2 (b) on the laws with a fixed prior; (c) Proposition G1 from `TrustPreservation.mixture_two`, and Proposition G2; (d) Proposition G3: under the factorisation hypothesis, zero charge iff the quantile coupling keeps the reading of her price between the reference's and his probability; (e) Proposition G4; (f) the identity of Proposition D, and the identity between the two readings of Proposition Inv with its form in expectation under (NI); (g) the statement on what a narrower family protects (`FRONTIER.md` §3) by a finite Farkas lemma.

## Source
ATTENTION.md, item 216 (A Lean port of the new finite statements); its context: `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/PROOFS.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/FRONTIER.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/run.py`, `lean/Workspace/Deference/Contrib/TrustPreservation.lean`.

## Notes
Filed by the round `2026-12-25-nonmanipulation-statement`, first follow-up (prompts/2026-12-25-nonmanipulation-statement, PROMPT-followup.md §3 F: new items within the round's scope) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`PROOFS.md` §§2, 4 and 6 and `FRONTIER.md` §3 of the round `2026-12-25-nonmanipulation-statement`. The statements new on
the page are finite and elementary: two theorems on which objectives carry an incentive to harm her
decisions, the characterisation of zero charge and the largest menu on which no objective has a harmful maximiser, the guard at his information
as a coupling, the comparison of the guard's two moments, the three-term identity for her damage with
the identity between the two readings of an occasion of pressure, and what a narrower family protects. They are proved on paper; an outside review read the proofs for correctness before their correction,
and not the identity between the two readings; `run.py` tests several exhaustively on small grids. The representation they rest on is already in Lean
(`TrustPreservation.mixture`, `mixture_two`, `regret_proper`). No maintainer decision is waited on.
Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `PROOFS.md` (§§1, 2, 4, 6), `FRONTIER.md` (§3), `STATEMENT.md` (§§4, 5) and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `lean/Workspace/Deference/Contrib/TrustPreservation.lean`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
