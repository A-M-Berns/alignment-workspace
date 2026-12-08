---
id: item-206
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 206 per its deliverable shape and acceptance check: Additions to her record for a principal who is a market: the self-comparison account and her protected losses against her own under the reference plan."
who: agent
item: "206"
title: "Additions to her record for a principal who is a market: the self-comparison account and her protected losses against her own under the reference plan"
section: "Normativity line — legitimacy"
maintainer_order: 220
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a proof in a verification document — against `Workspace.Deference.Contrib.FirmOverTraders`: (a) the fixed point of the round's Proposition S5: the stripped process, a family of traders parametrised by a market oracle, the stabilisation of the iterated markets on every process and day, and a family that contains the self-comparison accounts and whose market is the oracle those accounts call, with its causality, and an emitter identifying those traders with the comparison accounts of the principal's-side round; (b) Theorem S6 at sequence level: from non-exploitation by the self-comparison accounts, the pointwise inequality of the randomised report and equal long-run averages of an assignment-invariant quantity over the two samples, the bound on her protected losses under a pure addition against her own under the reference plan; (c) prefix invariance (the record with the stretch's additions removed and its start marker replaced equals the reference record through each reading day): a removal, or a weaker hypothesis that suffices, or a sharper instance of its necessity than the one of a fact arriving a day earlier; (d) for a class of rules with stated resources, a rule that does as well as her market on the reference stretches, or an instance in which none does; or a refutation of S5 or of S6."
acceptance: "Every Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact instance under `tests/run.py`; the verification document says which of (a) to (d) it delivers and, for S5 and S6, whether each is now a declaration, a proof read by someone outside the round, or refuted."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-existence}
  - {kind: decision, ref: 2026-12-07--sincere-publication-rulings}
  - {kind: decision, ref: 2026-12-07--existence-followup-choices}
  - {kind: decision, ref: 2026-12-07--admission-and-self-comparison-adopted}
  - {kind: decision, ref: 2026-12-07--existence-second-followup-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-07-existence/SINCERE.md", "projects/normativity/legitimacy/rounds/2026-12-07-existence/MEMBERSHIP.md", "projects/normativity/legitimacy/rounds/2026-12-07-principal-side/REFVALUE.md", "projects/normativity/legitimacy/rounds/2026-12-07-principal-side/FIT.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md", "projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md", "lean/Workspace/Deference/Contrib/FirmOverTraders.lean", "lean/Workspace/Deference/Contrib/TwoInductor.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 206, Additions to her record for a principal who is a market: the self-comparison account and her protected losses against her own under the reference plan, is delivered in the shape its entry states: Lean declarations for the fixed point that puts a self-comparison account in the list of her market, the bound it gives on her protected losses under a plan that only adds entries of a recognisable form to her record, and either a necessity instance or a removal for each hypothesis the bound uses about her record.

## Source
ATTENTION.md, item 206 (Additions to her record for a principal who is a market: the self-comparison account and her protected losses against her own under the reference plan); its context: `projects/normativity/legitimacy/rounds/2026-12-07-existence/SINCERE.md`, `projects/normativity/legitimacy/rounds/2026-12-07-existence/MEMBERSHIP.md`, `projects/normativity/legitimacy/rounds/2026-12-07-principal-side/REFVALUE.md`, `projects/normativity/legitimacy/rounds/2026-12-07-principal-side/FIT.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/TRUST.md`, `lean/Workspace/Deference/Contrib/FirmOverTraders.lean`, `lean/Workspace/Deference/Contrib/TwoInductor.lean`.

## Notes
Filed by the first follow-up of the round `2026-12-07-existence` (prompts/2026-12-07-existence, PROMPT-followup.md) under the dispatch's scope grant (its §2, D: a new item for sincere publication for a principal who is a logical inductor); the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`DECISIONS.md`, `2026-12-07--sincere-publication-rulings`, rule 2, asks for a statement that
sincerely publishing what he believes cannot worsen her judgment in the long run, derived from
how she reasons when she is a market. `SINCERE.md` of the round `2026-12-07-existence`, as
corrected after outside review 73, proves on paper something narrower. Against the specified
rules with their comparison accounts on the occasions of publication, and against
assignment-blind rules on the reference stretches, a long-run bound follows from
non-exploitation of her market by named traders (Theorems S1 and S2). Against her own judgment
on the reference stretches it does not follow from reception and the fixed-act accounts
(Instance D, a stipulated market sequence). With **self-comparison accounts** in her list, a
declared design principle for an artificial principal, Proposition S5 gives a market that
holds them, in the class `FirmOverTraders.exists_coupled_run` covers, by an induction on the
number of publication starts in the record that uses `states_congr`; and Theorem S6 bounds, on
the declared randomised samples in the long run, the weighted sum of the amounts by which her
protected endpoint losses under an addition exceed her own under the reference plan by
`w_max |Q| / (2G)`, for additions whose removal reproduces her entire reference record through
each reading day (prefix invariance) and leaves the protected answers unchanged. Both are
proofs on paper that nobody outside has read since their correction; the emitter identifying
S5's traders with the comparison accounts is owed. The statements do not use that a number is
his price. They bound nothing at an episode, and they are not a statement that he forecasts no
harm: such plans are admitted only through his forecast test
(`2026-12-07--admission-and-self-comparison-adopted`), and whether his forecasts of an untried
one ever fall below the tolerance is open. This item is S5 and S6 as declarations, the
emitter, prefix invariance removed or weakened or its necessity sharpened, and the question of
a rule within stated resources. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `SINCERE.md` (§§2 to 4) and `MEMBERSHIP.md` (§1) in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-existence`; `REFVALUE.md` (§§2, 3) and `FIT.md` in `projects/normativity/legitimacy/rounds/2026-12-07-principal-side`; `COMPOSITION.md` §8 and `TRUST.md` §2 in `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/FirmOverTraders.lean`, `TwoInductor.lean`.
*Consumed by:* the round that takes up admission before evidence; items 198 and 200, whose statements for a generated run would take the bound for such plans; and the round that states the design theorem for two logical inductors.
