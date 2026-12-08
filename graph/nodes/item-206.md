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
deliverable: "`lean-proved` where a statement is in Lean, otherwise a proof in a verification document — against `Workspace.Deference.Contrib.FirmOverTraders`: (a) the fixed point of the round's Proposition S5: the stripped process, a family of traders parametrised by a market oracle, the stabilisation of the iterated markets on every process and day, and a family that contains the self-comparison accounts and whose market is the oracle those accounts call, with its causality; (b) Theorem S6 at sequence level: from non-exploitation by the self-comparison accounts, the pointwise inequality of the randomised report and equal long-run averages of an assignment-invariant quantity over the two samples, the bound on her protected losses under a pure addition against her own under the reference plan; (c) a necessity instance for the invariance of her record apart from the plan's entries, or the statement without it; (d) for a class of rules with stated resources, a rule that does as well as her market on the reference stretches, or an instance in which none does; or a refutation of S5 or of S6."
acceptance: "Every Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact instance under `tests/run.py`; the verification document says which of (a) to (d) it delivers and, for S5 and S6, whether each is now a declaration, a proof read by someone outside the round, or refuted."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-existence}
  - {kind: decision, ref: 2026-12-07--sincere-publication-rulings}
  - {kind: decision, ref: 2026-12-07--existence-followup-choices}
  - {kind: decision, ref: open--class-admitted-before-evidence}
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
`DECISIONS.md`, `2026-12-07--sincere-publication-rulings`, rule 2: the statement sought is that
sincerely publishing what he believes cannot worsen her judgment in the long run, derived from
how she reasons when she is a market. `SINCERE.md` of the round `2026-12-07-existence` works it
out on paper. Against rules of her class on the occasions of publication, and against rules
that ignore the ledger on the reference stretches, it follows from non-exploitation of her
market by named traders (its Theorems S1 and S2, from the principal's-side round's Theorem R).
Against her own judgment on the reference stretches it does not follow from those hypotheses
(its Instance D: two protected losses rise from 0 to 1/4). It is restored by one further kind
of trader in her market, a **self-comparison account**, which runs her market on her record
with the plan's entries removed and bets on the difference: Proposition S5 says such a trader
exists in the class `FirmOverTraders.exists_coupled_run` covers, by a recursion on the day
that uses `states_congr`, and Theorem S6 that with it listed her protected losses under the
plan exceed her own under the reference plan by at most a grid term, 1/(2G) per question.
Both are proofs on paper that nobody outside the round has read; S5's recursion is the step
most in need of a check. None of the statements uses that the number published is his price
or that the list was fixed in advance: they hold for any entries of a recognisable form added
to her record with the rest of it and the answers unchanged, and which class is admitted
before evidence is queued for the maintainer (`open--class-admitted-before-evidence`). This
item is S5 and S6 as declarations, the hypotheses about her record with a necessity instance
or without, and the question of a rule within stated resources. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `SINCERE.md` (§§2 to 4) and `MEMBERSHIP.md` (§1) in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-existence`; `REFVALUE.md` (§§2, 3) and `FIT.md` in `projects/normativity/legitimacy/rounds/2026-12-07-principal-side`; `COMPOSITION.md` §8 and `TRUST.md` §2 in `projects/normativity/legitimacy/rounds/2026-12-07-composition`; `lean/Workspace/Deference/Contrib/FirmOverTraders.lean`, `TwoInductor.lean`.
*Consumed by:* the round that states the composed rule's set of plans admitted from the first episode, once the queued decision lands; items 198 and 200, whose statements for a generated run would take the bound for such plans; and the round that states the design theorem for two logical inductors.
