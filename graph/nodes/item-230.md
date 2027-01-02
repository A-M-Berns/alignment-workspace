---
id: item-230
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 230 per its deliverable shape and acceptance check: His market and hers generated together on one record, and the witness traders of the transfer bound as causal families in Lean, with the guard as a condition on his menu."
who: agent
item: "230"
title: "His market and hers generated together on one record, and the witness traders of the transfer bound as causal families in Lean, with the guard as a condition on his menu"
section: "Normativity line — legitimacy"
maintainer_order: 245
difficulty: "open research"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "A verification document, and `lean-proved` statements where they are in Lean — for the round `2027-01-02-one-price-across-books`: (a) a generation scheme for two markets on one record, in which her readings enter the conditions of his families and his conduct enters her record, with non-exploitation of each market by its listed traders along the generated record, or a statement of what fails; (b) the weighted account traders of her after-price family, the called-off traders of his families per cell and conduct, and the buyers of a cell priced below the floor, each as a causal function of the record in Lean; (c) the guard as a condition on his menu, and the finiteness of the occasions whose realised cell was priced below the floor, in Lean."
acceptance: "Each Lean declaration audits to the three axioms and is registered with a hypothesis witness; the verification document says which of (a) to (c) it delivers, names the trader family each proof lists, and marks a property got by listing one more trader as a provisional form."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books}
  - {kind: decision, ref: 2027-01-02--one-price-ruling}
  - {kind: decision, ref: 2027-01-02--one-price-choices}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act}
  - {kind: decision, ref: 2027-01-02--conduct-window-choices}
context: ["projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/STATEMENT.md", "projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/PROOFS.md", "lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean", "projects/normativity/legitimacy/rounds/2026-12-07-existence/MEMBERSHIP.md", "lean/Workspace/Deference/Contrib/FirmOverTraders.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 230, His market and hers generated together on one record, and the witness traders of the transfer bound as causal families in Lean, with the guard as a condition on his menu, is delivered in the shape its entry states: A verification document, and `lean-proved` statements where they are in Lean — for the round `2027-01-02-one-price-across-books`: (a) a generation scheme for two markets on one record, in which her readings enter the conditions of his families and his conduct enters her record, with non-exploitation of each market by its listed traders along the generated record, or a statement of what fails; (b) the weighted account traders of her after-price family, the called-off traders of his families per cell and conduct, and the buyers of a cell priced below the floor, each as a causal function of the record in Lean; (c) the guard as a condition on his menu, and the finiteness of the occasions whose realised cell was priced below the floor, in Lean.

## Source
ATTENTION.md, item 230 (His market and hers generated together on one record, and the witness traders of the transfer bound as causal families in Lean, with the guard as a condition on his menu); its context: `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/PROOFS.md`, `lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean`, `projects/normativity/legitimacy/rounds/2026-12-07-existence/MEMBERSHIP.md`, `lean/Workspace/Deference/Contrib/FirmOverTraders.lean`.

## Notes
Filed by the round `2027-01-02-one-price-across-books` (prompts/2027-01-02-one-price-across-books, PROMPT.md §3 D and F) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §§4 and 6 and `PROOFS.md` §§4 to 6 of the round `2027-01-02-one-price-across-books`. Theorem T there asks that no listed trader
exploits his market, and in its second form hers. In Lean: for any one record and any list, a market that no trader of the list exploits, and so a
market for her that none of her witness traders exploits. On paper: that her weighted traders, his cell traders and the buyers of a cheap cell are
causal functions of the record with the merged clock bounds, for a fixed grid, scale, menu of conducts and lag; and that a cell he prices below the
floor occurs finitely often when no buyer of a cheap cell exploits his market.

Not shown: the two markets generated together, where her readings are his conditions and his conduct is part of her record; the merged coupled run
is for one market, and its note leaves the paired scheme out. Nothing of membership is in Lean, and no declaration defines a test trader as a
function of the process. The guard is a condition on his menu of conditional forecasts for the cells he prices at least at the floor; the Lean
file has its consequence for one occasion (`leak_stake_le`) and not the menu. No maintainer decision is waited on.

**What the round `2027-01-02-conduct-window-and-her-act` settles and leaves** (`QUESTIONS.md`, Q1, Q2 and Q4, and `STATEMENT.md` there). In Lean
at sequence level, in `ConductWindow.lean`: the transfer bound for one family of her market read on any two sequences of days; that a stake per
cell against her move earns at her recorded prices at most a constant plus any positive multiple of its mass plus the leakage, with nothing assumed
of her; and the bound for a finite list of acts. On paper: the guard now has a rule for a day on which no conduct passes (the tolerance in force is
the least worst value on his menu), a second condition on the cells, that her act is one her own prices rank first, and cells that record her act;
the finiteness of the occasions whose cell he priced below the floor is used for those cells as it stands. Left: parts (a) to (c) as they stand,
part (c) now to cover the rule and the condition on her act.

**What the follow-up of that round settles and leaves** (`LEAKAGE.md`, the section on this item, and `LeakageHarm.lean`). The follow-up's theorem
asks nothing of her, so for it one market suffices and part (a) is not needed: her readings and his conduct enter as a record rule. In Lean:
`sound_on_coupled_run` gives, for a causal family that lists the weighted account traders and a causal rule whose runs settle his families, a
record generated from his own prices along which a bettor's gain is bounded by the leakage; `exists_market_weighted` gives a market for any
countable list on a given record. That the weighted account traders, with the realised values read off the record, are causal is a hypothesis
of that declaration and is argued on paper only; its witness uses a rule that ignores the prices. Left: part (b) for the weighted account
traders, in Lean; part (c); part (a) only for the one-price round's second form.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§1, 4, 6) and `PROOFS.md` (§§4 to 6) in the round directory `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books`; `MEMBERSHIP.md` (§§1, 2) in `projects/normativity/legitimacy/rounds/2026-12-07-existence`; `OnePriceAcrossBooks.lean` and `FirmOverTraders.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
