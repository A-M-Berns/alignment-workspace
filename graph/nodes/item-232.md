---
id: item-232
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 232 per its deliverable shape and acceptance check: The transfer bound with her two reading days as parameters, the bound on bets against her moves, and the theorem for a finite list of acts, in Lean, each with a witness."
who: agent
item: "232"
title: "The transfer bound with her two reading days as parameters, the bound on bets against her moves, and the theorem for a finite list of acts, in Lean, each with a witness"
section: "Normativity line — legitimacy"
maintainer_order: 247
difficulty: "substantial"
heading_notes: " — *answered by the round that filed it*"
project: normativity.legitimacy
dispatchable: false
item_status: closed
deliverable: "A Lean file under `lean/Workspace/Deference/Contrib/` with `lean-proved` statements — for the round `2027-01-02-conduct-window-and-her-act`: (a) the transfer bound between her book and his for one family of her market read on two sequences of days, the first reading no later than the second; (b) that a stake per cell against her move, of size at most a multiple of the witness stake, earns at her recorded prices at most a constant plus any positive multiple of its mass plus that multiple of the leakage, with nothing assumed of her; (c) for a finite list of acts, that the stake-weighted settled spread between the act she takes and an act her earlier prices rank first is bounded below by the stake-weighted gap by her own prices and the leakage; (d) a term inhabiting the hypothesis package of each."
acceptance: "Each declaration audits to the three axioms; each headline is registered `lean-proved` against this item with its hypothesis witness; the `lean` job is green."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act}
  - {kind: decision, ref: 2027-01-02--conduct-window-ruling}
  - {kind: decision, ref: 2027-01-02--conduct-window-choices}
context: ["projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/QUESTIONS.md", "projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md", "lean/Workspace/Deference/Contrib/ConductWindow.lean", "lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 232, The transfer bound with her two reading days as parameters, the bound on bets against her moves, and the theorem for a finite list of acts, in Lean, each with a witness, is delivered in the shape its entry states: A Lean file under `lean/Workspace/Deference/Contrib/` with `lean-proved` statements — for the round `2027-01-02-conduct-window-and-her-act`: (a) the transfer bound between her book and his for one family of her market read on two sequences of days, the first reading no later than the second; (b) that a stake per cell against her move, of size at most a multiple of the witness stake, earns at her recorded prices at most a constant plus any positive multiple of its mass plus that multiple of the leakage, with nothing assumed of her; (c) for a finite list of acts, that the stake-weighted settled spread between the act she takes and an act her earlier prices rank first is bounded below by the stake-weighted gap by her own prices and the leakage; (d) a term inhabiting the hypothesis package of each.

## Source
ATTENTION.md, item 232 (The transfer bound with her two reading days as parameters, the bound on bets against her moves, and the theorem for a finite list of acts, in Lean, each with a witness); its context: `projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/QUESTIONS.md`, `projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act/STATEMENT.md`, `lean/Workspace/Deference/Contrib/ConductWindow.lean`, `lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean`.

## Notes
Filed by the round `2027-01-02-conduct-window-and-her-act` (prompts/2027-01-02-conduct-window-and-her-act, PROMPT.md §3 C and F) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`QUESTIONS.md` (Q1 and Q4) and `STATEMENT.md` of the round `2027-01-02-conduct-window-and-her-act`. The round asks whether the transfer theorem
between the principal's price list and the adviser's holds whatever two days her price is read on, and what the theorem is when she chooses among
a finite list of acts and prices, for each, the sentence that it is the act she should take. This item is the Lean work for it, filed and answered
by that round.

**Delivered, all four parts** (`ConductWindow.lean`, 31 declarations, each auditing to the three axioms). (a) `one_price_window`, registered as
`design.one-price-window`; witness `WinWit.holds`, with the readings on days `2k` and `2k + 1`. (b) `against_subLin`, registered as
`design.no-profit-against-her-moves`, with `against_le` for one occasion and `resid_lower` for the stake opposite to her move; witness
`AgainstWit.holds`. (c) `switch_not_worse`, registered as `design.act-switch-not-worse`; witness `ActWit.holds`, with two acts and stake one.

Reopening condition: a registered declaration leaves the build or its axiom audit changes. Not delivered by this item: the guards as conditions on
his menu and the finiteness of the occasions whose cell he priced below the floor, in Lean (item 230); what is read after his conduct on later
days (item 233); what settles her sentences (item 234).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `QUESTIONS.md` (Q1, Q4) and `STATEMENT.md` in the round directory `projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act`; `ConductWindow.lean` and `OnePriceAcrossBooks.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* items 230, 233 and 234; item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
