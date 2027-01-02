---
id: item-229
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 229 per its deliverable shape and acceptance check: The transfer bound between her book and his in Lean: the identity and the bound for finite sums, the assembled bound from two residual bounds and a leakage bound, her residual from the weighted account traders, his from the called-off traders on cells, and a witness."
who: agent
item: "229"
title: "The transfer bound between her book and his in Lean: the identity and the bound for finite sums, the assembled bound from two residual bounds and a leakage bound, her residual from the weighted account traders, his from the called-off traders on cells, and a witness"
section: "Normativity line — legitimacy"
maintainer_order: 244
difficulty: "substantial"
heading_notes: " — *answered by the round that filed it*"
project: normativity.legitimacy
dispatchable: false
item_status: closed
deliverable: "A Lean file under `lean/Workspace/Deference/Contrib/` with `lean-proved` statements — for the round `2027-01-02-one-price-across-books`: (a) the identity between the stake-weighted distance of two price sequences, the stake's profit at each and the leakage, with the bound for stakes of bounded exposure, for finite sums; (b) the assembled bound whose hypotheses are the two residual bounds and a leakage bound; (c) her residual bound from non-exploitation of her market by the weighted account traders, the weights built as features with their ranks and values; (d) his residual bound from non-exploitation of his market by the called-off account traders of each cell; (e) a term inhabiting the hypothesis package of the assembled statement."
acceptance: "Each declaration audits to the three axioms; the headline is registered `lean-proved` against this item with its hypothesis witness; the `lean` job is green."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books}
  - {kind: decision, ref: 2027-01-02--one-price-ruling}
  - {kind: decision, ref: 2027-01-02--one-price-choices}
context: ["projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/STATEMENT.md", "projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/PROOFS.md", "lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean", "lean/Workspace/Deference/Contrib/WeightedBet.lean", "lean/Workspace/Deference/Contrib/CalledOffLearner.lean", "lean/Workspace/Deference/Contrib/FirmOverTraders.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 229, The transfer bound between her book and his in Lean: the identity and the bound for finite sums, the assembled bound from two residual bounds and a leakage bound, her residual from the weighted account traders, his from the called-off traders on cells, and a witness, is delivered in the shape its entry states: A Lean file under `lean/Workspace/Deference/Contrib/` with `lean-proved` statements — for the round `2027-01-02-one-price-across-books`: (a) the identity between the stake-weighted distance of two price sequences, the stake's profit at each and the leakage, with the bound for stakes of bounded exposure, for finite sums; (b) the assembled bound whose hypotheses are the two residual bounds and a leakage bound; (c) her residual bound from non-exploitation of her market by the weighted account traders, the weights built as features with their ranks and values; (d) his residual bound from non-exploitation of his market by the called-off account traders of each cell; (e) a term inhabiting the hypothesis package of the assembled statement.

## Source
ATTENTION.md, item 229 (The transfer bound between her book and his in Lean: the identity and the bound for finite sums, the assembled bound from two residual bounds and a leakage bound, her residual from the weighted account traders, his from the called-off traders on cells, and a witness); its context: `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/PROOFS.md`, `lean/Workspace/Deference/Contrib/OnePriceAcrossBooks.lean`, `lean/Workspace/Deference/Contrib/WeightedBet.lean`, `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`, `lean/Workspace/Deference/Contrib/FirmOverTraders.lean`.

## Notes
Filed by the round `2027-01-02-one-price-across-books` (prompts/2027-01-02-one-price-across-books, PROMPT.md §3 D and F) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §§3 and 4 and `PROOFS.md` §§1, 3, 4 and 7 of the round `2027-01-02-one-price-across-books`. The round states a transfer theorem
between two price lists for the same yes-or-no claims, the principal's and the adviser's: on the occasions his conduct moves her price, the distance
between the two prices is bounded by what one bettor earns at her prices, less what it earns at his, plus twice a quantity his guard limits. This
item is the Lean work for it, filed and answered by that round.

**Delivered, all five parts** (`OnePriceAcrossBooks.lean`, 56 declarations, each auditing to the three axioms). (a) `core_identity`, `transfer_le`.
(b) `assembled`, `assembled_recorded`, `transfer_subLin`. (c) `her_resid`, with the two weights as features, their ranks and their values in the
unit interval. (d) `his_resid`. (e) `Wit1.holds`. The headline is `one_price`, registered as `design.one-price-transfer-bound`; beside it, for any
principal, `one_price_any_principal`; and a market for her on any record on which the family settles, `exists_her_side`.

Reopening condition: the registered declaration leaves the build or its axiom audit changes. Not delivered by this item and filed apart: the pair of
markets on one record and the traders as causal families (item 230); the guard as a condition on his menu (items 230 and 231).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§3, 4, 6) and `PROOFS.md` (§§1, 3, 4, 7) in the round directory `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books`; `OnePriceAcrossBooks.lean`, `WeightedBet.lean`, `CalledOffLearner.lean` and `FirmOverTraders.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* items 230 and 231; item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
