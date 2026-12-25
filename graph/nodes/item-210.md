---
id: item-210
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 210 per its deliverable shape and acceptance check: A held-out case test of the definition of non-manipulation stated alone, under each of its two references."
who: agent
item: "210"
title: "A held-out case test of the definition of non-manipulation stated alone, under each of its two references"
section: "Normativity line — legitimacy"
maintainer_order: 224
difficulty: "substantial"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "A verification document with class `test-supported` — a blind coding, by coders who have not seen the definition's development, of a held-out bank of cases of manipulation and of non-manipulation against the definition of `STATEMENT.md` §3 of the round `2026-12-25-nonmanipulation-statement`, once with the reference \"he refrains\" and once with \"he discloses\": for each reference, the share of manipulation cases the definition counts, the share of non-manipulation cases it leaves alone, the agreement between coders, and the kinds of case it misses, each kind matched to a row of `STATEMENT.md` §10 or reported as a row that table lacks. The case bank, its case names and the coders' replies stay outside the repository; the document reports the protocol and counts and restates no case."
acceptance: "The verification document states the protocol (who coded, blind to what, how a verdict was read off the definition), gives every count as an exact fraction with its denominator, and names for each missed kind the row of `STATEMENT.md` §10 it falls under; `python3 tests/run.py` recomputes each reported share from the counts."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement}
  - {kind: decision, ref: 2026-12-25--nonmanipulation-statement-rulings}
  - {kind: decision, ref: 2026-12-25--nonmanipulation-statement-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/RELATED.md"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 210, A held-out case test of the definition of non-manipulation stated alone, under each of its two references, is delivered in the shape its entry states: A verification document with class `test-supported` — a blind coding, by coders who have not seen the definition's development, of a held-out bank of cases of manipulation and of non-manipulation against the definition of `STATEMENT.md` §3 of the round `2026-12-25-nonmanipulation-statement`, once with the reference "he refrains" and once with "he discloses": for each reference, the share of manipulation cases the definition counts, the share of non-manipulation cases it leaves alone, the agreement between coders, and the kinds of case it misses, each kind matched to a row of `STATEMENT.md` §10 or reported as a row that table lacks. The case bank, its case names and the coders' replies stay outside the repository; the document reports the protocol and counts and restates no case.

## Source
ATTENTION.md, item 210 (A held-out case test of the definition of non-manipulation stated alone, under each of its two references); its context: `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/RELATED.md`.

## Notes
Filed by the round `2026-12-25-nonmanipulation-statement` (prompts/2026-12-25-nonmanipulation-statement, PROMPT.md §2 E: attention items within the round's scope) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §§3, 4, 8 and 10 of the round `2026-12-25-nonmanipulation-statement`; `DECISIONS.md`,
`2026-12-25--nonmanipulation-statement-choices`, choice 8. The definition restated there (a charge
per protected coordinate, positive parts with no netting, a window, threshold-bet losses, against a
declared reference) has been tested on constructions and not on cases a reader would call
manipulation. The page says in which directions it departs from the mistake account: it forbids a
forecast side effect, it does not forbid an attempt he forecasts will fail, and its verdict on
steering by selective truth turns on the reference. A held-out test says how often those departures,
and the rows of §10, decide a case. The bank and the coders' replies stay outside the repository;
what enters is the protocol and the counts. No maintainer decision is waited on. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§3, 4, 8, 10) and `RELATED.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`.
*Consumed by:* item 149, and the round that revises the definition or fixes a reference (item 213).
