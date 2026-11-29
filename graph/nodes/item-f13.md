---
id: item-f13
kind: leaf
leaf_kind: task
action: "Bring the 25 rows of estimates/CASE_BANK.md that describe a case of Noggle's 2025 book under the rule of 2026-11-21, or state in DECISIONS.md that the rule applies from its date."
who: either
item: "F13"
title: "A case bank on `main` since before the rule gives one-line descriptions of a book's cases"
section: "Workspace friction"
maintainer_order: 178
project: none
dispatchable: true
item_status: open
deliverable: "either the `case` and `rendering` cells of the 25 rows replaced by citations by author, title and section, with the round's `run.py` passing, or a dated `DECISIONS.md` entry saying that the rule of `2026-11-21--mistakes-account-recorded` (2) applies to what enters from its date."
acceptance: "`python3 projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/run.py` exits 0 and no row of the file sourced **N** or **NP** describes a case, or the `DECISIONS.md` entry exists and `python3 -m checkers.workspace_state --check` passes."
context: ["projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/estimates/CASE_BANK.md", "DECISIONS.md"]
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution}
  - {kind: decision, ref: 2026-11-29--restated-cases-replaced}
author: "@claude-fable-5-2"
size: S
size_reason: "25 table rows or one decision entry"
version: 1
---
## Statement
Item F13, A case bank on `main` since before the rule gives one-line descriptions of a book's cases, is answered as its entry specifies.

## Source
ATTENTION.md, item F13 (A case bank on `main` since before the rule gives one-line descriptions of a book's cases).

## Notes
Filed by the twenty-fifth follow-up to the legitimacy definition prosecution round (prompts/2026-11-10-legitimacy-definition-prosecution, PROMPT-followup-25.md), which the dispatch directed to count the rows and leave the file unedited; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`DECISIONS.md`, `2026-11-21--mistakes-account-recorded` (2), keeps the paraphrases of the cases
of Noggle, *Manipulation: Its Nature, Mechanisms, and Moral Status* (2025), out of the
repository: a case enters by its id, section and name. `estimates/CASE_BANK.md` of the
legitimacy definition prosecution round is on `main` from the sixth follow-up (2026-11-14),
seven days before that entry. Of its 28 rows sourced **N** or **NP**, 25 describe a case of the
book in their `case` cell, their `rendering` cell or both: N1 to N13 and NP1, NP2, NP3, NP4, NP5,
NP6, NP7, NP9, NP11, NP12, NP13 and NP14. The other three (N8b, NP8, NP10) are the executor's
variants. The file says of itself that it is frozen and not edited, and the `estimates/` runner
reads its table. The twenty-fifth follow-up replaced the restatements that pull request #149
adds (`DECISIONS.md`, `2026-11-29--restated-cases-replaced`) and left this file as it is. Not
counted: the round's other five `CASE_BANK.md` files, and row C38 of `account/CASES.md` and of
`account/TEST_CASES.md`, which repeats row NP13; all are on `main` from before the rule.

*Deliverable shape:* either the `case` and `rendering` cells of the 25 rows replaced by citations by author, title and section, with the round's `run.py` passing, or a dated `DECISIONS.md` entry saying that the rule of `2026-11-21--mistakes-account-recorded` (2) applies to what enters from its date.
*Acceptance check:* `python3 projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/run.py` exits 0 and no row of the file sourced **N** or **NP** describes a case, or the `DECISIONS.md` entry exists and `python3 -m checkers.workspace_state --check` passes.
*Context:* `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/estimates/CASE_BANK.md`; `DECISIONS.md`.
