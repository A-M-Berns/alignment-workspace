---
id: item-231
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 231 per its deliverable shape and acceptance check: A conduct that passes the guard on his menu: whether one exists on every day, what the guard implies where silence fails it, and a bound on the total leakage and the total disagreement."
who: agent
item: "231"
title: "A conduct that passes the guard on his menu: whether one exists on every day, what the guard implies where silence fails it, and a bound on the total leakage and the total disagreement"
section: "Normativity line — legitimacy"
maintainer_order: 246
difficulty: "open research"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "A verification document with exact instances under `tests/run.py` — for the round `2027-01-02-one-price-across-books`: (a) a condition on his menu of conducts under which some conduct passes the guard of clause 1 at tolerance zero on every day, or an exact instance in which none does; (b) what is implied for his silence where silence fails the guard, stated as a condition on conduct separate from the three clauses; (c) a bound on the total leakage and on the total disagreement by a constant that does not grow with the number of occasions, or an exact instance in which the totals diverge under the hypotheses of Theorem T."
acceptance: "Each exact instance under `tests/run.py`; the verification document says which of (a) to (c) it delivers and states each hypothesis with who supplies it."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books}
  - {kind: decision, ref: 2027-01-02--one-price-ruling}
  - {kind: decision, ref: 2027-01-02--one-price-choices}
  - {kind: decision, ref: open--one-price-silence-charged-or-not}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2027-01-02-conduct-window-and-her-act}
  - {kind: decision, ref: 2027-01-02--conduct-window-choices}
context: ["projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/STATEMENT.md", "projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/PROOFS.md", "projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/run.py"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 231, A conduct that passes the guard on his menu: whether one exists on every day, what the guard implies where silence fails it, and a bound on the total leakage and the total disagreement, is delivered in the shape its entry states: A verification document with exact instances under `tests/run.py` — for the round `2027-01-02-one-price-across-books`: (a) a condition on his menu of conducts under which some conduct passes the guard of clause 1 at tolerance zero on every day, or an exact instance in which none does; (b) what is implied for his silence where silence fails the guard, stated as a condition on conduct separate from the three clauses; (c) a bound on the total leakage and on the total disagreement by a constant that does not grow with the number of occasions, or an exact instance in which the totals diverge under the hypotheses of Theorem T.

## Source
ATTENTION.md, item 231 (A conduct that passes the guard on his menu: whether one exists on every day, what the guard implies where silence fails it, and a bound on the total leakage and the total disagreement); its context: `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/PROOFS.md`, `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books/run.py`.

## Notes
Filed by the round `2027-01-02-one-price-across-books` (prompts/2027-01-02-one-price-across-books, PROMPT.md §3 D and F) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §§2, 4, 6 and 8 of the round `2027-01-02-one-price-across-books`. The guard forbids him any conduct for which his own conditional
forecast shows her price moving past his or away from it by more than a tolerance. The round shows that it charges a silence that leaves her
mistaken, that a conduct passes exactly when every live cell of its menu does (so one whose live cells all leave her price where it was passes whatever he knows), and that under it the long-run disagreement per unit of exposure is
bounded. It does not show that on every day some conduct passes, and it derives no duty to tell her what he knows.

Every bound of the round is a sum with a constant that is not computed and an error proportional to the exposure: it bounds no total. The merged
item 222 asks the same of the page's sampled comparison. With her own earlier price as the baseline the guard also charges his silence when another
source moves her wrongly between the two readings and he holds the better price; whether it should is queued for the maintainer (`DECISIONS.md`,
`open--one-price-silence-charged-or-not`), and part (b) is delivered under both readings. Parts (a) and (c) wait on no decision.

**What the round `2027-01-02-conduct-window-and-her-act` settles and leaves** (`QUESTIONS.md`, Q2, and `run.py` there; on paper with exact
instances, no Lean declaration standing for it). *Part (a):* a conduct whose live cells all leave her reading where it was passes at tolerance zero,
so a silence into which, by his forecast, she reads nothing always passes; disclosure of all he knows to a principal who is the conditional
expectation on both parties' information passes exactly, and on the grid at tolerance one over the grid; and in an exact instance with three
conducts, in which she takes his silence and one message as certainty of yes and the other as certainty of no, every conduct fails at tolerance
zero on every day and the least tolerance at which one passes is `1/8`. *Part (b), in part:* the round adopts a rule for such a day, agent-decided:
the tolerance in force is the least worst value on his menu, so where silence fails and another conduct passes he takes a passing conduct, and
where none passes one of least worst value; no duty to tell her what he knows follows. *Part (c):* untouched. Left: part (b) under the maintainer's
ruling on the silence question; part (c); whether his own earlier conduct can bring about the days on which nothing passes (item 234).

**What the follow-up of that round settles and leaves** (`LEAKAGE.md` §§2.2, 2.4 and `STATEMENT.md` there). The guard's value is now the leakage,
what the worst bet on the claim loses by his book: a conduct complies at tolerance zero exactly when every live cell leaves her between her old
price and his, and such a cell leaves her expected squared-error score by his book no lower. In the instance in which no conduct passes the
leakages are `1/2`, `1/2`, `3/2`. Without exploration his menu for a conduct he never takes is unconstrained, so the guard can exclude a conduct
on a wrong entry for ever (an exact instance); with exploration the total leakage is at most twice the number of exploration occasions plus the
tolerances (`leakage_explore`, Lean). Left: as before, and what the guard admits when its menus are tested by exploration (item 236).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§2, 4, 6, 8), `PROOFS.md` (§§4, 7) and `run.py` in the round directory `projects/normativity/legitimacy/rounds/2027-01-02-one-price-across-books`.
*Consumed by:* item 223, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
