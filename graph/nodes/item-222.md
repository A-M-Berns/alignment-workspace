---
id: item-222
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 222 per its deliverable shape and acceptance check: A bound on the systematic part of the total worsening of a protected variable: by a budgeted trader's constant plus the summed tolerance, and whether the constant can be uniform in the starting time."
who: agent
item: "222"
title: "A bound on the systematic part of the total worsening of a protected variable: by a budgeted trader's constant plus the summed tolerance, and whether the constant can be uniform in the starting time"
section: "Normativity line — legitimacy"
maintainer_order: 236
difficulty: "open research"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "A verification document with exact models under `tests/run.py`, and `lean-proved` statements where they are in Lean — for the protected variables of the rounds `2026-12-25-nonmanipulation-statement` and `2026-12-30-advised-judgment-and-act`: (a) a decomposition of the realised total worsening over the sampled starts before a horizon into a systematic part and a mean-zero part of the order of the square root of the number of sampled starts, with the definition of each stated on the record; (b) a bound on the systematic part by a constant, the wealth a budgeted test trader of the listed family can win, plus the summed tolerance, or an exact instance in which no such bound holds; (c) whether that constant can be taken uniform in the starting time, with a proof or an instance; (d) how the bound stands to the merged cap on a listed event (`ExposureGate.World.cap`)."
acceptance: "Each exact instance under `tests/run.py`; each Lean declaration audits to the three axioms and is registered with a hypothesis witness; the verification document says which of (a) to (d) it delivers, names the trader family and the budget of each bound, and marks a property got by listing one more trader as a provisional form."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act}
  - {kind: decision, ref: 2026-12-30--advised-judgment-ruling}
  - {kind: decision, ref: 2026-12-31--advised-judgment-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act/PROOFS.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/COMPANION.md", "lean/Workspace/Deference/Contrib/CalledOffBet.lean", "lean/Workspace/Deference/Contrib/CalledOffLearner.lean", "lean/Workspace/Deference/Contrib/ExposureGate.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 222, A bound on the systematic part of the total worsening of a protected variable: by a budgeted trader's constant plus the summed tolerance, and whether the constant can be uniform in the starting time, is delivered in the shape its entry states: A verification document with exact models under `tests/run.py`, and `lean-proved` statements where they are in Lean — for the protected variables of the rounds `2026-12-25-nonmanipulation-statement` and `2026-12-30-advised-judgment-and-act`: (a) a decomposition of the realised total worsening over the sampled starts before a horizon into a systematic part and a mean-zero part of the order of the square root of the number of sampled starts, with the definition of each stated on the record; (b) a bound on the systematic part by a constant, the wealth a budgeted test trader of the listed family can win, plus the summed tolerance, or an exact instance in which no such bound holds; (c) whether that constant can be taken uniform in the starting time, with a proof or an instance; (d) how the bound stands to the merged cap on a listed event (`ExposureGate.World.cap`).

## Source
ATTENTION.md, item 222 (A bound on the systematic part of the total worsening); its context: `projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act/PROOFS.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/COMPANION.md`, `lean/Workspace/Deference/Contrib/CalledOffBet.lean`, `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`, `lean/Workspace/Deference/Contrib/ExposureGate.lean`.

## Notes
Filed by the round `2026-12-30-advised-judgment-and-act` (prompts/2026-12-30-advised-judgment-and-act, PROMPT.md §3 E) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §9 of the round `2026-12-30-advised-judgment-and-act`, and §7 of the page it rests on (`STATEMENT.md` of the round `2026-12-25-nonmanipulation-statement`). Every statement of the two
rounds is a long-run average over the sampled starts: each protected variable is worse on the adviser's sampled
actions than on his explorations into the reference by at most the tolerance, in the limit. Nothing bounds a total.
The realised total over a horizon carries mean-zero noise of the order of the square root of the number of
sampled starts, so no bound on the realised total by a constant can hold; the item asks for a bound on the
systematic part, by the constant a budgeted trader can win plus the summed tolerance, and whether that constant
can be uniform in the starting time. The merged calibration lemma's proof bounds a trader's gains by a constant
plus a multiple of the number of occasions (`CalledOffLearner.Acct.Hyp.sum_le`), which is where a bound on totals
would start. The dispatch of the round placed this after the statement on her judgment and her act
(`DECISIONS.md`, `2026-12-30--advised-judgment-design`, item c). The second round's reading of its theorem for her judgment as a comparison of a bettor's average gains (`STATEMENT.md` §12 there) is an average per sampled start as well, and no bound on a bettor's total. No maintainer decision is waited on. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md` (§§3, 9) and `PROOFS.md` (§2) in the round directory `projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act`; `STATEMENT.md` (§§4, 7) and `COMPANION.md` in `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement`; `CalledOffBet.lean`, `CalledOffLearner.lean` and `ExposureGate.lean` in `lean/Workspace/Deference/Contrib`.
*Consumed by:* item 149, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
