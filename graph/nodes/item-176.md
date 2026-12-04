---
id: item-176
kind: leaf
leaf_kind: route
given: degradation.selection-lemma@valid
action: "Execute item 176 per its deliverable shape and acceptance check: The hypotheses of the published unbiasedness-from-feedback theorems, verified for this setting."
who: agent
item: "176"
title: "The hypotheses of the published unbiasedness-from-feedback theorems, verified for this setting"
section: "Normativity line — legitimacy"
maintainer_order: 189
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a verification document reading each hypothesis against the paper — for the setting of `STATEMENT.md` §5: (a) a deferral function and the condition on the weighting's support, with the resolution delay of outcomes stated as the condition it must meet; (b) the encoding by which outcomes, her states and his pay enter the deductive process, and the class of sequences it makes efficiently computable and determined; (c) whether sentences about his own choice at a decision are admissible, with the choice procedure and its tie-breaking encoded; (d) `ActPrices.cal` and `Priced.cal` derived from the theorem's conclusion entered as a named hypothesis, or the exact gap stated."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness and no `axiom` declaration standing in for a Logical Induction fact; the verification document cites each theorem by number and name, checked against the paper."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration}
  - {kind: decision, ref: 2026-12-03--in-fact-as-no-identifiable-error}
  - {kind: decision, ref: 2026-12-03--in-fact-calibration-recorded}
context: ["projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md", "lean/Workspace/Deference/Contrib/CalibratedDegradation.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 176, The hypotheses of the published unbiasedness-from-feedback theorems, verified for this setting, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise a verification document reading each hypothesis against the paper — for the setting of `STATEMENT.md` §5: (a) a deferral function and the condition on the weighting's support, with the resolution delay of outcomes stated as the condition it must meet; (b) the encoding by which outcomes, her states and his pay enter the deductive process, and the class of sequences it makes efficiently computable and determined; (c) whether sentences about his own choice at a decision are admissible, with the choice procedure and its tie-breaking encoded; (d) `ActPrices.cal` and `Priced.cal` derived from the theorem's conclusion entered as a named hypothesis, or the exact gap stated.

## Source
ATTENTION.md, item 176 (The hypotheses of the published unbiasedness-from-feedback theorems, verified for this setting); its context: `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.

## Notes
Filed by the round `2026-12-03-in-fact-calibration` (prompts/2026-12-03-in-fact-calibration, PROMPT.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`STATEMENT.md` §5, *What separates (CAL₀) from the published property*. Ordinary calibration
is assumed. The published property is that of Garrabrant, Benson-Tilsen, Critch, Soares and
Taylor, *Logical Induction* (2016): Theorem 4.3.8 (Unbiasedness From Feedback), Theorem 4.5.10
(Affine Unbiasedness from Feedback) and Theorem 4.8.16 (Expectation Unbiasedness From
Feedback). They ask for a strictly increasing deferral function with each value computable by
the next deferred time and the weighting's support inside its image, for sequences efficiently
computable and decidable or determined by the deductive process, and for a weighting generable
from the market's prices. Not verified for this setting: the timing; that observations enter
the deductive process; and that sentences about his own choice at a decision, which depends on
that day's prices, are admissible. The same paper's Theorem 4.11.2 (Paradox Resistance), on
sentences that say their own price that day is below a threshold, is the published result
nearest the last. No maintainer decision is waited on.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-03-in-fact-calibration`; `lean/Workspace/Deference/Contrib/CalibratedDegradation.lean`.
*Consumed by:* item 150 (the account composed with the sequential corrigibility theorems), and the round that writes the account up.
