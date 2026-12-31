---
id: item-f15
kind: leaf
leaf_kind: task
action: "Have the naming audit count a Lean name as reaching a document only where it occurs inside one code span, with the null-input case."
who: either
item: "F15"
title: "The naming audit counts a plain word between two code spans as a name in a code span"
section: "Workspace friction"
maintainer_order: 239
project: none
dispatchable: true
item_status: open
deliverable: "a change to the propagation match of `render_naming_audit` in `checkers/workspace_state.py` so that a name counts as reaching a surface only where it occurs between an opening backtick and its own closing backtick, shipped with a case in which one line holds two code spans and the name as a plain word between them and no propagation is reported; then `state/views/NAMING_AUDIT.md` regenerated."
acceptance: "`python3 -m checkers.workspace_state --check` passes, and the shipped case, a line holding a code span, the name as a plain word, and a second code span, reports the name as not propagated."
context: ["checkers/workspace_state.py", "state/views/NAMING_AUDIT.md"]
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-30-advised-judgment-and-act}
  - {kind: decision, ref: 2026-12-31--advised-judgment-followup-choices}
author: "@claude-fable-5-2"
size: S
size_reason: "one pattern and one case"
version: 1
---
## Statement
Item F15, The naming audit counts a plain word between two code spans as a name in a code span, is answered as its entry specifies.

## Source
ATTENTION.md, item F15 (The naming audit counts a plain word between two code spans as a name in a code span).

## Notes
Filed by the first follow-up of the round `2026-12-30-advised-judgment-and-act` (prompts/2026-12-30-advised-judgment-and-act, PROMPT-followup.md), under the standard that a round which hits friction with the workspace files it; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`checkers/workspace_state.py`, `render_naming_audit`, reports a Lean name as having reached the
wiki, a note, or the prose of the attention file and the decisions file, where the name occurs
in a code span. Its pattern asks for a backtick before the word and a backtick after it on the
same line, with none between. The plain prose that lies between the end of one code span and the
start of the next on a line meets that pattern. The first follow-up of the round named above hit
it: an item paragraph written on one long line, with two ordinary words between code spans, moved
one definition of `CalledOffLearner.lean` and one of `ThinLegitimacy.lean` from the sheet's column
of names that are in Lean only to its column for prose. The round broke its paragraphs into
shorter lines and the sheet returned to what it was. The sheet's count of names that are in Lean
only therefore depends on where the lines of the two documents break. The fix is contained: one
pattern with its null-input case; it touches `checkers/`, on the trust chain.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `checkers/workspace_state.py`; `state/views/NAMING_AUDIT.md`.
