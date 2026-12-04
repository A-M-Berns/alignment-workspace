---
id: item-f14
kind: leaf
leaf_kind: task
action: "Give every Lean file under lean/Workspace/Deference/Contrib/ a row in that directory's PROVENANCE.md, or have the naming audit read the root PROVENANCE.md as well."
who: either
item: "F14"
title: "The naming audit reports the Lean names of four rounds as of no recorded round"
section: "Workspace friction"
maintainer_order: 200
project: none
dispatchable: true
item_status: open
deliverable: "either a row in `lean/Workspace/Deference/Contrib/PROVENANCE.md` for each Lean file of that directory that has none, naming its round under `prompts/`, or a change to `naming_rounds` in `checkers/workspace_state.py` so that it also reads the rows of the root `PROVENANCE.md`, shipped with its null-input case; then `state/views/NAMING_AUDIT.md` regenerated."
acceptance: "`python3 -m checkers.workspace_state --check` passes and no definition of `EstimateDegradation.lean`, `CalibratedDegradation.lean`, `ReferenceMeasurement.lean` or `ChoiceSplit.lean` has the round `unrecorded` in `state/views/NAMING_AUDIT.md`."
context: ["lean/Workspace/Deference/Contrib/PROVENANCE.md", "PROVENANCE.md", "checkers/workspace_state.py", "state/views/NAMING_AUDIT.md"]
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-04-cap-on-listed-event}
  - {kind: decision, ref: 2026-12-04--cap-on-listed-event-recorded}
author: "@claude-fable-5-2"
size: S
size_reason: "a few table rows or one function"
version: 1
---
## Statement
Item F14, The naming audit reports the Lean names of four rounds as of no recorded round, is answered as its entry specifies.

## Source
ATTENTION.md, item F14 (The naming audit reports the Lean names of four rounds as of no recorded round).

## Notes
Filed by the round `2026-12-04-cap-on-listed-event` (prompts/2026-12-04-cap-on-listed-event, PROMPT.md), which gave its own Lean file a row in the directory's `PROVENANCE.md` and left the other files' rows to the sweep; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`checkers/workspace_state.py`, `naming_rounds`, takes the round that introduced a Lean
definition from the `PROVENANCE.md` beside the Lean file. The rounds of 2 and 3 December
recorded `EstimateDegradation.lean`, `CalibratedDegradation.lean`, `ReferenceMeasurement.lean`
and `ChoiceSplit.lean` in the root `PROVENANCE.md` only, so `state/views/NAMING_AUDIT.md` lists
their definitions with the round `unrecorded`; the registered theorems of those files carry
their round, which comes from the registry. The round `2026-12-04-cap-on-listed-event` added a
row for `ExposureGate.lean` to `lean/Workspace/Deference/Contrib/PROVENANCE.md`. The fix is
contained: rows in one document, or one function with its null-input case; the second touches
`checkers/`, on the trust chain.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `lean/Workspace/Deference/Contrib/PROVENANCE.md`; `PROVENANCE.md`; `checkers/workspace_state.py`; `state/views/NAMING_AUDIT.md`.
