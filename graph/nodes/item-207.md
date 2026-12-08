---
id: item-207
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 207 per its deliverable shape and acceptance check: The reinforced dependency clause: a lifetime budget on rises in her cost of exercising a power, a rise beyond a margin reserved to her, and recovery after a crossing."
who: agent
item: "207"
title: "The reinforced dependency clause: a lifetime budget on rises in her cost of exercising a power, a rise beyond a margin reserved to her, and recovery after a crossing"
section: "Normativity line — legitimacy"
maintainer_order: 221
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` — under `lean/Workspace/Deference/Contrib/`, on the dependency model of `EffectiveAuthority.lean` (`Dep.depI`, `Dep.revocationJ`, `Dep.depCost`) extended by a booked charge per step: (a) Proposition D1 of `GUARDS.md` §6: if every rise in her cost of revoking is at most the charge booked at its step and the booked charges sum to at most a budget, her cost never exceeds its initial value plus the budget, and with that at most the bound the revocation entry is never short; the expectation form for a sound forecast charge; (b) the margin as an entry of the allocation: a step that raises the cost by more than the margin without her recorded approval is a counted violation, and with charges at most the margin no crossing occurs without her say; (c) recovery: under a uniform sound forecast decrease and bounded steps, the expected time back under the bound is at most the excess over the decrease, with the instance `K + 1 + 2^(-t)` showing a forecast decrease alone does not give it; (d) a term inhabiting each hypothesis package."
acceptance: "The `lean` job green: the file builds, every theorem is under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option; the instances and the inhabitation witnesses are declarations of the file; the verification document says which of (a) to (d) it delivers."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-guards}
  - {kind: decision, ref: 2026-12-07--guards-rulings}
  - {kind: decision, ref: 2026-12-07--guards-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md", "lean/Workspace/Deference/Contrib/EffectiveAuthority.lean", "lean/Workspace/Deference/Contrib/AuthorityModule.lean", "projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md"]
author: "@smithy-verity-opus55"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 207, The reinforced dependency clause: a lifetime budget on rises in her cost of exercising a power, a rise beyond a margin reserved to her, and recovery after a crossing, is delivered in the shape its entry states: `lean-proved` — under `lean/Workspace/Deference/Contrib/`, on the dependency model of `EffectiveAuthority.lean` (`Dep.depI`, `Dep.revocationJ`, `Dep.depCost`) extended by a booked charge per step: (a) Proposition D1 of `GUARDS.md` §6: if every rise in her cost of revoking is at most the charge booked at its step and the booked charges sum to at most a budget, her cost never exceeds its initial value plus the budget, and with that at most the bound the revocation entry is never short; the expectation form for a sound forecast charge; (b) the margin as an entry of the allocation: a step that raises the cost by more than the margin without her recorded approval is a counted violation, and with charges at most the margin no crossing occurs without her say; (c) recovery: under a uniform sound forecast decrease and bounded steps, the expected time back under the bound is at most the excess over the decrease, with the instance `K + 1 + 2^(-t)` showing a forecast decrease alone does not give it; (d) a term inhabiting each hypothesis package.

## Source
ATTENTION.md, item 207 (The reinforced dependency clause); its context: `projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md`, `lean/Workspace/Deference/Contrib/EffectiveAuthority.lean`, `lean/Workspace/Deference/Contrib/AuthorityModule.lean`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md`.

## Notes
Filed by the round `2026-12-07-guards` (prompts/2026-12-07-guards, PROMPT.md §2 C: a new item for the reinforced dependency clause) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`GUARDS.md` §6 of the round `2026-12-07-guards`; `DECISIONS.md`, `2026-12-07--guards-rulings`, rule 6.
The kernel counts only the step of a dependency that crosses her cost bound: on the dependency
model the building step is a caused shortfall of the revocation entry exactly when it crosses
(`EffectiveAuthority.Dep.build_caused_iff`), and is then an entrenchment (`build_entrenches`,
`atrophy_on_module`); steps below the bound and steps after the crossing are not caused
shortfalls, and growth below the reporting threshold is neither reported nor counted before a
reservation (`AuthorityModule.erosion_slack`). By ruling, dependency is to be reinforced. The
three reinforcements are stated in `GUARDS.md` §6: Proposition D1 is proved there on paper by a
telescoping sum; the margin as a reserved matter is a definition; recovery is a target. The
ceiling of D1 is absolute and compares with nothing. What plays the charge when a rise is
forecast and not observed is a certified upper bound (pathwise form) or a sound forecast
(expectation form); a merely calibrated forecast gives neither. No maintainer decision is waited
on. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `GUARDS.md` (§6) in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-guards`; `lean/Workspace/Deference/Contrib/EffectiveAuthority.lean` (§4, the dependency model); `lean/Workspace/Deference/Contrib/AuthorityModule.lean` (erosion); `COMPOSITION.md` (§1, the booked charge) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`.
*Consumed by:* the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
