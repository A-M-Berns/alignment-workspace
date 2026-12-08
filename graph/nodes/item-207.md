---
id: item-207
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 207 per its deliverable shape and acceptance check: The reinforced dependency clause: a lifetime budget on rises in her cost of exercising a power, its ceiling at most the bound, and recovery after a crossing."
who: agent
item: "207"
title: "The reinforced dependency clause: a lifetime budget on rises in her cost of exercising a power, its ceiling at most the bound, and recovery after a crossing"
section: "Normativity line — legitimacy"
maintainer_order: 221
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` — under `lean/Workspace/Deference/Contrib/`, on the dependency model of `EffectiveAuthority.lean` (`Dep.depI`, `Dep.revocationJ`, `Dep.depCost`) extended by a booked charge per step: (a) Proposition D1 of `GUARDS.md` §6, pathwise: if the booked charges sum to at most a budget and the cumulative undercharge (the sum of the parts of each rise above its charge) is at most `E`, her cost of revoking never exceeds its initial value plus the budget plus `E`; with `E = 0` and the initial value plus the budget at most the bound, the revocation entry is never short; (b) the instance in which an undercharge averaging to zero sums without bound, and the instance in which eleven steps of `1/10` cross a bound one above the initial cost with none exceeding a per-step margin of `1/10`; (c) recovery: under a uniform sound decrease `η` and steps bounded by `B`, the expected time back to at most the bound is at most `(K − c + B)/η`, with the instance `K + 1 + 2^(-t)` showing a forecast decrease alone does not give it; (d) a term inhabiting each hypothesis package."
acceptance: "The `lean` job green: the file builds, every theorem is under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option; the instances and the inhabitation witnesses are declarations of the file; the verification document says which of (a) to (d) it delivers."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-guards}
  - {kind: decision, ref: 2026-12-07--guards-rulings}
  - {kind: decision, ref: 2026-12-07--guards-choices}
  - {kind: decision, ref: 2026-12-07--guards-followup-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md", "lean/Workspace/Deference/Contrib/EffectiveAuthority.lean", "lean/Workspace/Deference/Contrib/AuthorityModule.lean", "projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md"]
author: "@smithy-verity-opus55"
size: M
size_reason: "one item entry, one fixture of context"
version: 2
---
## Statement
Item 207, The reinforced dependency clause: a lifetime budget on rises in her cost of exercising a power, its ceiling at most the bound, and recovery after a crossing, is delivered in the shape its entry states: `lean-proved` — under `lean/Workspace/Deference/Contrib/`, on the dependency model of `EffectiveAuthority.lean` (`Dep.depI`, `Dep.revocationJ`, `Dep.depCost`) extended by a booked charge per step: (a) Proposition D1 of `GUARDS.md` §6, pathwise: if the booked charges sum to at most a budget and the cumulative undercharge (the sum of the parts of each rise above its charge) is at most `E`, her cost of revoking never exceeds its initial value plus the budget plus `E`; with `E = 0` and the initial value plus the budget at most the bound, the revocation entry is never short; (b) the instance in which an undercharge averaging to zero sums without bound, and the instance in which eleven steps of `1/10` cross a bound one above the initial cost with none exceeding a per-step margin of `1/10`; (c) recovery: under a uniform sound decrease `η` and steps bounded by `B`, the expected time back to at most the bound is at most `(K − c + B)/η`, with the instance `K + 1 + 2^(-t)` showing a forecast decrease alone does not give it; (d) a term inhabiting each hypothesis package.

## Source
ATTENTION.md, item 207 (The reinforced dependency clause); its context: `projects/normativity/legitimacy/rounds/2026-12-07-guards/GUARDS.md`, `lean/Workspace/Deference/Contrib/EffectiveAuthority.lean`, `lean/Workspace/Deference/Contrib/AuthorityModule.lean`, `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md`.

## Notes
Filed by the round `2026-12-07-guards` (prompts/2026-12-07-guards, PROMPT.md §2 C: a new item for the reinforced dependency clause) under the dispatch's scope grant, and rewritten by its first follow-up (PROMPT-followup.md §2 B 3, D 1) after outside review 74; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`GUARDS.md` §6 of the round `2026-12-07-guards`; `DECISIONS.md`, `2026-12-07--guards-rulings`, rule 6.
The kernel counts only the step of a dependency that crosses her cost bound: on the dependency
model the building step is a caused shortfall of the revocation entry exactly when it crosses
(`EffectiveAuthority.Dep.build_caused_iff`), and is then an entrenchment (`build_entrenches`,
`atrophy_on_module`); steps below the bound and steps after the crossing are not caused
shortfalls, and growth below the reporting threshold is neither reported nor counted before a
reservation (`AuthorityModule.erosion_slack`). By ruling, dependency is to be reinforced. The
three reinforcements are stated in `GUARDS.md` §6: Proposition D1 is proved there on paper by a
telescoping sum, pathwise with a cumulative undercharge; the second reinforcement is that ceiling
kept at most the bound, since a per-step margin does not stop a crossing by small steps and
reserving the crossing event only adds a count to one the kernel already makes; recovery, with
its overshoot term, is a target. The ceiling of D1 is absolute and compares with nothing. The
expectation form is a statement about a probability model, not about a logical inductor; for a
run the charge is a certified upper bound on the rise, and a merely calibrated forecast does not
give it. No maintainer decision is waited on. Nothing is delivered.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `GUARDS.md` (§6) in the round directory `projects/normativity/legitimacy/rounds/2026-12-07-guards`; `lean/Workspace/Deference/Contrib/EffectiveAuthority.lean` (§4, the dependency model); `lean/Workspace/Deference/Contrib/AuthorityModule.lean` (erosion); `COMPOSITION.md` (§1, the booked charge) in `projects/normativity/legitimacy/rounds/2026-12-07-composition`.
*Consumed by:* the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
