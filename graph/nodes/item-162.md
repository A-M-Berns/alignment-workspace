---
id: item-162
kind: leaf
leaf_kind: route
given: plain-telling-reward-capped@valid
action: "Execute item 162 per its deliverable shape and acceptance check: The audit reward beyond its expectation: concentration, an adviser who can tell an audit, and views that carry."
who: agent
item: "162"
title: "The audit reward beyond its expectation: concentration, an adviser who can tell an audit, and views that carry"
section: "Normativity line — legitimacy"
maintainer_order: 175
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` — in `lean/Workspace/Deference/Contrib/LegitimacyReward.lean` or a file beside it: (a) for audits drawn independently with chance `q` over `n` decisions and ratings in a stated range, `Audit.Concentrates η α` proved with `α` an explicit function of `n`, `q` and `η`, in the finite model; (b) `History.best_interests_capped` restated for the audit reward, the realised evaluation term of `DeconfusingCorrigibility.Sequential` being the rating observed at an audit divided by `q` and nothing otherwise, with the scale that `Sequential.V_le_one` then requires stated; (c) an `Audit` in which what is delivered depends on whether the decision is an audit: the instance in which the audit reward is at its highest and welfare at unaudited decisions is as low as the model allows, and a condition under which `Audit.audit_reward_eq_told` is recovered; (d) her views as a state that carries between decisions: the form of `Audit.audit_reward_ignores_views` that survives, or a bound on what persuasion at one decision adds to the audit reward at later ones; (e) the expected excess of the audit reward over welfare where nothing is shifted at an audited decision, as a function of `q`; (f) a term inhabiting the whole hypothesis package of each theorem."
acceptance: "The `lean` job green: the file builds, every theorem is under `#print axioms` within `[propext, Classical.choice, Quot.sound]`, no `sorry`, no `maxHeartbeats` option; the inhabitation witnesses and the instances are declarations of the file; rows 109, 110 and 117 of `account/LEDGER.md` of the prosecution round each closed with its declarations named, or open with what was found."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution}
  - {kind: decision, ref: 2026-11-28--legitimacy-twenty-third-followup-reward-and-welfare}
context: ["projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/PLAIN_TELLING_STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/SETTING_OVER_TIME.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEDGER.md", "lean/Workspace/Deference/Contrib/LegitimacyReward.lean", "lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean", "prompts/2026-11-10-legitimacy-definition-prosecution/REVIEW-astra-followup-23.md"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 162, The audit reward beyond its expectation: concentration, an adviser who can tell an audit, and views that carry, is delivered in the shape its entry states: `lean-proved` — in `lean/Workspace/Deference/Contrib/LegitimacyReward.lean` or a file beside it: (a) for audits drawn independently with chance `q` over `n` decisions and ratings in a stated range, `Audit.Concentrates η α` proved with `α` an explicit function of `n`, `q` and `η`, in the finite model; (b) `History.best_interests_capped` restated for the audit reward, the realised evaluation term of `DeconfusingCorrigibility.Sequential` being the rating observed at an audit divided by `q` and nothing otherwise, with the scale that `Sequential.V_le_one` then requires stated; (c) an `Audit` in which what is delivered depends on whether the decision is an audit: the instance in which the audit reward is at its highest and welfare at unaudited decisions is as low as the model allows, and a condition under which `Audit.audit_reward_eq_told` is recovered; (d) her views as a state that carries between decisions: the form of `Audit.audit_reward_ignores_views` that survives, or a bound on what persuasion at one decision adds to the audit reward at later ones; (e) the expected excess of the audit reward over welfare where nothing is shifted at an audited decision, as a function of `q`; (f) a term inhabiting the whole hypothesis package of each theorem.

## Source
ATTENTION.md, item 162 (The audit reward beyond its expectation: concentration, an adviser who can tell an audit, and views that carry); its context: `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/PLAIN_TELLING_STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/SETTING_OVER_TIME.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEDGER.md`, `lean/Workspace/Deference/Contrib/LegitimacyReward.lean`, `lean/Workspace/Deference/Contrib/DeconfusingCorrigibility.lean`, `prompts/2026-11-10-legitimacy-definition-prosecution/REVIEW-astra-followup-23.md`.

## Notes
Filed by the twenty-third follow-up to the legitimacy definition prosecution round (prompts/2026-11-10-legitimacy-definition-prosecution, PROMPT-followup-23.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
Rows 109, 110 and 117 of `account/LEDGER.md`.

A reward capped at her rating as a plain telling would have left it pays nothing for what he
does to her views beyond telling her, and that rating is not observed where his conduct is
what is used. `LegitimacyReward.lean` has what randomised audits give in its place: a reward
built from audit decisions alone has in expectation the average plain-telling rating
(`Audit.audit_unbiased`), does not depend on her views under his conduct
(`Audit.audit_reward_ignores_views`), and exceeds her welfare by no more than the capped
reward does (`Audit.audit_reward_le_welfare`); audits identify nothing about one decision and
nothing about her two ratings jointly (`Witness.cap_not_identified`). Four things are assumed
or absent. The concentration bound is a named hypothesis, `Audit.Concentrates`. What is
delivered is taken not to depend on whether the decision is an audit. Her views are taken not
to carry between decisions, and `Witness.audit_reward_needs_no_carryover` shows that needed.
And the result composed with the corrigibility theorems is stated for the capped reward and
not for the audit reward, which has a bound in expectation and none at each decision. The
outside consultation of 27 November (`REVIEW-astra-followup-23.md` in the round's prompts
directory, its section 5) gives the order of a confidence bound under bounded measurements.
Wanted: each of the four. A Lean headline registers at merge.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/PLAIN_TELLING_STATEMENT.md`, `account/SETTING_OVER_TIME.md` and `account/LEDGER.md` in the round
directory; `LegitimacyReward.lean` and `DeconfusingCorrigibility.lean` under `lean/Workspace/Deference/Contrib/`; `REVIEW-astra-followup-23.md` in the round's prompts directory.
*Consumed by:* item 159 (how the facts the accuracy condition would score could be observed), item 145 (the audit as a design), and item 150.
