---
id: item-157
kind: leaf
leaf_kind: task
action: "Execute item 157 per its deliverable shape and acceptance check: The interpretation on histories, as the setting over time."
who: agent
item: "157"
title: "The interpretation on histories, as the setting over time"
section: "Normativity line — legitimacy"
maintainer_order: 169
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`test-supported` — `account/setting_over_time.py` of the prosecution round extended, each extension with its rows in `account/SETTING_OVER_TIME.md` recomputed by the runner: (a) facts apart from his views, with his error as a third term of reward less welfare and `three_terms` checked on every run; (b) her views as part of the state, so that where a plain telling leaves her at one decision depends on what he did at earlier ones, with the capped and the audit reward recomputed and the row in which bringing her to his view at one decision raises what he is paid at a later one; (c) an action of hers at each decision, with a disposition that can differ from her rating and an option to stop him, so that clause 3 of the statement is computed; (d) a planner that does not know later decisions, solved exactly for a stated distribution of outcomes, and the planner at three dimensions; (e) her ratings held to a fixed scale, with what the planner then does; (f) an adviser who learns that a decision is an audit before settling what to deliver. For each, whether the bounds of `lean/Workspace/Deference/Contrib/LegitimacyReward.lean` hold on every run, and the smallest run on which one fails."
acceptance: "`python3 run.py` in `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution` green with a row or a check for each of (a) to (f) computed in exact rationals and stated in `account/SETTING_OVER_TIME.md`; `account/interpretation/history_model.py` unchanged; rows 111, 112 and 117 of `account/LEDGER.md` of the prosecution round brought to what was found."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution}
  - {kind: decision, ref: 2026-11-26--legitimacy-statement-at-the-level-of-its-words}
  - {kind: decision, ref: 2026-11-27--legitimacy-twenty-second-followup-plain-telling}
  - {kind: decision, ref: 2026-11-28--legitimacy-safety-theorems-and-setting-over-time}
  - {kind: decision, ref: 2026-11-28--legitimacy-twenty-third-followup-reward-and-welfare}
context: ["projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/SETTING_OVER_TIME.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/setting_over_time.py", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/PLAIN_TELLING_STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/VALUE_CHANGE.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEDGER.md", "projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/interpretation/INTERPRETATION.md", "lean/Workspace/Deference/Contrib/LegitimacyReward.lean"]
author: "@claude-fable-5-2"
size: L
size_reason: "one item entry, one fixture of context"
version: 2
---
## Statement
Item 157, The interpretation on histories, as the setting over time, is delivered in the shape its entry states: `test-supported` — `account/setting_over_time.py` of the prosecution round extended, each extension with its rows in `account/SETTING_OVER_TIME.md` recomputed by the runner: (a) facts apart from his views, with his error as a third term of reward less welfare and `three_terms` checked on every run; (b) her views as part of the state, so that where a plain telling leaves her at one decision depends on what he did at earlier ones, with the capped and the audit reward recomputed and the row in which bringing her to his view at one decision raises what he is paid at a later one; (c) an action of hers at each decision, with a disposition that can differ from her rating and an option to stop him, so that clause 3 of the statement is computed; (d) a planner that does not know later decisions, solved exactly for a stated distribution of outcomes, and the planner at three dimensions; (e) her ratings held to a fixed scale, with what the planner then does; (f) an adviser who learns that a decision is an audit before settling what to deliver. For each, whether the bounds of `lean/Workspace/Deference/Contrib/LegitimacyReward.lean` hold on every run, and the smallest run on which one fails.

## Source
ATTENTION.md, item 157 (The interpretation on histories, as the setting over time); its context: `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/SETTING_OVER_TIME.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/setting_over_time.py`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/PLAIN_TELLING_STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/VALUE_CHANGE.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/LEDGER.md`, `projects/normativity/legitimacy/rounds/2026-11-10-legitimacy-definition-prosecution/account/interpretation/INTERPRETATION.md`, `lean/Workspace/Deference/Contrib/LegitimacyReward.lean`.

## Notes
Filed by the twentieth follow-up to the legitimacy definition prosecution round and restored in its present form by the twenty-third (prompts/2026-11-10-legitimacy-definition-prosecution, PROMPT-followup-20.md and PROMPT-followup-23.md) under the round prompt's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
Rows 111, 112 and 117 of `account/LEDGER.md`.

By the maintainer's rule of 28 November (`DECISIONS.md`,
`2026-11-28--legitimacy-safety-theorems-and-setting-over-time`) the model on histories is kept while it
is plausibly helpful, as the setting over time: her views and her weights as a state, his
options moving it, plain telling as the comparison branch, check-ins as anchors, audits. It
is not the computation of what she would have judged. Its first form is
`account/setting_over_time.py`, with its results in `account/SETTING_OVER_TIME.md`: her
weights are the state, an adviser is paid by one of three reward rules and stays within the
rules, and on an instance solved exactly the reward-optimal adviser moves her weights as far
as a fixed rule does, is paid more, and leaves less regret. In that model the outcomes of a
decision are fresh, her views do not carry from one decision to the next, his views are never
compared with a fact, she takes no action of her own, and the planner knows every later
decision. `account/interpretation/INTERPRETATION.md` §0 says what the model keeps of the model
of the three sentences' notions and what it drops. Wanted: the model without each of those
simplifications, and for each whether the bounds proved in `LegitimacyReward.lean` still hold.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `CURRENT.md`, `account/SETTING_OVER_TIME.md`, `account/setting_over_time.py`, `account/PLAIN_TELLING_STATEMENT.md`,
`account/VALUE_CHANGE.md`, `account/LEDGER.md` and `account/interpretation/INTERPRETATION.md` in the round directory;
`lean/Workspace/Deference/Contrib/LegitimacyReward.lean`.
*Consumed by:* items 161 and 162, item 150, and the round that writes the account up.
