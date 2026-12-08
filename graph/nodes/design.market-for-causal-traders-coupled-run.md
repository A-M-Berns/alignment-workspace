---
id: design.market-for-causal-traders-coupled-run
kind: and
children: [design.market-for-causal-traders-coupled-run.record, design.market-for-causal-traders-coupled-run.bridge, design.market-for-causal-traders-coupled-run.complete]
work: [{kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-existence}, {kind: priorities, ref: 91}, {kind: decision, ref: 2026-12-07--real-existence-rulings}]
size: M
size_reason: "one registry entry, its Lean declaration and its bridge"
version: 1
author: "@claude-fable-5-2"
---
## Statement
A market for traders that read the record, along a record generated from its own prices: given a countable family of traders each of which is a function of the deductive process and is causal, in that its strategy of a day depends on the process only through the stages up to that day; an initial stage; and a record rule that gives, from the stages so far and the prices of the day, the sentences the record adds, and depends on the stages only through those up to that day: there is a deductive process that starts at the initial stage and whose stage of each next day is its stage of the day together with what the rule adds after the prices, on that day, of the market built for the family on that process, and along it no trader of the family, realised on the process, exploits that market relative to the process. Nothing is assumed computable.

## Source
projects/normativity/CLAIMS.md, entry `design.market-for-causal-traders-coupled-run` (class lean-proved, status active, origin round 2026-12-07-existence; answers item 91).
Documentation: verification: projects/normativity/legitimacy/rounds/2026-12-07-existence/MEMBERSHIP.md; context: projects/normativity/legitimacy/rounds/2026-12-07-existence/LIBRARY.md.
The signature of `Workspace.Deference.Contrib.FirmOverTraders.exists_coupled_run` in lean/Workspace/Deference/Contrib/FirmOverTraders.lean.

## Notes
Filed by the round `2026-12-07-existence` (prompts/2026-12-07-existence, PROMPT.md) from the registry entry and the declaration's signature; its hypotheses are unread (ruling F1, 2026-10-23): the record's Source carries the signature verbatim, and a reader files the hypothesis leaves. The registry's `answers_item` is the `priorities` pointer to item 91 (ruling F2), which the result answers in part: it is the construction for a deductive process given as data and a sequence of traders that depends on the record, which that item names as the Lean work its existence statement would need. The market is the pinned library's market maker against a trading firm over the family, the library's own firm being over its enumeration of traders that read the day alone. The declaration says nothing of computability, of traders that compute on earlier prices, or of any test trader of this repository being such a family; the round's page argues the last on paper.
