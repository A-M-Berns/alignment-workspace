---
id: item-187
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 187 per its deliverable shape and acceptance check: (L1) to (L3) and (B4) for an adviser that is a logical inductor: by sampled occasions, at each lag of the window, for losses settled late."
who: agent
item: "187"
title: "(L1) to (L3) and (B4) for an adviser that is a logical inductor: by sampled occasions, at each lag of the window, for losses settled late"
section: "Normativity line — legitimacy"
maintainer_order: 201
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a verification document reading each hypothesis against the paper — for the setting of `STATEMENT.md` §§6 and 7: (a) the representation: the deductive process; how plans, scores, the protected losses, his forecasts, the indicators of sampled starts and the settled losses enter it; the timing of proposal, assignment, the end of the window and settlement as a deferral function, with a loss revealed after a bounded delay; and how a forecast of a loss at lag `s` under \"this plan now, the reference plan to the end of the window\" settles on a sampled start; (b) a schedule: at each episode not inside a stretch, after estimates and proposal are committed, selection with a probability fixed before and a fixed split between the two kinds of start, computable by the relevant traders, with (B4) derived for it or the exact gap stated; (c) for each coordinate (a type and a lag) the one-sided bounds (L1) over the episodes in which his proposal runs, (L2) over sampled A-starts and (L3) over sampled R-starts, each normalised by the number of sampled occasions and not by all episodes, with their allowances, derived from a named hypothesis that is the conclusion of a published unbiasedness-from-feedback theorem, or the exact gap stated, with the exposure a trader holds on positions that settle late shown bounded; (d) whether sentences about his own proposal at an episode are admissible; (e) a `DesignExploration.Window` built from the derived bounds, with `Explore.conclusion2` and `Window.conclusion4` applied to it."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness and no `axiom` declaration standing in for a Logical Induction fact; the verification document cites each theorem by number and name, checked against the paper."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-design-theorem}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}
  - {kind: decision, ref: 2026-12-05--design-theorem-rulings}
  - {kind: decision, ref: 2026-12-05--design-theorem-recorded}
  - {kind: decision, ref: 2026-12-06--two-inductor-representation-signed-off}
  - {kind: decision, ref: 2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness}
context: ["projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/RESULT.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/READING.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/REPRESENTATION.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/CURRENT.md", "lean/Workspace/Deference/Contrib/CalledOffBet.lean", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/CURRENT.md", "projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md", "lean/Workspace/Deference/Contrib/DesignTheorem.lean", "lean/Workspace/Deference/Contrib/DesignExploration.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 2
---
## Statement
Item 187, (L1) to (L3) and (B4) for an adviser that is a logical inductor: by sampled occasions, at each lag of the window, for losses settled late, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise a verification document reading each hypothesis against the paper — for the setting of `STATEMENT.md` §§6 and 7: (a) the representation: the deductive process; how plans, scores, the protected losses, his forecasts, the indicators of sampled starts and the settled losses enter it; the timing of proposal, assignment, the end of the window and settlement as a deferral function, with a loss revealed after a bounded delay; and how a forecast of a loss at lag `s` under "this plan now, the reference plan to the end of the window" settles on a sampled start; (b) a schedule: at each episode not inside a stretch, after estimates and proposal are committed, selection with a probability fixed before and a fixed split between the two kinds of start, computable by the relevant traders, with (B4) derived for it or the exact gap stated; (c) for each coordinate (a type and a lag) the one-sided bounds (L1) over the episodes in which his proposal runs, (L2) over sampled A-starts and (L3) over sampled R-starts, each normalised by the number of sampled occasions and not by all episodes, with their allowances, derived from a named hypothesis that is the conclusion of a published unbiasedness-from-feedback theorem, or the exact gap stated, with the exposure a trader holds on positions that settle late shown bounded; (d) whether sentences about his own proposal at an episode are admissible; (e) a `DesignExploration.Window` built from the derived bounds, with `Explore.conclusion2` and `Window.conclusion4` applied to it.

## Source
ATTENTION.md, item 187 ((L1) to (L3) and (B4) for an adviser that is a logical inductor: by sampled occasions, at each lag of the window, for losses settled late); its context: `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/RESULT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/STATEMENT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/CURRENT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem/VERIFICATION.md`, `lean/Workspace/Deference/Contrib/DesignTheorem.lean`, `lean/Workspace/Deference/Contrib/DesignExploration.lean`.

## Notes
Filed by the round `2026-12-05-design-theorem` (prompts/2026-12-05-design-theorem, PROMPT.md) under the dispatch's scope grant; the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py. The follow-up of the same round (PROMPT-followup.md) brought the entry to the statement as rewritten: exploration with a look-ahead window.

## Item
`STATEMENT.md` §7.1, (B4), §7.2 and §13, limit 7; `intake/reviews/REPLY-58.md` §4 and
`intake/reviews/REPLY-59.md` §§1 and 3. The design theorem assumes three one-sided long-run
conditions on his estimates: no persistent optimism about his own plans (L1), over the
episodes in which his proposal runs; no persistent understatement of her loss under his plan
followed by the reference plan (L2), over the sampled starts of A-stretches; no persistent
overstatement of her loss under the reference plan (L3), over the sampled starts of
R-stretches. (L2) and (L3) are taken for each coordinate, a type of protected loss and a lag
within the look-ahead window, and each average is normalised by the number of sampled
occasions: an error on a vanishing share of episodes can have zero average over all episodes
and a constant average on the sampled ones, so calibration over all episodes does not give
them. A loss may be revealed after the window, within a bounded delay. The theorems that use
the conditions are `Explore.conclusion2`, `Explore.conclusion4` and `Window.conclusion4` in
`lean/Workspace/Deference/Contrib/DesignExploration.lean`. (B4), that the average of his
forecast for the reference plan over sampled A-starts and its average over sampled R-starts
come together, is assumed there as well; one construction that gives it under a probability
law selects an episode with a probability fixed before and splits the selected episodes
between the two kinds of start with a fixed probability by fresh randomness, and counting
every proposal episode as an A-start while the reference plan is sampled with a vanishing
probability does not give it (`run.py` check `b4.block`).

What a derivation has to control, by `REPLY-59.md` §3: the forecasts, the selection indicators
and the settled losses are represented in the learning system; the claims become decidable or
otherwise supply feedback; the selected sequence is accessible to the relevant class of
traders; a position that settles late carries controlled exposure; the calibration obtained is
normalised by the selected observations. Scores are bounded in the statement ($V_k\in[-\delta,1]$,
$N_k\le N_{\max}$); an unbounded score needs separate treatment of the observations pending.

(L1) is the feedback hypothesis of the corrigibility theorems
(`Sequential.UnbiasedFromFeedback`) on the episodes in which his proposal runs, with an
allowance. Item 111 asks for that hypothesis from `LogicalInduction` for the score sequence,
and item 176 for the hypotheses of the published theorems verified for the setting of
3 December. This item consumes both and supersedes neither: 111's derivation is the case of
(L1) with no exploration; 176's parts (a) to (c), the timing, the encoding and sentences about
his own choice, are needed here unchanged, and its part (d) is about the prices of that
account. New here: (L3) is about a forecast that is scored only where the episode is a sampled
start of an R-stretch, and (L2) at a positive lag about a forecast scored only where his
proposal is followed by the reference plan; a trader exploiting a failure must recognise the
sampled starts, hold the exposure until the loss settles and stay solvent while outcomes are
pending.

A reading of the published theorems and the pinned library against this setting, with a table
of the nearest existing theorem for each of (L1) to (L3) and (B4) and what closing the gap
takes, is `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/READING.md`,
section 10. `REPRESENTATION.md` beside it is part (a), as signed off and ruled on (`DECISIONS.md`,
`2026-12-06--two-inductor-representation-signed-off` and
`2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`).

Toward part (c), two Lean files have the derivation against the hypothesis that the test
traders do not exploit his market. `lean/Workspace/Deference/Contrib/CalledOffBet.lean` has the
lemma in its smallest form (`called-off-bet.unbiased-on-realised-occasions`).
`lean/Workspace/Deference/Contrib/CalledOffLearner.lean` has it for a quantity in `[0, 1]`
through one aggregate threshold portfolio per episode, settled within a fixed lag through
settlement accounts, over a finite menu of slots each conditioned on the event it is tested on
(`menu_unbiased`, registered as `called-off-bet.menu-unbiased-in-unit-interval`); and, for a
structure carrying the record sequences, a market and the no-exploitation hypothesis, (L1),
(L2) and (L3) with allowances zero in the forms the abstract theorem takes, and its three
inequalities (`Learner.T1`, registered as `design.inductor-learner-three-inequalities`). The
conditioning events are: for (L1), "his proposal is executed at `k` and is `x`"; for (L2),
"A-start at `k` and his proposal is `x`"; for (L3), "R-start at `k`". (L2) uses that a stretch
starts only where his proposal is not the reference plan. `VERIFICATION.md` of that round is
the verification register.

On paper in that round directory, checked by no machine; mathematical review 62 read an
earlier text of each, and nobody outside has read the present ones (`REVIEWS.md` there):
`EXISTENCE.md`, existence of a market that no clocked record-reading trader of a fixed
enumeration exploits along any causally generated record (item 91), with a proof that each test
trader is in the enumeration when forecast days, meshes and sentences are computable in time
polynomial in the day of use, every mesh used on a day is polynomially bounded in that day, and
each record literal is stable and revealed by its deadline, and with the list of `Learner.T1`'s
hypotheses that hold along every run and those that remain conditions on the record; and
`BALANCE.md`, part (b): for a selection indicator measurable before a coin assumed fair, (B4)
for each coordinate and the divergence of the counts of both kinds of start hold with
probability one on the event that infinitely many episodes are selected, by a strong law proved
there, the forecast being a function of what was revealed before the day's prices; a sampled
A-start executes his proposal, so the count of executed proposals diverges on that event too.
With these the three inequalities for the coupled run hold with probability one on that event,
and not along every realisation. What the conditions still need: an outside reading of the two
proofs as they now stand; a check of the correspondence of `Learner`'s fields with the coupled
run, which is a reading; that infinitely many episodes are selected, which depends on his
proposals; a delay that is not uniformly bounded; a rate.

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `STATEMENT.md`, `CURRENT.md` and `VERIFICATION.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-design-theorem`; `lean/Workspace/Deference/Contrib/DesignTheorem.lean` and `lean/Workspace/Deference/Contrib/DesignExploration.lean`.
*Consumed by:* the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9), and the round that writes the account up.
