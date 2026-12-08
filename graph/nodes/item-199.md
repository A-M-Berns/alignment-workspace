---
id: item-199
kind: leaf
leaf_kind: route
given: design.protected-judgments-in-fact@valid
action: "Execute item 199 per its deliverable shape and acceptance check: Forecasts by communication: that they remain forecasts of the testing events the calibration argument needs."
who: agent
item: "199"
title: "Forecasts by communication: that they remain forecasts of the testing events the calibration argument needs"
section: "Normativity line — legitimacy"
maintainer_order: 213
difficulty: "open"
heading_notes: ""
project: normativity.legitimacy
dispatchable: true
item_status: open
deliverable: "`lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for his forecasts of a judgment read before the act, identified by the communication of a plan and not by the plan: (a) the test families whose condition is \"sampled A-start and the communication given is `c`\", for each communication `c` other than the reference plan's, with the called-off-bet lemma for them, so that the forecast entering the charge of a plan is calibrated on the occasions on which a plan with its communication was sampled; (b) the third inequality of the learner theorem restated with those forecasts, saying over which sample each side is taken, or an instance in which the forecast by plan and the forecast by communication differ and the inequality fails for one of them; (c) for the reference plan's communication, the statement that the forecast in the charge is the one conditioned on a sampled R-start, and what stands in place of the learner condition on A-starts, with the invariance of the loss under replacement of the act as its hypothesis."
acceptance: "Any Lean statement under the `lean` job, within the three axioms, with an inhabitation witness; any exact model under `tests/run.py`; the verification document says which of (a) to (c) it delivers and which hypotheses of each remain."
work:
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation}
  - {kind: decision, ref: 2026-12-07--usefulness-plans-as-communication-and-act}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-composition}
  - {kind: decision, ref: 2026-12-07--one-adviser-composition-rulings}
  - {kind: decision, ref: 2026-12-07--one-adviser-composition-design}
  - {kind: decision, ref: 2026-12-07--one-adviser-first-followup-design}
  - {kind: decision, ref: 2026-12-07--one-adviser-second-followup-design}
  - {kind: decision, ref: 2026-12-07--one-adviser-third-followup-design}
  - {kind: round, ref: projects/normativity/legitimacy/rounds/2026-12-07-existence}
  - {kind: decision, ref: 2026-12-07--real-existence-rulings}
  - {kind: decision, ref: 2026-12-07--existence-round-choices}
context: ["projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/RESULT.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md", "projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/intake/reviews/REPLY-67.md", "lean/Workspace/Deference/Contrib/InductorUseful.lean", "lean/Workspace/Deference/Contrib/CalledOffLearner.lean"]
author: "@claude-fable-5-2"
size: M
size_reason: "one item entry, one fixture of context"
version: 1
---
## Statement
Item 199, Forecasts by communication: that they remain forecasts of the testing events the calibration argument needs, is delivered in the shape its entry states: `lean-proved` where a statement is in Lean, otherwise a proof in a verification document with exact models under `tests/run.py` — for his forecasts of a judgment read before the act, identified by the communication of a plan and not by the plan: (a) the test families whose condition is "sampled A-start and the communication given is `c`", for each communication `c` other than the reference plan's, with the called-off-bet lemma for them, so that the forecast entering the charge of a plan is calibrated on the occasions on which a plan with its communication was sampled; (b) the third inequality of the learner theorem restated with those forecasts, saying over which sample each side is taken, or an instance in which the forecast by plan and the forecast by communication differ and the inequality fails for one of them; (c) for the reference plan's communication, the statement that the forecast in the charge is the one conditioned on a sampled R-start, and what stands in place of the learner condition on A-starts, with the invariance of the loss under replacement of the act as its hypothesis.

## Source
ATTENTION.md, item 199 (Forecasts by communication: that they remain forecasts of the testing events the calibration argument needs); its context: `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/RESULT.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/USEFULNESS.md`, `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/intake/reviews/REPLY-67.md`, `lean/Workspace/Deference/Contrib/InductorUseful.lean`, `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`.

## Notes
Filed by the ninth follow-up of the round `2026-12-05-two-inductor-representation` (prompts/2026-12-05-two-inductor-representation, PROMPT-followup-9.md) under the dispatch's scope grant (its §2, D: the compatibility obligation of outside review 67 for forecasts by communication is held by no item; item 189 holds usefulness of a communication other than the reference plan's and not this); the entry's text is the Item section below, rendered into ATTENTION.md by checkers/attention_render.py.

## Item
`USEFULNESS.md` §§1 and 2 and `RESULT.md` §3 (the row *forecasts by communication*) and §4.4
(*The ask-first family*) of the round `2026-12-05-two-inductor-representation`;
`intake/reviews/REPLY-67.md` there, §1 (*The ask-first family*) and §3. A plan is a
communication and an act. For a judgment read before the act, the round defines his forecast
of the loss by the plan's communication: for the reference plan's communication it is the
forecast conditioned on a sampled start of a reference stretch; for another communication it
is the forecast conditioned on "sampled A-start and the communication given is that one". With
this definition every plan that has the reference plan's communication has charge zero on such
judgments (`ByCom.admissible_of_com` of
`lean/Workspace/Deference/Contrib/InductorUseful.lean`), which is what makes the ask-first
menu admissible at every episode.

What is not shown. The calibration argument of the learner theorem (`Learner.T1` of
`lean/Workspace/Deference/Contrib/CalledOffLearner.lean`) tests a forecast on the event it is
conditioned on: its loss families have the conditions "sampled A-start with proposal `x`" and
"sampled R-start". A forecast identified by communication is conditioned on a different event,
a union over the plans that share the communication, and no test family of the learner has
that condition; two plans sharing a communication can have different conditional forecasts
when conditioned on their own execution events. So the zero charge is a fact about the
definition, and that forecasts so defined are the ones the test traders hold to account is an
obligation of the construction. For the reference communication the round argues on paper that
the forecast in the charge is the R-conditioned one, tested on R-starts, and that protection in
fact then rests on the invariance of the loss under replacement of the act, a hypothesis on the
record, and not on calibration at A-starts. For another communication nothing is written.

What is asked: (a) to (c) of the deliverable. The statement keeps its own terms: its invariant
is forecast restraint relative to the reference plan, and no comparison is made with the
principal unadvised or with a world without the adviser. No maintainer decision is waited on.

Where it stands (round `2026-12-07-composition`; `projects/normativity/legitimacy/rounds/2026-12-07-composition/COMPOSITION.md` §8). On paper, with
no Lean statement and no exact model, so the acceptance check is not met. For (a): for each
communication `c` other than the reference plan's, the family conditioned on "sampled A-start
and the communication given is `c`" is defined, with a baseline of its own, the reference
forecast conditioned on "sampled R-start and the replaced draw has communication `c`"; the
called-off-bet lemma gives each forecast vanishing signed mean error over its own sample; that
their test traders do not exploit his market is a further hypothesis. For (b): the third
inequality is restated class by class, over the pair of samples of starts whose draw has
communication `c`; the instance in which the two kinds of forecast differ and the inequality
fails for one is not built. For (c): for the reference plan's communication the forecast in the
charge is the R-conditioned one, tested on no occasion at which the plan runs; the invariance
of the loss under replacement of the act does not suffice for what stands in its place (an
instance in which it holds and the mean losses of the two samples differ by 4/5 is given, the
recorded coin reaching the scored fact through a later decision). Under assignment invariance,
that the eventual scored loss is unchanged when the assignment is changed, effects through his
later decisions included, and a coin fair given the other outside inputs, the mean losses of
the two samples of starts with the reference communication agree in the limit; the proof is by
a centred conditional moment and finitely many delayed martingale sequences. Left: all of it in
Lean or in an exact model; part (b)'s instance; assignment invariance, which is a hypothesis on
the record that nothing in the composed rule gives for a fact his later conduct can move. The
first instance of the round (`INSTANCE.md` there, Part I) is a case in which assignment
invariance holds by construction: one communication for both slots, the judgment read before
the act, the question's answer recorded before the coin. Its second (Part II) uses forecasts by
communication with a baseline per class and three communications; the forecasts are stipulated
prices, calibrated on their realised occasions by construction, and non-exploitation by a
family conditioned on a communication is counted not shown there. The slot it excludes never
runs, so the forecast that excludes it is a price of an event that never occurs and no
occasion tests it.

The round `2026-12-07-existence` (`MEMBERSHIP.md` §2.2 in
`projects/normativity/legitimacy/rounds/2026-12-07-existence`) shows on paper that the two
families of a communication class other than the reference plan's, the one conditioned on
"A-start and the communication given is the class's" and its baseline conditioned on "R-start
and the replaced draw has that communication", are covered by the existence theorem: each is
an unweighted family whose two condition atoms are generated on the forecast day after its
prices and recorded with them, an instance of the earlier membership proposition as it is
stated. Their non-exploitation hypothesis is therefore discharged, given their record
conditions with the communication atoms settled, and in the three-slot witness the row on
these families is shown for a constructed market. Unchanged: that no family tests the forecast
of a plan with the reference communication, the hypotheses (AI) and (PE), the instance of (b),
and that nothing of this is in Lean (item 205 for the families as Lean objects).

*Deliverable shape:* as the entry's deliverable field states.
*Acceptance check:* as the entry's acceptance field states.
*Context:* `RESULT.md`, `USEFULNESS.md` and `intake/reviews/REPLY-67.md` in the round directory `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation`; `lean/Workspace/Deference/Contrib/InductorUseful.lean` and `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`.
*Consumed by:* item 198, items 188 and 189, and the round that states the design theorem for two logical inductors (`DECISIONS.md`, `2026-12-05--design-theorem-rulings`, rule 9).
