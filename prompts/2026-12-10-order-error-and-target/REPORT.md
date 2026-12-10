# Report — order, error and target, in an exact class

**Attribution.** Prompt author: the maintainer (no model). Executor: Claude Fable 5.2
(Anthropic). Dispatched and reported 2026-12-10. Write scope: granted by message 22 of
this dispatch and message 77 of `prompts/2026-12-03-what-a-record-fixes/PROMPT.md`.
Three papers were read through reading subagents of the same model, which returned
extracts; the passages cited in the README were then read directly where the README
says so.

**Verdict.** PROVED-ON-PAPER-NOTHING-REGISTERED. The round's results are in
`projects/naturalized-agency/rounds/2026-12-10-order-error-and-target/README.md` and are not restated
here. Every component is **open**.

## What was done

- Read Garrabrant, arXiv:2109.11513, and Caplin and Martin (2015); extracts of Kenton et
  al., arXiv:2208.08345, and Orseau, McGill and Legg, arXiv:1805.12387.
- Wrote the statements and proofs of the README's §§2–5 and their 31 exact tests.

## Corrections to the dispatch

None found.

## Deviations

- Message 22 asks whether finite factored sets and Condensation compose, in the exact
  case, toward deriving what inverse reinforcement learning takes as given. What is
  shown is that four steps run on one class with each step's output usable by the next
  (README §6). Condensation enters only through the definition of a common part; none
  of its theorems is used, and no statement compares two models of one record. No
  reward is recovered and nothing is handed to an inverse reinforcement learning
  method: the class has no dynamics.
- Messages 3 and 5 ask that the line be made about agency and that a fourth round state
  three cases (refused, zero, agent with a degree). That statement was found to restate
  the definition of Kenton et al. and is not written up; this round is the one message
  22 asks for.
- Message 12 asks for a round testing the idea that a goal is what the accuracy of a
  belief is for. The tests run in conversation (floating point, on the family of the
  round `2026-12-04-from-a-record-to-a-reward`) are not in the repository; §5 is the
  exact, one-step form of that test on this round's class.
- Messages 6, 8, 16 and 19 of the dispatch are replaced by `[scrubbed]`. Three concern
  a private conversation; one is a file attachment carrying a local path. The attachment
  was the Caplin and Martin paper.
- Messages 1, 2, 4, 7, 9–11, 13–15, 17, 18, 20 and 21 ask for summaries, readings and
  discussion. These were given in conversation and are not recorded here.

## Names introduced, all provisional

The round `order-error-and-target`; *setting* (as in the round
`2026-12-03-what-a-record-fixes`), *world fact*, *reading*, *error*, *outcome*,
*finest independent partition*, *the reading outweighs the prior*.

## What this does not establish

The README's *What is not shown* governs. In addition:

- The rounds `2026-12-03-what-a-record-fixes` and `2026-12-04-from-a-record-to-a-reward`
  are not used by any statement here. The three rounds treat different classes of
  system and nothing connects their results.
- The formulation in message 11 (a belief is the mediating variable through which world
  facts affect action; a goal is what the accuracy of the belief is for) is examined
  only in the class of §1, where the reading screens the world fact from the act by
  construction.

## Not yet done in this pull request

1. No node is filed in `graph/` for this round's statements.
2. No `ATTENTION.md` item is filed for the right-hand column of the README's §7.
3. `state/concepts.json` and `state/vocabulary.json` are unchanged.
4. Items 1 to 3 of the first round's report stand as written there.

## Outstanding maintainer actions

None beyond the one in
`prompts/2026-11-18-function-and-purpose-finite-model/REPORT.md`.
