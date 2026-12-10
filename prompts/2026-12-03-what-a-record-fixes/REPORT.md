# Report — what a record fixes about a fallible-belief agent

**Attribution.** Prompt author: the maintainer (no model). Executor: Claude Fable 5.2
(Anthropic). Dispatched 2026-11-19 to 2026-12-03 as a continuing conversation; this
report 2026-12-03. Write scope: granted by messages 77 and 79 of the dispatch. One
proof and a check of the others came from GPT-6 Astra (OpenAI), in reply to briefs the
executor wrote.

**Verdict.** PROVED-ON-PAPER-NOTHING-REGISTERED. The round's results are in
`projects/naturalized-agency/rounds/2026-12-03-what-a-record-fixes/README.md` and are
not restated here. Every component is **open**.

## What was done

- Wrote the statements and proofs of the README's §§2–7 and their 28 exact tests.
- Read the Cartesian Frames paper, arXiv:2109.10996, §§2.1–2.4.1 and its conclusion.
- Replayed the branch's earlier commits as one commit on the current `main`.

## Corrections to the dispatch

None found.

## Deviations

- Messages 14 and 66 of the dispatch are scrubbed in `PROMPT.md`, at the maintainer's
  instruction.
- Messages 12, 15 and 16 ask for a theorem that translates Dennett's and Millikan's
  accounts into an objectivity theorem for agency and goals. The theorem delivered
  is about a description cost on a class of joint laws. It does not establish that
  the persistent variable it locates is a goal or that the system is an agent, and it
  contains nothing of Millikan's account.
- Message 20 says the mathematics need not strictly use Condensation. The round uses
  a simplification of it: a weight on each set of observables, with no latent
  variables and no hierarchy. No theorem of the Condensation paper is used.
- Messages 9, 10 and 48 ask for Cartesian frames to enter. No statement in the
  README uses a frame.
- Message 19 dispatches a conjecture ("A") about an agent whose setting is observed
  directly, and message 26 a general pattern. Work on both was done in conversation
  and is not in this directory.
- Message 35 puts a derivation of the split between world and act on the critical
  path. Part (ii) of Theorem 5 separates world facts from the other observables given
  the grouping into contexts; it does not separate report from act beyond the
  inequality of 6.1, and it takes the contexts as given.
- Messages 23, 48, 54 and 55 concern function and purpose after Millikan. Nothing in
  the round bears on them.
- Messages 39 to 43 and 63 to 74 compare the work with infra-Bayesian physicalism and
  inverse reinforcement learning. Those comparisons were made in conversation and are
  not recorded here.
- Messages 49 to 51 ask for a plan and tests of success to be kept. They are kept in
  the executor's working notes, outside the repository.

## Names introduced, all provisional

The round `what-a-record-fixes`; *posit*, *description*, *coverage*, *adequate*,
*total excess*, *certificate*, *slack*, *tight*, *random-set form*, *union* of
certificates, *pairs and transversals*, *setting*, *world fact*, *report*, *act*,
*full transversal*.

## What this does not establish

The README's *What is not shown* governs. In addition:

- An outside model, asked to attack a wider statement that joined this theorem to
  claims about function and content, found the parts logically independent: this
  theorem can be removed from that statement without affecting the others. Nothing in
  the round answers that.
- The executor's readings of the theorem during the round ("the world is what the
  system can be wrong about"; "the setting runs through acts") did not survive a
  model with the roles exchanged: a noisy tool attached to the act is excluded from
  the setting's posits exactly as a noisily tracked world fact is, and the setting
  then runs through the report. The theorem is stated without those readings.

## Not yet done in this pull request

1. No node is filed in `graph/` for this round's statements.
2. No `ATTENTION.md` item is filed for the questions the README's *What is not shown*
   lists.
3. `state/concepts.json` and `state/vocabulary.json` are unchanged.
4. Items 1 to 3 of the first round's report stand as written there.

## Outstanding maintainer actions

None beyond the one in
`prompts/2026-11-18-function-and-purpose-finite-model/REPORT.md`.
