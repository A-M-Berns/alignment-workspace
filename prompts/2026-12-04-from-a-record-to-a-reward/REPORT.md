# Report — from a record to a reward, for one family of controllers

**Attribution.** Prompt author: the maintainer (no model). Executor: Claude Fable 5.2
(Anthropic). Dispatched and reported 2026-12-04. Write scope: granted by message 77 of
`prompts/2026-12-03-what-a-record-fixes/PROMPT.md` and message 17 of this dispatch.
GPT-6 Astra (OpenAI), in replies to two briefs the executor wrote, proposed the
statement of Theorem 3, the point that proves it for every pair of discounts, the
margin of 3.2 and several of the examples, and checked the proof.

**Verdict.** PROVED-ON-PAPER-NOTHING-REGISTERED. The round's results are in
`projects/naturalized-agency/rounds/2026-12-04-from-a-record-to-a-reward/README.md`
and are not restated here. Every component is **open**.

## What was done

- Read Cao, Cohen and Szpruch, arXiv:2106.03498, §3 through Remark 5; the
  Condensation draft's introduction, §4 through Theorem 4.9, Theorem 4.15 and §5; and
  §§3–5 of "Introduction to Cartesian Frames".
- Wrote the statements and proofs of the README's §§3–5, their 25 exact tests, and
  the three floating-point scripts under `exploration/`.

## Corrections to the dispatch

None found.

## Deviations

- Messages 2 to 5 ask for what inverse reinforcement learning assumes to be derived
  from evidence and then handed to it. That is done for one family of controllers
  only, in floating point, on instances built so that each step succeeds; the
  README's §6 says which agreements follow from the construction.
- Message 7 objects that the internal variables were being assumed. The procedure of
  §6 is not handed them; it is handed the list of low-level observables, their sites
  and time steps, and it assumes each variable is carried in at least two places
  without measurement noise.
- Message 9 asks that the first step of the pipeline use Condensation and Cartesian
  frames in a way not done before. §4 takes its definition from a corollary of the
  Condensation paper and uses none of its theorems; that the variables found agree
  between observers is that paper's comparison theorem, applied and not extended.
  Cartesian frames enter no statement.
- Messages 3, 8 and 9 ask for comparisons, a survey of where the work stands, and an
  account of the earlier theorems' use. These were given in conversation and are
  not recorded here.

## Names introduced, all provisional

The round `from-a-record-to-a-reward`; *reading*, *consistent* permutation, *common
part*, *shared variable*, *footprint*, *carrier*, *decision state*, *state reading*.

## What this does not establish

The README's *What is not shown* governs. In addition:

- Every step of the procedure is a known technique: common parts of redundant
  observables, screening sets in a process over time, minimal sufficient statistics,
  and the two-environment identification of a reward. Theorem 3 is the one statement
  here not taken from elsewhere, and whether it is in the literature on dynamic
  discrete choice has not been checked. Its proof has been read by one outside
  model and by no person.
- The round `2026-12-03-what-a-record-fixes` is not used by any statement here.

## Not yet done in this pull request

1. No node is filed in `graph/` for this round's statements.
2. No `ATTENTION.md` item is filed for the questions the README's *What is not shown*
   lists.
3. `state/concepts.json` and `state/vocabulary.json` are unchanged.
4. Items 1 to 3 of the first round's report stand as written there.

## Outstanding maintainer actions

None beyond the one in
`prompts/2026-11-18-function-and-purpose-finite-model/REPORT.md`.
