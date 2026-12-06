# REPORT — The design theorem for logical inductors: reading and a representation note

Round directory: `projects/normativity/legitimacy/rounds/2026-12-05-two-inductor-representation/`
(below, *the round directory*). Round record: `state/rounds.json`, id
`2026-12-05-two-inductor-representation`, depending on `2026-12-05-design-theorem`. Pull request:
#156; the merge is the maintainer's.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-05 |

**Verdict: REPRESENTATION-PROPOSED-AND-OPEN.** A reading and a proposal. Nothing is proved,
nothing is registered, and no component is closed.

## 1. What was delivered

**A.** `READING.md` in the round directory: the eight sources, each with its statements, what it
assumes and what it gives toward (L1) to (L3), (B4), publication and capability; a section
stating the gap and sketching the lemma that would close it; the table.

**B.** `REPRESENTATION.md`, 354 lines: the objects, the hypotheses, five choices with a
recommendation and what each turns on, seven obstacles, the target statements T1, T2 and P1 to
P4 each marked as not proved, and an order of proof in five steps.

**C.** `README.md`, `CURRENT.md`, `PROVENANCE.md` in the round directory; the round's record in
`state/rounds.json`; two rows in `PROVENANCE.md`; `graph/nodes/item-187.md` with a `round` work
pointer, a context path and one paragraph in its Item body, from which `ATTENTION.md` is
rendered; one entry under *Awaiting the author* in `DECISIONS.md`; `graph/versions.json`,
`graph/view.md` and the views under `state/views/` as regenerated. No item is filed: each
obstacle of `REPRESENTATION.md` §4 falls under items 91, 103, 177 or 187 to 189.

## 2. The findings

1. **The published feedback theorems cover a sparse sample and do not cover this one.** Theorems
   4.3.8, 4.5.10 and 4.8.16 of the paper ask of the weighting only that its sum diverge, and
   normalise by that sum: a subsequence of vanishing density with divergent count is covered.
   They ask that the weighting be computed from his prices on the day the forecast is made. The
   weightings (L1) to (L3) need are fixed afterwards: by a schedule he cannot compute when he
   forecasts, and by his own choice, which is a discontinuous function of his prices. The pinned
   library has the same shape (`PGenerableWeighting`), and its unconditional endpoints are over
   the provability process of an arithmetic theory.
2. **The forecast that can be tested on such occasions is a conditional price,** by a bet called
   off when its condition is not realised. A trader placing such bets at every candidate episode
   needs no prediction of the schedule, and its second-order loss is paid only on realised
   occasions, so the bias bound is normalised by their number. This is an assessment: a sketch,
   proved nowhere (`READING.md` §9).
3. **The design theorem asks accuracy of three forecast sequences only**, each a forecast of what
   is then run. His estimates for plans he does not propose are held to nothing by conclusions 0
   to 4.
4. **(B4) is a property of the schedule.** It is the paper's pseudorandomness (Definition 4.4.1)
   of the split over two weightings, and no property of an inductor gives it. A coin outside his
   deductive process gives it almost surely; a schedule computed inside gives it only under a
   hardness assumption that a stronger adviser breaks.
5. **A recorded fact that no program computes is outside the paper's framework and the
   library's class.** The paper's deductive process is computable and its traders see prices
   only; `IsLogicalInductor` has a `processComputable` field. `Trader` and `Trader.Exploits` have
   no such restriction, so a theorem can be stated today against "these traders do not exploit
   him" and discharged later two ways.
6. **Under ruling 3 the notes' positive pointwise results go and their negative ones stay.** What
   survives for a principal who reads him is averaged: the notes' faithful acceleration, and the
   statement P1 that her loss on a published question is in the long run at most his published
   price's. That publishing is no worse for her than the reference plan is forced by no argument
   found.

## 3. Deviations from the dispatch, and corrections to it

1. **Sections 5, 6 and 7 of `READING.md` were read by subagents of the executor.** The six Lean
   tools, the four notes and the synthesis specification with item 103 were each read in full by
   a subagent (the same model) that returned a line-cited extraction; the executor read the
   extractions, checked the declaration names and line numbers quoted, and read one signature
   (`weight_not_divergent`) against the file. The dispatch asks for first-hand reading; for
   those three sections the executor's reading is of the extractions. Reason: the volume of the
   other sources.
2. **`READING.md` has a section the dispatch did not ask for,** §9, stating the gap and
   sketching the lemma. The table's last column cannot be filled without saying what the lemma
   is.
3. **The paper was read from the TeX source of arXiv v5** in a local copy outside the
   repository, and theorem numbers were computed from its counters, not read off the typeset
   paper. They agree with the numbers items 111 and 176 use.
4. **`DECISIONS.md` was edited,** which the dispatch's write scope does not name: one entry under
   *Awaiting the author*, `open--two-inductor-representation-sign-off`, since the dispatch
   reserves the sign-off and a reserved item goes to that queue.
5. **Item 187: the pointer is in the Item body and in the `work` and `context` fields; the
   Statement is untouched.** The Statement repeats the deliverable field. One sentence of the
   Item body, that no maintainer decision is waited on, was removed, because the sign-off now is.
   No sentence of the Statement was found wrong.
6. **Two rows of the table in `READING.md` were revised in the commit of deliverable B,** the
   publication rows, to agree with the statements P1 to P4.
7. **`REPRESENTATION.md` §4 has seven obstacles;** the seventh, that his forecast for publishing
   is unconstrained before he has published, is not on the dispatch's list.
8. *Correction.* The dispatch says (L1) to (L3) and (B4) have an exact form "in `Explore`". They
   are not fields of the structure: (B4) is the definition `Explore.Balance`, and (L1) to (L3) are
   hypotheses of `Explore.conclusion2`, `conclusion3` and `conclusion4`.
9. *Correction to a source.* `wiki/Deconfusing-Corrigibility-Companion.md`, the docstring of
   `Sequential.UnbiasedFromFeedback` and item 111 name the paper's Theorem 4.8.16 as pinned at
   `LogicalInduction.lic_not_frequently_positive_feedback_return`. At the pinned revision that
   declaration is the trading core of Theorem 4.5.10, a statement about two prices; the form of
   4.8.16 is `luv_wubexp_ofComputation_unconditional`
   (`LogicalInduction/Construction/Statistics/Endpoints.lean`). None of the three was edited.
10. *A stale pointer, not repaired.* The header of
    `lean/Workspace/Deference/Contrib/MagnitudePrediction.lean` cites three line numbers in the
    pinned library that no longer hold the declarations named. No Lean file may change in this
    round.

## 4. What this does not establish

- **Anything.** No statement in either document is proved or checked by a gate. The gates below
  check that the record is well formed.
- **The lemma of `READING.md` §9.** A sketch. Its four points to check are listed there; the
  executor has verified none in Lean or by computation.
- **That the lemma gives (L1) to (L3) with allowances zero,** which needs the extensions of step 2
  of the order of proof.
- **The library beyond the signatures quoted.** Nothing was elaborated. Not opened:
  `LUVCombination`, `WorldValued`, `normalizedMeshTruth`, `ConditioningPresentation`,
  `ConditioningTraderCompiler`, `FeedbackTraderEmissionSigns`, the quote certificates' proofs,
  and the proofs of every theorem quoted. The pseudorandomness theorems were read at their
  hypotheses' definitions only.
- **The Lean the notes cite** (`no_exact_quote`, `tracking_fails`, `two_faces_distinct` and the
  rest) was not opened; its standing is as the notes record it.
- **That a trader in the paper's framework cannot learn a recorded, non-computable fact in
  time.** Inferred from the definitions of trader and exploitation; no counterexample is
  constructed.
- **Capability-uniformity.** Inferred from the form of the criterion; nothing bounds the day
  from which an average is within a margin, and the paper says rates are uncomputable.
- **P1.** A two-line computation by the executor from unbiasedness on a gate weighting; it
  presupposes her traders read the ledger. **T2 and P4** are constructions described, not
  checked. **P2 and P3** are open, and the report's statement that no argument was found is a
  statement about this round's search.
- **The classification of the notes' results under ruling 3** is an assessment, and for the
  target with the current quote held out it is a judgment call.

## 5. New names introduced

All provisional. Vocabulary of `REPRESENTATION.md`: *record*, *record atom*, *forecast day*,
*delay*, *slot*, *hidden* and *balanced* (of a schedule), *conditional forecast*, *test trader*,
*called-off bet*, *ledger* (the notes' word), *category I* and *category II* (the dispatch's).
Labels: T1, T2, P1 to P4. Decision anchor: `open--two-inductor-representation-sign-off`. Round
id and directory: `2026-12-05-two-inductor-representation`. No Lean name, no registry id, no
item.

## 6. Gates

Run locally on the tree of the report's commit, with Python 3.13.

| gate | result |
|---|---|
| `python3 tests/run.py` | `ALL GREEN (85 project(s))`; the Lean build is skipped by that runner unless `WORKSPACE_LEAN=1`, and this round changes no Lean |
| `python3 -m checkers.graph --root .` | `OK 2772 nodes, 2673 events, 2219 ranked units`; one standing warning, on decision anchors with no node pointing at them |
| `python3 -m checkers.workspace_state --check` | valid: 7 projects, 226 modern claims, 141 rounds |
| `python3 site/build.py` | built, 4031 paths, 0 unresolved |

The CI checks on the pull request's head are reported in the pull request and in the round's
final message.

## 7. Outstanding maintainer actions

1. **Sign off `REPRESENTATION.md`, or amend it.** The decisions required, each with the round's
   recommendation:
   - (a) the world as a record beside his deductive process, theorems stated against "the test
     traders do not exploit him" — or as a program inside it. Recommended: beside.
   - (b) forecasts for plans he does not propose are conditional prices held to nothing; and
     whether a plan may be tried under a tolerance on a vanishing share of sampled starts.
     Recommended: conditional prices; the tolerance not adopted.
   - (c) the exploration density. Recommended: any schedule with divergent counts, the density a
     declared parameter.
   - (d) a stretch's kind and length are fixed by the schedule at its start. Recommended.
   - (e) category I first and alone; for a principal who is an inductor, his prices on the
     protected questions published into her ledger one day late, his loss forecasts not
     published. Recommended.
   - (f) whether T1, T2 and P1 to P4 are the statements wanted, and the order of §6.

   The ruling lands as a dated `DECISIONS.md` entry, and the queue entry
   `open--two-inductor-representation-sign-off` leaves with it.
2. **Merge pull request #156,** or say what blocks it: `gh pr merge 156 --squash`, carrying the
   Model attribution section into the squashed message.
