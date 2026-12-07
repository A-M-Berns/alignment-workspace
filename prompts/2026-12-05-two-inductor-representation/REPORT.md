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

---

# Follow-up of 2026-12-06: the sign-off recorded, the representation amended, the lemma in Lean

Dispatch: `PROMPT-followup.md` in this directory, verbatim as sent. The sections above are the
round as it stood on 2026-12-05; where this section differs, this section governs.

| | |
|---|---|
| prompt author | Claude Opus 5.5 (Anthropic), in a session with the maintainer; `PROMPT-followup.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-06 |

**Verdict: REPRESENTATION-SIGNED-OFF-AND-LEMMA-PROVED.** Closed: step 1 of the order of proof,
as the declaration `Workspace.Deference.Contrib.CalledOffBet.Bet.unbiased`, registered
`lean-proved` as `called-off-bet.unbiased-on-realised-occasions`; it reopens if the `lean` job
fails on it after a change of the pin in `lean/lakefile.toml`. Open: every other step, and the
design theorem for an inductor.

## F1. What was delivered

**A.** `DECISIONS.md`: the entry `2026-12-06--two-inductor-representation-signed-off`, the
maintainer's ruling as rules; the queue entry `open--two-inductor-representation-sign-off` is
removed. `REPRESENTATION.md`, 425 lines, amended in place: the opening and the list of what is
decided; §3 (a) to (e) as adopted, with amendment 1 in (a), amendments 2 and 3 in (b); §4
obstacle 7 restricted to a reference plan that does not disclose, and an obstacle 8 on existence;
§5 with E1 and T3 (and N3a to N3c), each marked as a target and not proved, and P2 and P3
restated; §6 as the amended order.

**B.** `lean/Workspace/Deference/Contrib/CalledOffBet.lean`: 125 declarations, each with a
`#print axioms` line, each within `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, no
`axiom`, no `maxHeartbeats`. The registry entry.

**C.** The round directory's `README.md`, `CURRENT.md` (now the lemma's verification register)
and `PROVENANCE.md`; the Lean file's row in `lean/Workspace/Deference/Contrib/PROVENANCE.md`;
the rows in `PROVENANCE.md`; the round's record in `state/rounds.json`; the nodes of items 187,
91 and 190; the formal result in the map (four nodes and one estimate on its bridge, held by the
frame `not-degrading-her-estimates`); `ATTENTION.md`, the map's three generated files and the
state views as regenerated. No item is filed.

## F2. The lemma: what is proved

**Statement** (`Bet.unbiased`). Given forecast days `d k`, strictly increasing; sentences `φ k`
and `ψ k`; rational floors `0 < η k ≤ 1`; Boolean sequences `r k` and `y k`; a market `P` and a
deductive process `DP`; with `forecast k = min 1 (P(φ k ⋏ ψ k) / max (P(ψ k)) (η k))` at day
`d k`. Hypotheses (`Bet.Hyp`): the floor has bounded partial sums; the two prices are
nonnegative at forecast days; every world consistent with `DP.D (d (k + 1))` has `ψ k` true
exactly when `r k` and `φ k ⋏ ψ k` true exactly when `y k` and `r k`; every stage has a
consistent world; the realised count diverges. If for both sides and every rational
`0 < ε ≤ 1/6` the trader `Bet.calledOff B up ε` does not exploit `P` relative to `DP`, then over
the realised occasions the average of `1_{φ k} − forecast k` has limsup at most `0` and the
average of `forecast k − 1_{φ k}` has limsup at most `0`, each normalised by the realised count.

**The trader** is a `LogicalInduction.Trader` defined from `d`, `φ`, `ψ`, `η`, `r`, `y` and from
no market. Its stake is `ε` times its settled wealth, the product over earlier episodes of
`1 + ε ·` (realised unit gain), which is an expressible feature of earlier prices with the
realised indicators as rational constants; the forecast ratio is an expressible feature through
the safe reciprocal, as the dispatch says.

**Each point of `READING.md` §9.** (a) holds for one open position, the realised values entering
as constants. (b) is the settlement hypothesis. (c) holds, with a correction: the sketch's
sentence that in the capped case each direction of the trade has cost of the favourable sign is
false for the buying side, which pays `P(φ ⋏ ψ) − P(ψ) > 0` for a payoff that is at most zero.
A continuous gate on the buying side, equal to `1` wherever the forecast is below `1`, bounds
its cost by `2 η k` at every price (`gate_cost`, `gain_ge`); the sketch's auxiliary trader
buying `ψ k` is not needed. (d), a `[0, 1]`-valued quantity, is not treated.

**Added hypotheses, and whether an inductor meets them.** Nonnegative prices at forecast days:
yes, `ComputableMarket` puts every price in `[0, 1]`. A consistent world at every stage: a
property of the process, true of any record whose revealed sentences hold in one world, and
taken by the library's feedback theorems as `hworld`. `η k ≤ 1`: the designer's choice.
Incoherent prices, `P(φ ⋏ ψ) > P(ψ)`, need no hypothesis. Non-exploitation by the family: yes
once the traders are efficiently computable, which `Bet.unbiased_of_inductor` assumes and
nothing proves; the executor's assessment is that for an efficiently computable record it holds,
the wealth feature having size linear in the episode.

**The witness** (`Witness.hyp`, `Witness.not_exploits`, `Witness.unbiased`): the condition is
atom `k`, realised exactly at the powers of two, so the realised count before `n` is at most
`Nat.log 2 n + 1` (`Witness.count_le_log`) and at least `j` before `2 ^ j`
(`Witness.le_count`); the market prices every sentence at its truth value in the realised
world.

**Axioms.** Of the 125 declarations, 101 report `[propext, Classical.choice, Quot.sound]`, 15
`[propext, Quot.sound]`, 6 `[propext]` and 3 no axiom. Those a reader will cite, each at
`[propext, Classical.choice, Quot.sound]`: `payoff_identity`, `gain_ge`, `gate_cost`,
`Bet.value_at`, `Bet.netWorth_eq`, `Bet.Hyp.netWorth_decomp`, `Bet.Hyp.bddBelow`,
`Bet.Hyp.wealth_bdd`, `Bet.Hyp.sum_le`, `Bet.bias_le_eps`, `Bet.bias_le`, `Bet.unbiased`,
`Bet.unbiased_of_inductor`, `Witness.count_le_log`, `Witness.le_count`, `Witness.hyp`,
`Witness.not_exploits`, `Witness.unbiased`. The file's last 125 lines are the full list.

## F3. Deviations from the dispatch, and corrections to it

1. **The theorem's hypothesis is on a family of traders, not on two.** The dispatch asks for the
   conclusion from `¬ Tr.Exploits P DP` "for the two traders (one per sign)". Proved: from one
   trader per side and per rational `ε` in `(0, 1/6]`. One trader gives `limsup ≤ 4 ε`
   (`Bet.bias_le_eps`); a trader that stakes a fixed fraction of its wealth cannot give `0`, its
   second-order loss being of order `ε` per realised occasion. A single trader per side that
   mixes the fractions is not constructed. **Why the registered form is equivalent for the
   representation's use:** `REPRESENTATION.md` §1 defines the test traders as one "for each
   coordinate, threshold, sign and rational ε", and T1's hypothesis is that none of them
   exploits him; `Bet.unbiased`'s hypothesis is that statement for one coordinate and threshold.
   For a logical inductor the two forms have the same standing, both following from
   non-exploitation by every efficiently computable trader.
2. **Settlement is stated semantically.** The dispatch has `ψ k` and `φ k ∧ ψ k` "decided in
   `DP.D (d (k+1))`"; the hypothesis is that every world consistent with that stage gives them
   their realised values, which membership of the literals implies and which is all the proof
   uses.
3. **Three hypotheses the dispatch does not list**, stated in F2: nonnegative prices, a
   consistent world at every stage, `η k ≤ 1`. "The floor summable" is taken as bounded partial
   sums, the same thing for a positive sequence.
4. **The menu version is not done.** The dispatch asks for it "if within reach". It is step 2.
5. **`Bet.unbiased_of_inductor` is not asked for.** It states what is left for a logical
   inductor. It has no inhabitation witness and is not registered.
6. **`READING.md` §9 is edited**, which the dispatch does not list: its opening line points at
   the proof, and the false clause of point (c) is replaced by the true one.
7. **`REPRESENTATION.md` beyond the listed sections:** §3 (a), (c), (d) and (e) read "Adopted";
   amendment 1 is placed in §3(a) and in T1; §4 gains obstacle 8.
8. **No improvement claim is filed beside the formal result.** The map's convention files one
   beside a result that models something; this is a lemma about markets whose extensions are
   item 187's own deliverable, and a second parent for item 187 has no precedent in the map. The
   formal result is held by the frame `not-degrading-her-estimates` and points at item 187.
9. **The registered claim's verification document is the round's `CURRENT.md`**; no separate
   `VERIFICATION.md` is written.
10. **`DECISIONS.md` carries the ruling only.** The follow-up's own choices (the registry id,
    the family form, the gate) are in this report and the registry note; the dispatch's write
    scope is one entry.
11. **Work pointers.** Items 187, 91 and 190 gain a `decision` pointer to the ruling's anchor,
    and item 187's `context` gains three paths. No Statement is changed and no version is
    bumped.
12. *Correction to the dispatch.* It describes the trader as selling `β k · c k` shares of
    `ψ k` with `c k` the floored, capped price. On the buying side the trader here trades
    `gate · β k` and `gate · β k · c k`: without the gate the buying side pays
    `β k · (P(φ ⋏ ψ) − P(ψ))` at every episode where the ratio is capped, realised or not, so at
    a market where that excess is not summable its wealth can stay bounded while the forecast is
    biased on the realised occasions, and the hypothesis would give no bound.
13. **`wiki/Normativity.md`, one number.** The page binds the count of registered claims of the
    normativity project to the machine state, and the gate `checkers.wiki_state_bindings` fails
    when they differ; the bound value goes from 112 to 113. No wiki prose is written. The
    dispatch's write scope does not name the wiki.
14. *Correction to the first report, §2 finding 2:* "its second-order loss is paid only on
    realised occasions" holds up to the floor: off the realised occasions the buying side pays
    at most `2 η k`, which is why the floor's partial sums must be bounded.

## F4. What this does not establish

- **(L1), (L2) or (L3).** The lemma is for one fixed family of conditions, a binary target, and
  settlement before the next forecast day. The forecast of the plan he proposes needs the menu;
  a lag and a delay need several open positions; a loss needs thresholds.
- **That any called-off trader is efficiently computable**, hence that any logical inductor
  satisfies the theorem's hypothesis. `Bet.unbiased_of_inductor` assumes it.
- **Existence** of a market meeting the hypothesis for a record that is not computable (E1,
  item 91), or for any record other than the witness's.
- **Learning on the witness.** The witness's market knows every outcome; its forecast errors are
  zero. It shows the hypotheses are jointly satisfiable with realised occasions of density
  zero, and nothing about a market that has to learn.
- **A rate.** The constant in `Hyp.sum_le` comes from a bound on the trader's wealth that
  non-exploitation supplies.
- **That two traders suffice.**
- **E1, T3, N3a to N3c, and every other target of `REPRESENTATION.md` §5.** The text of E1 and T3
  follows the intake, which says of itself that it is checked by nothing; the executor checked
  neither sketch.
- **The bridge.** That `Bet.unbiased` is the lemma the representation means is the executor's
  reading, estimated at `[0.7, 0.92]` in the map with its reasons.
- The outside design review of the amended setting is not part of this follow-up.

## F5. New names introduced

All provisional. Lean, in `Workspace.Deference.Contrib.CalledOffBet`: `fc`, `gt`, `sg`, `gain`,
`eNeg`, `eSub`, `eMin`, `qi`, `Bet` and its fields, `Bet.eA`, `eB`, `eFc`, `eGt`, `eGain`,
`eWealth`, `trades`, `calledOff`, `a`, `b`, `forecast`, `rgain`, `wealth`, `epi`, `z`, `Bet.Hyp`
and its fields, the theorems listed in F2, and `Witness.pow2`, `bet`, `world`, `market`,
`revealed`, `process`. Registry id `called-off-bet.unbiased-on-realised-occasions`; map nodes of
that id with `.record`, `.bridge`, `.complete`. Labels E1, T3, N3a, N3b, N3c. Words: *gate* (of
the buying side), *stake fraction*, *settled wealth*, *full model*, *pessimistic charge*.
Decision anchor `2026-12-06--two-inductor-representation-signed-off`.

## F6. Gates

Run locally with Python 3.13 on the tree of this section's commit.

| gate | result |
|---|---|
| `safe-lake.sh build Workspace.Deference.Contrib.CalledOffBet` (from `lean/`) | `Build completed successfully (3778 jobs)`; no warning from the file; 125 `#print axioms` lines |
| `python3 tests/audit_axioms.py` | `AXIOM AUDIT: 5655 results across 144 files, all within ['Classical.choice', 'Quot.sound', 'propext']` |
| `python3 tests/run.py` | `ALL GREEN (85 project(s))`, on the second run; the first failed at `checkers.wiki_state_bindings` on the count of F3, item 13 |
| `python3 -m checkers.graph --root .` | `OK 2776 nodes, 2674 events, 2219 ranked units`; one standing warning, on decision anchors with no node pointing at them (320 of 430) |
| `python3 -m checkers.workspace_state --check` | valid: 7 projects, 227 modern claims, 141 rounds |
| `python3 site/build.py` | built, 4036 paths, 0 unresolved |

The CI checks on the pull request's head are reported in the pull request and in the
follow-up's final message.

## F7. Outstanding maintainer actions

Item 1 of §7 above is answered by the ruling of 2026-12-06.

1. **Merge pull request #156,** or say what blocks it: `gh pr merge 156 --squash`, carrying the
   Model attribution section into the squashed message.
