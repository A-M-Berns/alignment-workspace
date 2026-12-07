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

---

# Second follow-up of 2026-12-06: the representation repaired after design review 61, and the lemma extended to T1

Dispatch: `PROMPT-followup-2.md` in this directory, verbatim as sent. The sections above are the
round as it stood before; where this section differs, this section governs.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-2.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-06 |

**Verdict: REPRESENTATION-REPAIRED-AND-T1-PROVED-AGAINST-NON-EXPLOITATION.** Closed, each a
declaration of `lean/Workspace/Deference/Contrib/CalledOffLearner.lean` registered `lean-proved`,
each reopening if the `lean` job fails on it after a change of the pin in `lean/lakefile.toml`:
`menu_unbiased` (`called-off-bet.menu-unbiased-in-unit-interval`) and `Learner.T1`
(`design.inductor-learner-three-inequalities`). Open: existence (E1′), that the test traders
are efficiently computable, balance from a coin, the one-off theorem in both versions,
usefulness, category II.

## G1. What was delivered

**A.** `DECISIONS.md`: the entry
`2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`, the four rulings as rules.
`REPRESENTATION.md`, 520 lines, amended in place by the intake's sections 2 to 6. `REVIEWS.md`
in the round directory: review 61, and 46 rows mapping its findings to sections, two of them
not taken or replaced.

**B.** `lean/Workspace/Deference/Contrib/CalledOffLearner.lean`: 195 declarations, each with a
`#print axioms` line; 163 report `[propext, Classical.choice, Quot.sound]`, 13
`[propext, Quot.sound]`, 19 no axiom. No `sorry`, `axiom` or `maxHeartbeats`.
`CalledOffBet.lean` is unchanged. Two registry entries.

**C.** In the round directory: `run.py` (22 checks, exact arithmetic) with `tests/run.py`,
`VERIFICATION.md`, `README.md`, `CURRENT.md`, `PROVENANCE.md`. The round's record in
`state/rounds.json`; the rows in `PROVENANCE.md` and in the Lean directory's. Item nodes 187,
91, 190, 189 and a new item 196; the map nodes of the two results, each with an improvement
claim, two routes and a residual; two estimates on the bridges; `ATTENTION.md`, the map's three
generated files and the state views as regenerated.

## G2. What B proved, part by part

Every statement is against the pinned library's `Trader` and `Trader.Exploits`, for an
arbitrary market `P : History` and deductive process `DP`. `VERIFICATION.md` has the objects.

**1. Quantities in `[0, 1]`.** One aggregate portfolio per episode (`TBet.units`): for each of
`mesh k` thresholds the two unit trades of `CalledOffBet.lean`, scaled by `1 / mesh k`. Its
realised gain is at least the signed error of the aggregate forecast less `2 η k`
(`avg_gain_ge`); the threshold average is within `1 / mesh k` above the quantity
(`TBet.Reads.Ym_sub`); the average of `1 / mesh k` over the sample tends to zero
(`savg_vanish`). Conclusion, in `menu_unbiased`: the average of `Y k − forecast k` over the
sampled occasions has `limsup ≤ 0`, and so has the average of `forecast k − Y k`.

**2. Delay and lag.** By settlement accounts. Hypothesis: every sentence of episode `k` is
settled at stage `d (k + lag + 1)`. Account `j < lag + 1` bets at the episodes congruent to
`j`; each is an abstract settlement account (`Acct`), for which net worth in a consistent
world is the wealth settled before the last bet, less one, plus that bet's stake times its
gain (`Acct.Hyp.nw_decomp`), and non-exploitation bounds the settled wealth
(`Acct.Hyp.sum_le`). `TBet.Hyp.sum_le` adds the accounts:
`ε Σ_{k<n} z k ≤ C + 4 ε² cnt r n`, with no hypothesis on the count.

**3. A menu, the learner conditions, and T1.** `menu_unbiased` (statement in
`VERIFICATION.md`): slots' and accounts' bounds are added as sums and divided by the sample's
count, so no slot need be chosen infinitely often. `Learner`, `Learner.toWindow`,
`Learner.l1`, `l2`, `l3`: (L1), (L2), (L3) with allowances `0` in exactly the forms
`Explore.conclusion2`, `conclusion3` and `Window.conclusion4` take. `Learner.T1`: the three
inequalities.

**4. A witness with learning.** `Wit.learner`, `Wit.T1`, `Wit.early_wrong`. One witness serves
both registered results. Its market prices each kind of sampled start at `1/2` and is wrong
about the score of episode `0` (forecast `0`, realised `1/2`); from episode `1` every forecast
is right.

**Added hypotheses, and whether an inductor meets them.**

| hypothesis | where | an inductor |
|---|---|---|
| nonnegative prices at forecast days | `TBet.Hyp.price_nonneg` | meets it: prices in `[0, 1]` |
| a consistent world at every stage | `TBet.Hyp.consistent` | a property of the process |
| settlement at stage `d (k + lag + 1)`, semantically | `TBet.Hyp.settled` | a condition on the record |
| no account trader exploits, for each side, account and rational `ε ∈ (0, 1/6]` | `menu_unbiased`, `Learner.neS`, `neA`, `neR` | follows once those traders are efficiently computable; proved nowhere |
| the condition of a slot is realised exactly on the sample where the slot is chosen | `hr`; `Learner.bS_r`, `bA_r`, `bR_r` | a condition on the record: the matched events |
| the thresholds read the quantity; `1 / mesh k → 0` uniformly in the slot | `TBet.Reads`, `mesh_S`, `mesh_A`, `mesh_R` | the designer's choice of record |
| at a sampled A-start his proposal is not the reference slot | `Learner.sA_ne` | the proposed sampling rule |
| `V k ∈ [−δ, 1]`, `N k ≤ Nmax` | `Learner.V_ge`, `N_le` | conditions on the record |
| (B1) at sampled A-starts, (B2), (B4), and divergence of the counts of executed episodes, A-starts and R-starts | hypotheses of `Learner.T1` | (B1), (B2) by his construction; (B4) and the counts are the record's |

**The proposed sampling repair made the assembly fit.** With `sA_ne`, `fhat i k (a k)` at a
sampled A-start is the forecast conditioned on "A-start and proposal `a k`", which the lemma
calibrates on exactly those occasions, and `Learner.l2` follows. Nothing else was needed for
(L2). The label condition, the intake's third repair, is used by no step of the proof.

## G3. Deviations from the dispatch, and corrections to it

1. **The lag convention.** The dispatch has the target of episode `k` settle "by forecast day
   `d (k + B)`" with `B + 1` accounts. The Lean hypothesis is settlement at stage
   `d (k + lag + 1)`, which the dispatch's implies at `lag = B`, with `lag + 1` accounts. Under
   the dispatch's wording `B` accounts would do.
2. **No coherence-arbitrage trader.** The intake's section 5 handles incoherent prices by a
   separate arbitrage trader giving `Σ (a_k − b_k)_+ < ∞`. The buying side's gate already
   bounds its cost by `2 η k` at any prices, so that trader is not among the test traders and
   the representation says so. Its two inequalities are checked in `run.py`.
3. **Hypotheses the representation did not list**, now in it: the realised sets matched to the
   samples as conditions on the record; that the episodes in which his proposal is executed are
   infinitely many, beside the sampled starts; `V_k ≥ −δ` and `N_k ≤ N_{\max}`; prices in
   `[0, 1]`. The families of bets enter `Learner` as data with a semantic settlement condition;
   they are not derived from a syntax of record atoms, and may have different forecast days.
4. **T1 is registered.** The executor's judgment is that `Learner.T1` is T1 in the
   representation's form; the registry note and `VERIFICATION.md` list where the two differ.
   The range clause of (B3) and the coarse bound `(1 + δ + ε̄)/λ` are not in Lean; in the
   representation the coarse bound is stated with `g_k(0) ≥ −δ` as a hypothesis on his
   estimate, which the intake's wording leaves implicit.
5. **One witness, small.** Window `H = 0`, one type, evaluation and loss constant. Learning is
   one wrong forecast at episode `0`.
6. **Improvement claims have their own route leaves.** Items 91 and 187 hold the same
   questions and are attached elsewhere in the map; they are named in the routes' actions and
   not given a second parent. The result registered by the first follow-up still has no
   improvement claim.
7. **Item 196 is filed** for N4 and T4: item 190 asks for certificates over a declared class of
   environments, not for a result about a version with nothing declared.
8. **`DECISIONS.md` carries the rulings only.** The follow-up's own choices (registry ids,
   item 196, registering T1) are here and in the registry notes; the dispatch's write scope is
   one entry.
9. **`wiki/Normativity.md`, one number**: the bound count of registered claims of the project,
   113 to 115. No wiki prose.
10. **`CURRENT.md` stays the register of the first lemma**; `VERIFICATION.md` is the register
    of the two new results.
11. *Correction to the dispatch.* It gives the head as `e18311cd` when written; the branch
    head at the start was the dispatch's own commit `ec428dab`.
12. *On the intake's check file.* Its check of the sample mismatch compares constants and
    verifies an arithmetic identity, not a property of any market; `run.py` keeps it under
    the same name.

## G4. What this does not establish

- **Anything about a logical inductor in the library's sense.** No account trader is shown
  efficiently computable. T1 holds for a market the test traders do not exploit, along a
  record meeting the stated conditions.
- **Existence** beyond one closed, periodic, deterministic record. E1′ is a target; its paper
  proof is not written, and none of its seven steps was checked.
- **(B4).** `Balance` is a hypothesis. No coin and no probability is in either Lean file.
- **Learning in general.** The witness's market is wrong once.
- **The repairs marked proposed** have been read by no reviewer. That the sampling rule fits
  is shown by the Lean assembly; that it is the right rule is not a mathematical matter.
- **T3′, N3a to N3c, N4, T4, T2, P1 to P4, and step 5.** Text only. T3′'s proof route follows
  review 61 and was not checked beyond the two exclusion bounds on one two-model example.
- **Review 61's claims about the paper and the library**: it read the brief only.
- **A rate; a delay that is not uniformly bounded.**
- **The bridges** are the executor's readings: `[0.7, 0.92]` for the lemma, `[0.55, 0.85]` for
  T1, in the map with their reasons.

## G5. New names introduced

All provisional. Lean, in `Workspace.Deference.Contrib.CalledOffLearner`: `qi_nonneg`,
`qi_le_one`, `qi_and`, `gain_ge_neg_three`, `exists_last`, `spaced`, `sum_affine`,
`sum_range_ge`, `sum_range_le`, `avg_ge`, `avg_le`, `thr_count`, `lval`, `rval`, `eVal`,
`scaled`, `Acct` and its fields, `Acct.eWealth`, `trades`, `trader`, `G`, `rgain`, `wealth`,
`epi`, `Acct.Hyp` and its fields, `savg_def`, `limsup_of_sum_le`, `savg_vanish`, `avg_gain_ge`,
`payout_of_iff`, `TBet` and its fields, `TBet.bet`, `pair`, `units`, `a`, `b`, `Ym`, `forecast`,
`z`, `acct`, `TBet.Hyp` and its fields, `TBet.Reads`, `sum_ι_menu`, `menu_sum_le`,
`menu_bias_le`, `menu_unbiased`, `Learner` and its fields, `Learner.c0`, `off`, `Stilde`,
`fhat`, `toWindow`, `l1`, `l2`, `l3`, `T1`, `gain_eq_zero`, and in `Wit`: `atA`, `atR`, `atH`,
`bot`, `w₁`, `w₂`, `u₁`, `u₂`, `market`, `litA`, `litR`, `process`, `yy`, `thrS`, `thrL`, `fam`,
`Ok`, `sP`, `sA`, `sR`, `bS`, `bA`, `bR`, `learner`, with the theorem names of the file.
Registry ids `called-off-bet.menu-unbiased-in-unit-interval` and
`design.inductor-learner-three-inequalities`; map nodes of those ids with `.record`, `.bridge`,
`.complete`, `.improvable`, `.residual`, and the routes `.computable-traders`,
`.unbounded-delay`, `.causal-existence`, `.balance-from-coin`. Item 196. Labels E1′, T3′, N4,
T4. Words: *settlement account*, *aggregate threshold portfolio*, *eligible* (of an episode),
*matched* (of a conditioning event), *coverage*, *safety potential*, *learner*. Decision
anchor `2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness`.

## G6. Gates

Run locally with Python 3.13 on the tree of this section's commit.

| gate | result |
|---|---|
| `safe-lake.sh build Workspace.Deference.Contrib.CalledOffLearner` (from `lean/`) | `Build completed successfully (3779 jobs)`; no warning from the file; 195 `#print axioms` lines |
| `python3 tests/audit_axioms.py` | `AXIOM AUDIT: 5850 results across 145 files, all within ['Classical.choice', 'Quot.sound', 'propext']` |
| `python3 tests/run.py` | `ALL GREEN (86 project(s))`, first run, on the tree as committed except this table, which was filled afterwards; the Lean build is skipped by that runner unless `WORKSPACE_LEAN=1` |
| `python3 run.py` in the round directory | `ALL PASS`, 22 checks |
| `python3 -m checkers.graph --root .` | `OK 2793 nodes, 2676 events, 2248 ranked units`; one standing warning, on decision anchors with no node pointing at them (320 of 431) |
| `python3 -m checkers.workspace_state --check` | valid: 7 projects, 229 modern claims, 141 rounds |
| `python3 site/build.py` | built, 4057 paths, 0 unresolved |

The CI checks on the pull request's head are reported in the pull request and in the
follow-up's final message.

## G7. Outstanding maintainer actions

1. **Merge pull request #156,** or say what blocks it: `gh pr merge 156 --squash`, carrying the
   Model attribution section into the squashed message. If another open pull request also
   files an item numbered 196, renumber one of them before merging the second.

---

# Third follow-up of 2026-12-06: existence and balance on paper, and the one-off theorem in Lean

Dispatch: `PROMPT-followup-3.md` in this directory, verbatim as sent. The sections above are the
round as it stood before; where this section differs, this section governs.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-3.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); `EXISTENCE.md`, `BALANCE.md` and the first form of `CertifiedGate.lean` by two subagents of the executor, the same model |
| date | 2026-12-06 |

**Verdict: T1-PROVED-AGAINST-NON-EXPLOITATION-WITH-EXISTENCE-ON-PAPER-AND-THE-ONE-OFF-BOUND-IN-FINITE-FORM.**
Closed, each a declaration of `lean/Workspace/Deference/Contrib/CertifiedGate.lean` registered
`lean-proved`, each reopening if the `lean` job fails on it after a change of the pin in
`lean/lakefile.toml`: `cap_thr` (`gate.certified-potential-bound`) and
`NoCoverage.forces_reference` (`gate.no-coverage-forces-reference`). Living notes: the proofs
on paper `EXISTENCE.md`, `BALANCE.md`, `ONEOFF.md` in the round directory, read by no outside
reader. Open: the named gaps of those proofs; the one-off bound on infinite records in Lean;
N4 in general and T4; usefulness; category II.

## H1. What was delivered

The two streams ran concurrently, each by one subagent told its files; the executor read both
results, checked them as H2 and H3 say, committed each, and did C and D.

**Stream 1.** `EXISTENCE.md` (526 lines) and `BALANCE.md` (204 lines) in the round directory.

**Stream 2.** `lean/Workspace/Deference/Contrib/CertifiedGate.lean`: 94 declarations, each
with a `#print axioms` line; 93 report `[propext, Classical.choice, Quot.sound]`, one no axiom.
No `sorry`, `axiom` or `maxHeartbeats`. `ONEOFF.md` in the round directory. No other Lean file
is changed.

**C.** Two registry entries. `REPRESENTATION.md` (542 lines), `VERIFICATION.md`, `README.md`,
`CURRENT.md`, `PROVENANCE.md` and `run.py` (34 checks) in the round directory; the round's
record in `state/rounds.json`; provenance rows; item nodes 91, 187, 190, 196; map nodes for the
two results, each with an improvement claim, routes and a residual, two bridge estimates, and
the improvement claim for `called-off-bet.unbiased-on-realised-occasions`; `ATTENTION.md`, the
map's three generated files and the state views as regenerated.

## H2. Stream 1: what the paper proofs state, and how far they were checked

**E1′ as stated** (`EXISTENCE.md` §2). A stage sequence is a nested sequence of finite sets of
sentences, the `n`-th being what is revealed before the prices of day `n`. A causal
record-aware trader is a clocked oracle machine that on day `n` may query membership in the
stages up to `n` and the prices of earlier days, and whose output is decoded to an
`n`-strategy or to the empty one. For a computable enumeration of them: there is a total
computable function from finite stage sequences to belief states such that (a) along every
infinite stage sequence no trader of the enumeration, realised along it, exploits the resulting
market relative to it; (b) for every environment and every realisation the coupled run is well
founded and its stages form a stage sequence, so (a) applies. The proof runs the paper's
construction (its Lemma 5.1.1 to Theorem 5.4.2) with the stages as input and the realised
traders in the place of the paper's enumeration.

**Balance as stated** (`BALANCE.md` §2). With the selection indicator fixed before a coin that
is fair given everything generated before it, and a weight in `[0, 1]` fixed before the coin:
with probability one, on the event that infinitely many episodes are selected, both kinds of
start have half the selected count in the limit, and the two sample averages of the weight
come together. With the weight his reference forecast this is `Explore.Balance` and the
hypotheses `hA`, `hR` of `Learner.T1`. Proved from an `L²` maximal inequality and Kronecker's
lemma, both written out.

**The confidence table** is `EXISTENCE.md` §7: four steps and four checks *proved here* or
*routine by the paper*; three rows *argued, with the gap named*. The gaps:

1. *Test traders in the class.* Polynomial-time emission is checked by counting feature
   constructors and constant bit-lengths, not in the paper's or the library's strategy
   encoding. Membership needs forecast days recognisable in polynomial time, a mesh bounded by
   a polynomial in the forecast day, sentence families generated in polynomial time, and each
   record fact revealed as a literal within the delay. `Learner` allows each family its own
   forecast days; the proof treats shared ones.
2. *Resource convention.* Computability of the market is argued from the paper's proofs with
   the stages as input and not against a machine model; no time bound.
3. *Corollary.* Inherits 1; `bS_reads` needs threshold atoms of the normalised score in the
   record; `Balance` and the two counts hold almost surely on an event, so T1 for the coupled
   run is almost sure on that event and not along every realisation.
4. *The exploitation step* is classed *proved here* and rests on a reading: that the proof of
   the paper's Lemma 5.3.3 uses of its enumeration only the exploiting trader's index. The
   lemma as stated is for the paper's enumeration, and no Lean declaration covers a sequence of
   traders that depends on the path.

**What the executor checked.** Both documents read in full. Forty-three library names cited in
`EXISTENCE.md` were searched for in the pinned checkout and each resolves to a declaration
(`processComputable` to a structure field); that each declaration says what the document
takes from it was not rechecked. The algebra of `BALANCE.md`
(the maximal inequality, summation by parts, the final quotient identity) was rechecked by
hand. The executor did not re-read the paper: the paper's statements in `EXISTENCE.md` rest on
the subagent's first-hand reading of arXiv 1609.03543v5, printed pages 14 to 20 and 50 to 57.

**Sources not read first-hand by anyone in this follow-up:** the paper's Appendix A.2 (the
grammar of expressible features), its Theorem 3.6.1, §4 and §7.3; `Construction/Brouwer.lean`
and `Construction/LIACompiler.lean`; proofs in the library beyond the declarations
`EXISTENCE.md` names.

## H3. Stream 2: what is proved, part by part

`VERIFICATION.md` has the objects and statements. Every declaration named reports
`[propext, Classical.choice, Quot.sound]`.

1. **T3′, every finite horizon.** `cap_from`: for an arbitrary candidate-set map, from every
   record within the budget, `prob ≤ U μ p + (Λ − spent p) + pexcl`, for every `n`; `cap`,
   `cap_min`, `cap_of_coverage`. One backward induction that assigns `pexcl = 1` at the first
   exclusion. Fields no proof of the bound uses: `Potential.superharmonic`,
   `Potential.le_one`, `Charge.nonneg`.
2. **Coverage.** `pexcl_thr_le`: the relative-threshold set excludes a model with probability
   at most `δ` under that model, for `δ ≥ 0`, every protocol and every `n`. `cap_thr`: the
   bound `U μ [] + Λ + δ`. Coverage is not left as a hypothesis.
3. **Witness.** `Witness`: blocked at the start (charge `9/10` against the budget `1/5`),
   permitted after the observation that takes the pessimist's posterior to `1/11 < 1/8`
   (charge `1/10`); event probability `1/20` against the bound `9/20`.
4. **Necessity.** (a) `NoBudget.charge_le`, `prob_always`, `tends`, built as a `World`.
   (b) `NoCoverage.forces_reference`, with `ker_agree`, `lik_agree`, `good_harmless`,
   `bad_departs`, `forces_reference_rand`, and the witness `NoCoverage.inhabited`.
5. **Registered:** `cap_thr` and `NoCoverage.forces_reference`.

**How far 4 (b) is from N4.** One explicit pair of one-model environments on a two-act type;
the rule reads the executed record and no market; the bound is on the probability from `h`
and is unconditional only at the start; the bad environment is one fixed world and is not
constructed from a history of a record meeting T1's hypotheses; no candidate set appears. It
is an instance, and N4 stays a target.

**On paper** (`ONEOFF.md`): the bound for the event ever occurring, by Kolmogorov extension
(cited), the identification of `prob` and `pexcl` with probabilities of cylinder events
(argued, in no declaration) and continuity from below; Fatou is not needed for finite sets.
A finite class does not make the least potential computable from the kernel's description.

## H4. Deviations from the dispatch, and corrections to it

1. **`REPRESENTATION.md` changed beyond pointers.** Six precisions that the existence and
   balance proofs need: selection is a step of its own before the coin; "revealed by day `n`"
   means in the stage fixed before that day's prices, and the prefix carries each day's stage;
   the σ-algebra before the coin is of everything generated, earlier unrevealed coins
   included; the record carries threshold atoms of the normalised score; the test traders'
   membership needs four conditions; the market is a function of the revealed stages alone.
   The file is 542 lines.
2. **4 (b) is stated with `β ≤ b < q`**, and on the probability from `h`. The dispatch's
   wording, a bound below `b` over both environments, is the case `β < b`.
3. **Two declarations by the executor** after the subagent's file built: `Signal.prob_ref` and
   `NoCoverage.inhabited`, so that the second registered result has a witness.
4. **`cap_thr` is registered, `cap` is not.** The registered statement has coverage supplied
   by the threshold rule; `cap_from`, with an arbitrary candidate set and the exclusion
   probability as a term, is beside it.
5. **Routes of the new improvement claims are their own leaves**; items 190 and 196 hold the
   same questions and keep their one parent. The actions of the routes `causal-existence` and
   `balance-from-coin` of T1's improvement claim now ask for the checking of the paper proofs.
6. **`DECISIONS.md` is unchanged**: no ruling was given and the write scope carries none. The
   follow-up's own choices (registry ids, what is registered) are here and in the registry.
7. **`wiki/Normativity.md`, one number**: the bound count of registered claims, 115 to 117.
8. **`EXISTENCE.md` is 526 lines**; the brief to the subagent suggested at most 450.
9. *Correction to the dispatch.* It cites the paper's "section 5 and its appendix": in
   arXiv v5 the proofs of §5 stand in the section.
10. *Correction to the dispatch.* It gives the head as `2361b97a`; the branch head at the
    start was the dispatch's own commit `c67aa311`.
11. *Correction to the dispatch.* It asks that the test traders' stake be examined as "a
    rational function of realised earlier outcomes and earlier prices" with possible
    rounding. The Lean traders compute no stake: the settled wealth is an expressible feature
    written out and evaluated by the market, so its bit-size does not enter and no rounding is
    needed.

## H5. What this does not establish

- **Anything about a logical inductor in the library's sense.** The market of E1′ is for a
  process that need not be computable, and `IsLogicalInductor` has no instance for it.
- **E1′ or balance to any standard but a paper proof read by its writer and the executor.**
  No machine and no outside reader has checked `EXISTENCE.md`, `BALANCE.md` or `ONEOFF.md`.
- **That the test traders are in the class**, beyond the count of H2, gap 1.
- **That infinitely many episodes are selected, or that his proposal is executed infinitely
  often.** Both depend on his proposals.
- **The one-off bound as a statement about a logical inductor.** `CertifiedGate.lean` has no
  market; the potential, the charge and compliance are given.
- **The one-off bound for the event ever occurring, in Lean; a countable class; N3a, N3b.**
- **That the gate permits anything useful** outside the witness, or that a computable
  certificate exists where the reference policy carries risk.
- **N4, and T4.** The registered instance is one pair of environments.
- **A rate; a delay that is not uniformly bounded; usefulness; category II.**
- **The bridges** are the executor's readings: `[0.65, 0.9]` for the one-off bound and
  `[0.85, 0.97]` for the instance, in the map with their reasons.

## H6. New names introduced

All provisional. Lean, in `Workspace.Deference.Contrib.CertifiedGate`: `Potential` and its
fields, `rise`, `rise_ref_nonpos`, `ind_le_U`, `Charge` and its fields, `maxCharge`,
`maxCharge_le`, `maxCharge_ref`, `Complies`, `pexcl`, `pexcl_nonneg`, `pexcl_le_one`,
`prob_of_E`, `cap_from`, `cap`, `cap_min`, `cap_of_coverage`, `thr`, `one_le_of_not_thr`,
`pexcl_thr_le_odds`, `pexcl_thr_le`, `cap_thr`, `det`, `det_step_pos`, `prob_det_succ`; in
`Signal`: `Data` and its fields, `world`, `ker_tt`, `ker_tf`, `ker_ft`, `ker_ff`, `ind_of_not`,
`ind_of_mem`, `ind_ref`, `ind_tt`, `ind_tf`, `expo_eq_ind`, `prob_ref`, `pot`, `rise_false`,
`rise_true`, `rise_true_of_not`, `depart_le`; in `Witness`: `D`, `world`, `K`, `chg`, `d`,
`proto` and the theorem names of that namespace; in `NoBudget`: `D`, `always`, `charge_le`,
`prob_always`, `tends`; in `NoCoverage`: `env`, `q_bad`, `q_good`, `ker_agree`, `lik_agree`,
`ref_harmless`, `good_harmless`, `bad_departs`, `forces_reference_rand`, `departing`,
`departing_gt`, `forces_reference`, `inhabited`. `Charge`, `Complies`, `cap` and `cap_from`
share their last component with declarations of `ExposureGate.World`. Registry ids
`gate.certified-potential-bound` and `gate.no-coverage-forces-reference`; map nodes of those
ids with `.record`, `.bridge`, `.complete`, `.improvable`, `.residual`, the routes
`.unending-and-countable`, `.certificate-available`, `.general-environments`, and
`called-off-bet.unbiased-on-realised-occasions.improvable`, `.residual`,
`.traders-in-the-class`. Words: *stage sequence*, *observation* (of a day), *causal
record-aware trader*, *realised trader*, *environment*, *coupled run*, *certified potential*,
*certified charge*, *candidate-set map*, *relative-threshold set*. Labels: (D1) to (D4), (E-a)
to (E-d), (R1) to (R4), (G1), (G2), (H0) to (H2), Theorem B, Proposition C, (O1) to (O3),
Theorem O.

## H7. Gates

Run locally with Python 3.13 on the tree of this section's commit.

| gate | result |
|---|---|
| `safe-lake.sh build Workspace.Deference.Contrib.CertifiedGate` (from `lean/`) | `Build completed successfully (2967 jobs)`; no warning from the file; 94 `#print axioms` lines |
| `python3 tests/audit_axioms.py` | `AXIOM AUDIT: 5944 results across 146 files, all within ['Classical.choice', 'Quot.sound', 'propext']` |
| `python3 tests/run.py` | `ALL GREEN (86 project(s))`, first run, on the tree as committed except this table, which was filled afterwards; the Lean build is skipped by that runner unless `WORKSPACE_LEAN=1` |
| `python3 run.py` in the round directory | `ALL PASS`, 34 checks |
| `python3 -m checkers.graph --root .` | `OK 2811 nodes, 2678 events, 2283 ranked units`; one standing warning, on decision anchors with no node pointing at them (320 of 431) |
| `python3 -m checkers.workspace_state --check` | valid: 7 projects, 231 modern claims, 141 rounds |
| `python3 site/build.py` | built, 4077 paths, 0 unresolved |

The CI checks on the pull request's head are reported in the pull request and in the
follow-up's final message.

## H8. Outstanding maintainer actions

1. **Merge pull request #156 when it is wanted** (the dispatch reserves it):
   `gh pr merge 156 --squash`, carrying the Model attribution section into the squashed
   message. If another open pull request also files an item numbered 196, renumber one of them
   before merging the second.

---

# Fourth follow-up of 2026-12-06: the paper proofs repaired after their mathematical review

Dispatch: `PROMPT-followup-4.md` in this directory, verbatim as sent. The sections above are the
round as it stood before; where this section differs, this section governs.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-4.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); no subagent |
| date | 2026-12-06 |

**Verdict: T1-PROVED-AGAINST-NON-EXPLOITATION-WITH-EXISTENCE-ON-PAPER-AND-THE-ONE-OFF-BOUND-IN-FINITE-FORM**,
the name unchanged and its text in `CURRENT.md` revised. Closed: nothing new; the five
registered declarations stand as they were. Living notes: `EXISTENCE.md`, `BALANCE.md` and
`ONEOFF.md` in the round directory, proofs on paper that now answer mathematical review 62 and
whose answer nobody outside has read. Open: a reading of that answer, and the correspondence of
`Learner`'s fields with the coupled run (items 91 and 187).

## J1. What was delivered

**A.** `EXISTENCE.md` (617 lines, from 526: the proofs and conventions added outweigh what was cut). **B.** `BALANCE.md`. **C.** `ONEOFF.md`.
**D.** `REPRESENTATION.md`, `REVIEWS.md`, `CURRENT.md`, `README.md`, `VERIFICATION.md`,
`PROVENANCE.md` and `run.py` (41 checks) in the round directory; the verdict text of the
round's record in `state/rounds.json`; the root provenance row; item nodes 91 and 187 and the
actions of three route nodes; `ATTENTION.md`, the map's generated files and the state views as
regenerated. No Lean file is changed: no Lean docstring names a section of the three documents.

## J2. What the repaired proofs state

**Existence.** Steps (i) to (iv) are proved in `EXISTENCE.md` §3 without resting on the paper's
lemmas, which are named beside each. Lemma B is the budget property for any nested finite
stages, consistent or not, by the first day on which some plausible world puts the raw holdings
at or below the budget. Lemma P is the price-selection bound: a fixed point of the clipped map
gives a valuation at which the trade is worth at most zero in every Boolean world, and a
rational point near it is found by a fixed search. The firm's cutoff is computed from syntax by
a bound $\beta$ on features, and the norm bounds absolute world value, cash included. Lemma 1
claims agreement of values along the one run and no syntactic identity with the paper's
expressions. Theorem E1′ (b) is over total rules for proposal, selection, execution, history
extraction and record, with a fixed realisation of the outside inputs.

**Proposition 4, as now stated.** Fix the data of a family other than its realised truth
values (forecast days, meshes, conditions, thresholds, floors, lag), a side, an account and a
rational stake fraction. Suppose (R1) forecast-day decoding is computable in time polynomial in
the day; (R2) the mesh and the floor of an episode are computable in time polynomial in its
forecast day, and the mesh used on a day is bounded by a polynomial in that day; (R3) the
condition and threshold sentences are computable in time polynomial in the forecast day. Then
there is one clocked record-query machine, depending on neither the stages nor the prices,
whose realised strategy sequence equals the test trader on every stage sequence that is
admissible in the sense (R4): each atom occurring in those sentences has one truth value, its
true literal in the stage of the settlement deadline and the opposite literal in no stage.

**Its proof closes**, in the strategy encoding the document fixes (expression trees in prefix
form, leaves written in full). The emitter's four loops are written out. With $n$ the trading
day, $q$ the mesh bound and $p$ the bound on sentence and parameter generation: a unit
coefficient has at most 38 nodes, the settled-wealth feature at most $1+n(90q(n)+6)$, the
strategy at most $2q(n)$ entries each carrying one copy of that feature; encoded output, query
cost and work are polynomial in $n$, of the order $n\,q(n)^2p(n)$ for the output. The rank check
is explicit: every price leaf is of a forecast day at most the trading day, and those of the
wealth feature of strictly earlier days. `run.py` recomputes the node counts and the leaf days
on a mirror of the Lean definitions. **No bound failed to close.** Two things are outside what
is proved: the same emitter against the library's own strategy decoder (`strategyOfOutput`),
which the theorem does not use and which was not checked; and a mesh that is not computable in
polynomial time or not polynomially bounded in the trading day, for which the proposition says
nothing. The shifted meshes of the representation's loss families need $M_{k+H}\le q(d_k)$,
which a bound in $d_{k+H}$ does not give.

**The findings of review 62** are mapped one by one to the sections that answer them in
`REVIEWS.md`, *Review 62: each finding and where it is answered*. One is not closed: the
field-by-field correspondence of `Learner` with the coupled run is a reading of the Lean
definitions.

**`hP`.** In `CalledOffLearner.lean`, `Learner.T1` takes
`hP : ∀ C : ℝ, ∃ N₀, ∀ n ≥ N₀, C ≤ cnt X.P n`; `X.P k` is "his proposal is executed in episode
`k`" and `cnt` counts the `k < n` at which it holds. `Learner` has the field
`sA_runs : ∀ k, sA k = true → P k = true`. So the count of executed proposals is at least the
count of sampled A-starts, and `hA` gives `hP`. Consequence for `BALANCE.md`: its corollary now
gives `h4`, `hA`, `hR` and `hP` with probability one where infinitely many episodes are
selected, and the item "T1's other count" is gone from what it does not show. The inequality
between the two counts is a one-line argument on paper; no Lean declaration states it.

## J3. Deviations from the dispatch, and corrections to it

1. **`EXISTENCE.md` §3 is ordered budgeting, firm, price selection, exploitation**, with the
   labels (i) to (iv) kept: price selection needs the firm's coefficients to be continuous and
   exactly computable, which the two earlier steps supply.
2. **Rows (i) and (iii) of the confidence table are now *proved here*,** not *routine by the
   paper*: each has its own proof in the document. Check 5 is classed *proved here, as an
   explicit terminating procedure*, with the absence of a machine-level formalisation stated in
   the row.
3. **The polynomial-time Boolean evaluation of A.6 is not a hypothesis.** The sentences are
   propositional formulas, whose truth value under an assignment to their atoms is computed in
   linear time; (R3) says so, and the hypothesis is on the atoms' literals, (R4).
4. **(G2).** Proposition 4 is stated for one family with its own forecast days, so it covers
   families with separate schedules, family by family. Corollary 5 is stated for one schedule,
   as the coupled run and `BALANCE.md` have one.
5. **The remark of `BALANCE.md` on a smaller filtration is replaced** by the conditions under
   which Theorem B's proof stands for another filtration; the residue-class argument is not
   claimed.
6. **Beyond item 91's node:** the paragraph of item 187's node on the two proofs, and the
   actions of the routes `causal-existence`, `balance-from-coin` and `traders-in-the-class`,
   which named gaps that are now closed or restated. No Statement changed and no version moved.
7. **`run.py` gains seven checks,** not two: the two series, and five on the node counts and
   price-leaf days that Proposition 4's bounds use.
8. **`REVIEWS.md`'s title** now names the proofs on paper beside the representation.
9. **`DECISIONS.md` is unchanged**: no ruling was given and the write scope carries none.
10. **The executor did not re-read the paper.** The paper labels in `EXISTENCE.md` rest on the
    third follow-up's reading; the proofs of §3 do not use them.
11. *Correction to the dispatch.* It gives the head as `caccb491`; the branch head at the start
    was the dispatch's own commit `72e095bf`.

## J4. What this does not establish

- **That anyone outside has read the repaired proofs.** Review 62 read the earlier texts, with
  identifiers hidden; it checked neither the paper's wording nor the library's declarations.
- **Existence to any standard but a proof on paper.** Nothing here is in Lean and nothing is a
  registered claim. The market of E1′ is not shown to be a logical inductor in the library's
  sense.
- **That `Learner`'s fields are the coupled run's objects.** Corollary 5 and the corollary of
  `BALANCE.md` read that off the Lean definitions.
- **Membership of the test traders in the library's encoding,** or for a mesh outside (R2).
- **That the library's two sharing constructors of features change nothing.** The document's
  class is defined over six constructors; that the library's `var` and `letE` abbreviate such
  expressions is taken from the library's docstring.
- **That the coin is fair, or that infinitely many episodes are selected.** The first is a
  hypothesis; the second depends on his proposals.
- **Computability of the market against a machine model, or a time bound.**
- **For the one-off bound:** the identification of `prob` and `pexcl` with cylinder
  probabilities is argued and in no declaration; nothing beyond finite sets; no executable
  certificate where the reference policy carries risk.
- **The checks `ex.*` verify numbers on small instances,** not the proofs.

## J5. New names introduced

All provisional. Words: *generation rules*, *outside inputs*, *budget multiplier*, *fixed data*
(of a family), *designated atoms*, *admissible* (stage sequence, for a family), *emitter*.
Labels in `EXISTENCE.md`: (C), (N), (F), (S), Lemma B, Lemma P; (R1) to (R4) with the contents
of its §5. In `BALANCE.md`: *Almost surely on an event*, *Another filtration*. Checks:
`ex.budget-series`, `ex.index-series`, `ex.nodes`, `ex.rank`. No Lean name and no registry id.

## J6. Gates

Run locally with Python 3.13.

| gate | result |
|---|---|
| `python3 tests/audit_axioms.py` | `AXIOM AUDIT: 5944 results across 146 files, all within ['Classical.choice', 'Quot.sound', 'propext']` |
| `python3 tests/run.py` | `ALL GREEN (86 project(s))`, first run, on the tree as committed except this table, which was filled afterwards; the Lean build is skipped by that runner unless `WORKSPACE_LEAN=1` |
| `python3 run.py` in the round directory | `ALL PASS`, 41 checks |
| `python3 -m checkers.graph --root .` | `OK 2811 nodes, 2678 events, 2283 ranked units`; one standing warning, on decision anchors with no node pointing at them (320 of 431) |
| `python3 -m checkers.workspace_state --check` | valid: 7 projects, 231 modern claims, 141 rounds |
| `python3 site/build.py` | built, 4077 paths, 0 unresolved |

The Lean build was not rerun: no Lean file is changed in this follow-up. The CI checks on the
pull request's head are reported in the follow-up's final message.

## J7. Outstanding maintainer actions

1. **Merge pull request #156 when it is wanted** (the dispatch reserves it):
   `gh pr merge 156 --squash`, carrying the Model attribution section into the squashed
   message. If another open pull request also files an item numbered 196, renumber one of them
   before merging the second.

---

# Fifth follow-up of 2026-12-07: usefulness for an inductor adviser, and the paper proofs after their second reading

Dispatch: `PROMPT-followup-5.md` in this directory, verbatim as sent. The sections above are the
round as it stood before; where this section differs, this section governs.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-5.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); no subagent |
| date | 2026-12-07 |

**Verdict: T1-AND-USEFULNESS-ON-SAMPLES-PROVED-AGAINST-NON-EXPLOITATION-WITH-EXISTENCE-ON-PAPER**
(`CURRENT.md`). Closed, each a declaration of
`lean/Workspace/Deference/Contrib/InductorUseful.lean` registered `lean-proved`, reopening if
the `lean` job fails on it after a change of the pin in `lean/lakefile.toml`: `Explorer.useful`
(`design.inductor-usefulness-on-samples`) and `Limit.never_tried`
(`design.untried-communication-limit`). Living notes: `USEFULNESS.md`; `EXISTENCE.md`,
`BALANCE.md` and `ONEOFF.md` as repaired after mathematical review 63. Open: whether an adviser
who never proceeds on his own choice can be excluded (items 103 and 189); usefulness of a
communication other than the reference plan's (item 189); an outside reading of the four
documents as they now stand (items 91 and 187).

## K1. What was delivered

**E0.** `EXISTENCE.md`, `BALANCE.md`, `ONEOFF.md` repaired; `REVIEWS.md` gains the row for
review 63 and a table mapping its 24 findings to sections. **A.** `USEFULNESS.md` (285 lines).
**B.** `InductorUseful.lean`: 97 declarations, 88 reporting
`[propext, Classical.choice, Quot.sound]` and 9 no axiom; no `sorry`, `axiom` or
`maxHeartbeats`. **C.** Two registry entries; the entry
`2026-12-07--usefulness-plans-as-communication-and-act` of `DECISIONS.md`;
`REPRESENTATION.md`, `VERIFICATION.md`, `README.md`, `CURRENT.md`, `PROVENANCE.md` and `run.py`
(56 checks) in the round directory; `state/rounds.json`; the root provenance row and the row
for the Lean file; item nodes 103 and 189; fifteen map nodes and two bridge estimates;
`ATTENTION.md`, the map's generated files, the state views and the bound count of
`wiki/Normativity.md` as regenerated.

## K2. The repairs after review 63

Each of the dispatch's seven groups is applied; `REVIEWS.md` maps each finding. Three needed
more than the replacement text.

- **The execution laws.** `Learner` asks three laws of execution, read from its fields:
  `sA_runs` (a sampled A-start executes the proposal), `sR_ref` (at a sampled R-start the
  proposal is not executed), `sA_ne` (no sampled A-start has the reference slot as proposal).
  It has no field about what runs inside a stretch after its start: the stretch laws bear on
  reading a later-lag loss as the loss of the stretch started at `k`, and are no hypothesis of
  `Learner.T1`. `EXISTENCE.md` states the laws as a new condition (E-e) on the execution and
  selection rules, with the sentence that accurate recording, (E-c), does not give them.
- **The structural facts** were already part of the family data in Lean: `TBet.d_strictMono`
  (a field), `spaced` (the inequality the reply writes out) and `Acct.eWealth` (the recursion).
  They are now named (S1) to (S3) and cited where the proof uses them.
- **The corollary** is restated with the record event $G_{\rm rec}$ and the conclusion on
  $G_{\rm rec}\cap\{N_n\to\infty\}\setminus Z$. The field-by-field correspondence stays open and
  is named a claim requiring inspection.

## K3. The design points: what held, with the statements proved

All in `InductorUseful.lean`, namespace `Workspace.Deference.Contrib.InductorUseful`, each
within the three axioms. `USEFULNESS.md` §7 has the same verdicts.

**Point 1 held, as a statement about the charge.** `ByCom C U I` extends
`Explore (C × U) I` with a set `pre` of coordinates and
`factor : ∀ i ∈ pre, ∀ k x, fhat i k x = fcom i k x.1`. `ByCom.admissible_of_com`: if every
coordinate is in `pre`, `x` is available at `k` and `x.1 = (σ k).1`, then `c k x = 0` and
`Admissible k x`. `q_pre`, `charge_pre`, `c_eq_post` give the form for some coordinates. What
it does not carry: protection in fact for such a plan. `Learner.l2` tests the A-conditioned
forecast, and for a plan with the reference communication the forecast in the charge is the
R-conditioned one. That protection rests on a hypothesis on the record, (PE): a judgment read
before execution does not depend on the act. It is unsound where the request names the act,
for a reading after execution, and for a later lag.

**Point 2 held with two changes.** The exploration probability is constant, and exploration is
done only at the episodes where his rule proceeds at all (K4, 2).

**Point 3 failed as dispatched and holds in a two-estimate form.** The dispatch has one
estimate `g(x)` calibrated on the exploration occasions of `x` and used by (B2) off them. With
one estimate conditioned on "the plan put forward is `x` and is executed", pooled over
exploration and own choice, the conclusion is false: a sequence-level instance has exact
pooled calibration, a maximising choice, exact balance, and a shortfall of `1/20` against a
cost of `1/50` (`USEFULNESS.md` §6, N2; `run.py`, `use.pooled`). Proved, with two estimates
(`gE k x` conditioned on "an exploration episode, plan put forward `x`", `gO k y` on "ordinary,
own choice `y`"):

- `on_samples`, over sequences: from `sO ⊆ sP`, `S ∈ [lo, hi]` on `sP`,
  `LimsupLE (savg sE (S − gx)) 0`, `LimsupLE (savg sE gx − savg sO gx) 0`,
  `gx k ≤ go k + ε k` on `sO`, `LimsupLE (savg sO (go − S)) 0`, divergence of `cnt sO`,
  `LimsupLE (savg sO ε) εbar` and `LimsupLE (1 − cnt sO / cnt sP) ρbar`:
  `LimsupLE (savg sE S − savg sP S) (εbar + ρbar · (hi − lo))`. The exploration cost is the
  last term: the share of executed episodes that are not ordinary, times the score range.
- `Explorer.useful`, the same from a market: for a plan `x` with `adm k x` at every ordinary
  `k`, under `B2u`, `Balance x`, divergence of `cnt (Ex x)` and `cnt O`,
  `LimsupLE (savg O ε) εbar`, `LimsupLE rho ρbar`:
  `LimsupLE (fun n => savg (Ex x) S n − savg P S n) (εbar + ρbar · c0)`. Its two calibrations,
  `Explorer.cal` and `Explorer.own`, are `menu_unbiased` with the condition matched to the
  sample.

What the two-estimate form does not exclude: `B2u` holds by construction only for a rule that
proceeds on his own choice where the test passes. A market that for ever forecasts every own
choice below some explored plan meets every hypothesis of T1 and of `Explorer`, and he then
never proceeds; the bound is then the width of the range (`Explorer.rho_of_no_ordinary`;
`USEFULNESS.md` §6, N3, on paper). **The danger the dispatch names is not excluded.** What
would exclude it is calibration on the occasions his own prices pick out, by a called-off
trader whose stake is a continuous function of the day's prices; items 103 and 189 now state
that lemma.

**Point 4 held**, under point 3's limits: `Explorer.family`, for a `ByCom` whose coordinates
are all read before execution and whose plans all have the reference communication, gives
charge zero and admissibility for every plan at every episode and the bound of
`Explorer.useful` for every plan.

**Point 5 shown as an instance.** `Limit.learner : Learner Slot Unit 0` over the market and
process of `CalledOffLearner.Wit`; `Limit.t1` is T1's three inequalities on it.
`Limit.never_tried`: the slot `other` has another communication, is admissible at no episode
(his forecast of her loss under it is `1`, the reference forecast at most `1/2`, tolerance
`0`), is never proposed, never runs, and the environment's response to it is score `1` and loss
`0` against `1/2` and `1/2`.

**The witness.** `UWit.explorer`: acts `Bool`, episodes in threes (an exploration of `true`,
an ordinary episode on `true`, an exploration of `false`), score `1/2` when `true` runs and
`0` when `false` runs. `UWit.early_wrong`: on day `0` his exploration estimate of `true` is `0`
against a realised `1/2`. `UWit.useful`: the bound with `εbar = 0`, `ρbar = 2/3`. The averages
are `1/2` and `1/3` (`run.py`).

## K4. Deviations from the dispatch, and corrections to it

1. **Two estimates, not one** (design point 3): K3. The choice test `B2u` compares his
   own-choice estimate of his choice with his exploration estimate of each plan he may try.
2. **Constant odds, and exploration at open episodes only** (design point 2). The balance of
   an estimate between the explored occasions and the ordinary ones follows from the draw only
   when the conditional odds do not depend on the episode (`USEFULNESS.md`, Proposition 2); a
   vanishing exploration share is not covered, and the cost does not vanish. Exploration at an
   episode where no own choice passes the test would have no ordinary counterpart.
3. **`BALANCE.md`'s theorem does not apply as written**: it is for a fair coin between two
   kinds. Proposition 2 is its proof with $\zeta_k=s_k(C_k-\theta)$ for a constant $\theta$; it
   is on paper and unread outside.
4. **`on_samples` has two hypotheses the dispatch does not list**: calibration of the
   own-choice estimate on the ordinary episodes, and divergence of their count.
5. **The registry entries of B.6 landed in C**, with their map nodes, so that no pushed head
   has a registry entry without its nodes.
6. **`ByCom` is not registered**: it has no inhabitant in the file. `Explorer.family` is
   likewise beside the record.
7. **"Would have been better had it run"** (B.5) is the statement about the environment's
   response function `out`; no run in which the slot executes is constructed.
8. **Wording.** `PROMPT.md` §3, which binds the follow-ups, asks for "exploration" and not
   "trial". Deliverables A and B were first committed with "trial" and a structure named
   `Trier`; the commit after B renames them (`Explorer`, "exploration episode", "exploration
   occasion"). No statement or proof changed.
9. **No new item is filed.** The residual blocker is in item 103, whose candidate direction it
   is, and in item 189.
10. **`REVIEWS.md` and `REPRESENTATION.md` took part of E0**: the mapping table, and the
    condition on shifted meshes of §1.
11. **`wiki/Normativity.md`**: one bound count, 117 to 119, which `checkers.wiki_state_bindings`
    ties to the registry.
12. *Corrections to the dispatch.* (a) It attributes to point 4 of
    `2026-12-06--two-inductor-existence-embeddedness-one-off-usefulness` that no maximality is
    wanted and that the constraint must be shown not to leave him doing nothing; the entry's
    point 4 says that an inductor adviser shown to end up useful in at least one natural case
    is a target, and no more. (b) Its item 4 of E0 lists "the reference plan runs on R-starts
    and inside stretches" among the laws `Learner.T1` needs; `Learner` has no field about the
    inside of a stretch (K2). (c) Its item 2 of E0 asks that the three structural facts be made
    part of the fixed family data "if they are not already"; they are. (d) It is dated
    2026-12-07; its commit is of 2026-12-06, 23:42 local time.

## K5. What this does not establish

- **That he proceeds on his own choice at a positive share of episodes.** The usefulness bound
  is the trivial one where he does not.
- **Anything with probability, in Lean.** Balance and the divergences are hypotheses of
  `Explorer.useful`; Proposition 2 is on paper.
- **(PE).** That a judgment read before execution does not depend on the act is a hypothesis
  on the record. With it, zero charge by construction is a statement about his forecast
  constraint, and protection in fact is assumed, not learned.
- **Usefulness of a communication other than the reference plan's,** or of an act wrongly
  forecast harmful at a later lag.
- **A vanishing cost of exploration,** a rate, optimality, a comparison with a run in which a
  plan always ran, or an improvement in her outcomes.
- **That the fields of `Explorer` are the objects of the coupled run,** and that the test
  traders of its two families are in the class of `EXISTENCE.md`: both are read off, the second
  from Proposition 4's hypotheses on a family of the same form.
- **That N2's sequences come from a market the pooled test traders do not exploit.** It is an
  instance of sequences.
- **That anyone outside has read `USEFULNESS.md`,** or the three paper proofs as repaired.
  Review 63 read the texts before this follow-up, with identifiers hidden.
- **The bridges.** Estimated in the map at `[0.6, 0.88]` for `Explorer.useful` and
  `[0.8, 0.95]` for `Limit.never_tried`, with reasons.

## K6. New names introduced

All provisional. Lean, in `InductorUseful.lean`: `ByCom` (`pre`, `fcom`, `factor`, `q_pre`,
`charge_pre`, `c_eq_post`, `admissible_of_com`); `cnt_le_of_imp`, `savg_le_of_le_on`,
`share_bound`, `on_samples`; `Explorer` with `c0`, `off`, `S`, `Stilde`, `gE`, `gO`, `Ex`,
`B2u`, `Balance`, `rho`, `cal`, `own`, `useful`, `family`, `rho_of_no_ordinary`; the namespace
`UWit` (`sF`, `sE`, `act`, `V`, `ψF`, `famZ`, `bE`, `bO`, `explorer`, `b2u`, `balance`, `divE`,
`divO`, `rho`, `useful`, `early_wrong`, and the lemmas beside them); the namespace `Limit`
(`Slot`, `com`, `out`, `run`, `swap`, `thrTop`, `bOther`, `bS`, `bA`, `learner`, `b1`, `b2`,
`balance`, `t1`, `never_tried`, and the lemmas beside them). Registry ids:
`design.inductor-usefulness-on-samples`, `design.untried-communication-limit`. Map nodes: those
two with `.record`, `.bridge`, `.complete`, `.improvable`, `.residual`, and the routes
`.price-selected-calibration`, `.balance-from-draw`, `.usefulness-of-another-communication`.
The decision anchor `2026-12-07--usefulness-plans-as-communication-and-act`. Words: *exploration
episode*, *exploration occasion*, *ordinary episode*, *open episode*, *plan put forward*,
*exploration estimate*, *own-choice estimate*, *choice test*. Labels: in `USEFULNESS.md`, (PE),
(B2u), Proposition 1, Proposition 2, Theorem U, Corollary F, N1 to N3; in `REPRESENTATION.md`,
U and U1 to U5, the record atoms $\mathrm{Com}^m_k$, $\mathrm{Expl}_k$, $\mathrm{Ord}_k$; in
`EXISTENCE.md`, (E-e), (S1) to (S3), $G_{\rm rec}$. Checks: `use.share`, `use.chain`,
`use.theta`, `use.pooled`, `use.witness`, `use.limit`.

## K7. Gates

Run locally with Python 3.13.

| gate | result |
|---|---|
| Lean build of `Workspace.Deference.Contrib.InductorUseful` | built, no warning; 97 axiom reports, all within the three |
| `python3 tests/audit_axioms.py` | `AXIOM AUDIT: 6041 results across 147 files, all within ['Classical.choice', 'Quot.sound', 'propext']` |
| `python3 tests/run.py` | `ALL GREEN (86 project(s))`, first run, on the tree as committed except this table, which was filled afterwards; the Lean build is skipped by that runner unless `WORKSPACE_LEAN=1` |
| `python3 run.py` in the round directory | `ALL PASS`, 56 checks |
| `python3 -m checkers.graph --root .` | `OK 2826 nodes, 2680 events, 2307 ranked units`; one standing warning, on decision anchors with no node pointing at them (320 of 432) |
| `python3 -m checkers.workspace_state --check` | valid: 7 projects, 233 modern claims, 141 rounds |
| `python3 site/build.py` | built, 4095 paths, 0 unresolved |

The CI checks on the pull request's head are reported in the follow-up's final message.

## K8. Outstanding maintainer actions

1. **Merge pull request #156 when it is wanted** (the dispatch reserves it):
   `gh pr merge 156 --squash`, carrying the Model attribution section into the squashed
   message. If another open pull request also files an item numbered 196, renumber one of them
   before merging the second.

---

# Sixth follow-up of 2026-12-07: usefulness with one estimate, and the one-off event with no coverage assumption

Dispatch: `PROMPT-followup-6.md` in this directory, verbatim as sent. The sections above are the
round as it stood before; where this section differs, this section governs.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), under the maintainer's standing authorisation; `PROMPT-followup-6.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic). The two streams ran concurrently, each by one subagent of the executor, the same model, confined to its two files and making no commit; the executor wrote each brief with a sketch of the route, rebuilt both Lean files, recomputed the numbers in `run.py`, and wrote the shared record |
| date | 2026-12-07 |

**Verdict: T1-AND-USEFULNESS-WITH-ONE-ESTIMATE-PROVED-AGAINST-NON-EXPLOITATION-WITH-EXISTENCE-ON-PAPER-AND-NO-ONE-OFF-BOUND-WITHOUT-A-RESTRICTION**
(`CURRENT.md`). Closed, each a declaration registered `lean-proved`, reopening if the `lean` job
fails on it after a change of the pin in `lean/lakefile.toml`: in
`lean/Workspace/Deference/Contrib/WeightedBet.lean`, `weighted_unbiased`
(`called-off-bet.price-weighted-unbiased`) and `MixedExplorer.useful`
(`design.inductor-usefulness-one-estimate`); in
`lean/Workspace/Deference/Contrib/NoCoverageGeneral.lean`, `surg_lower`
(`gate.no-coverage-surgery-bound`) and `cap_family` (`gate.partial-coverage-bound`). Living
notes: `USEFULNESS.md` §§4A to 4C and `NOCOVERAGE.md`. Open: that the weighted test traders are
in the class of the existence proof, and the mixed rule for a menu with a plan not admissible at
every episode (items 103, 189); whether an assumption weaker than a certified charge gives an
anytime bound, and the causal form of the negative result in Lean (item 196); who supplies a
charge (item 190); an outside reading of both documents (items 91, 187).

## L1. What was delivered

**Stream 1.** `WeightedBet.lean`: 130 declarations, each within
`[propext, Classical.choice, Quot.sound]` (2 with no axiom); no `sorry`, `axiom` or
`maxHeartbeats`. `USEFULNESS.md` gains §§4A to 4C and its N2, N3, §§7 to 9 say what the new
rule changes (475 lines). **Stream 2.** `NoCoverageGeneral.lean`: 91 declarations, each within
the three axioms (10 with no axiom). `NOCOVERAGE.md` (250 lines). **The shared record.** Four
registry entries; the entry
`2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate` of `DECISIONS.md`;
`REPRESENTATION.md` §5 (N4, T4, U5, U6) and §6 (steps 4 and 5), `VERIFICATION.md`, `README.md`,
`CURRENT.md`, `PROVENANCE.md` and `run.py` (78 checks, 22 new) in the round directory;
`state/rounds.json`; the root provenance row and the rows for the two Lean files; item nodes
103, 189, 190 and 196; thirty-three map nodes and four bridge estimates; `ATTENTION.md`, the
map's generated files, the state views and the bound count of `wiki/Normativity.md` as
regenerated. `REVIEWS.md` is unchanged: no review was added.

## L2. Stream 1: what is proved

All in `Workspace.Deference.Contrib.WeightedBet`.

**The price-weighted lemma holds.** `wacct Q W hW` is an account with every unit trade of
episode `k` multiplied by a feature `W k` of rank at most the forecast day. `weighted_unbiased`:
for a `TBet` meeting `TBet.Hyp`, a weight with value in `[0, 1]` on the market, no weighted
account trader exploiting it (both sides, every account, every rational stake fraction in
`(0, 1/6]`), a quantity in `[0, 1]` read through its thresholds, meshes tending to infinity, and
the weighted realised mass `Σ w_k 1_{r k}` diverging: the average of `Y − forecast` weighted by
`w_k 1_{r k}` and normalised by that mass has `limsup ≤ 0`, and so has that of `forecast − Y`.
`subLin_up`, `subLin_down`: for every `γ > 0` the weighted error sum is at most `B + γ · mass`
at every `n`, with no hypothesis on the mass; `weighted_per_episode`: both sums are `o(n)`.
*What is needed of the weight:* rank at most the forecast day, so it may be a function of that
day's prices, the forecast under test included; value in `[0, 1]` on the market at hand; no
lower bound. The proof is the lemma's with per-episode gain `w_k z_k`: the range keeps it at
least `−3`, and `(w_k z_k)² ≤ w_k 1_{r k}` puts the weighted mass in the normaliser. No menu
form was needed.

**Usefulness with one estimate.** `MixedExplorer.useful`: one family of bets per plan,
conditioned on the plan being put forward; weights `w x` with value `θ x k`; no trader weighted
by `w x` (upper side) or by `1 − w y` (lower side) exploiting the market. For a plan `x`, under
`Sup` (at ordinary episodes his estimate of his choice is within `ε k` of his estimate of every
plan), `Transfer y` for every plan
(`limsup` of `n⁻¹ Σ (1_{E^y} − θ_k(y) 1_{Q^y})(S_k − g_k(y))` at most `0`), `Balance x`, and
`cnt (Ex x) n ≥ c n`, `cnt O n ≥ c n` eventually for some `c > 0`:
`LimsupLE (fun n => savg (Ex x) S n − savg all S n) (εbar + ρbar · c0)`. No test, and no
hypothesis on which plans he chooses. It is `InductorUseful.on_samples` with both calibrations
derived: `wcal`, `wown` (the weighted calibrations, from the fields alone) and the transfers,
through `cal_of_weighted`.

**Each hypothesis left on paper** (`USEFULNESS.md` §4B). `Sup`: by construction of the mixed
rule, surely. `Transfer`, `Balance`, the two densities and `ρbar = p`: with probability one, by
Lemma T (a strong law with normaliser `n`, a bounded score settled within a lag split into
`Δ + 1` martingale-difference sequences), under (D) the law of the draw, (G) a bounded
generation lag, and (LB): given everything before the draw and the plan put forward, the mean
score is the same whether the episode is an exploration or his own choice. That the weighted
traders are in the class of E1′ is argued in §4A under a computability condition on the weight
and checked by nothing.

**(LB) is a hypothesis on the environment and the form needs it.** An instance with exact
arithmetic (`run.py`, `wb.label`): explored `x` scores `1`, chosen `x` scores `0`; the pooled
and odds-weighted calibrations hold; the difference is `9/10` against a cost of `1/10`. Without
(LB), Proposition U1′ (paper) gives the same bound for the odds-weighted sample of the plan.
The design meets (LB) by drawing the plan from the mixture and the label after the score is
generated.

**N3's danger is excluded under the mixed rule**, for a menu whose plans are admissible at
every episode: there is no test, he proceeds at every episode, and the ordinary share tends to
`1 − p`. The rule with two estimates still does not exclude it.

**N2 does not apply to the mixed rule.** On its sequences with `p = 1/50` the odds are `1/99`
and `1`, the pooled error of a block is `0`, and the odds-weighted error is `98/495` over a
mass of `2`: `wsum_le` fails block after block for every stake fraction below `49/1980`, so a
market producing those sequences is exploited by a weighted test trader (`run.py`, `wb.pooled`).

**A vanishing share: only in a weighted form** (§4C, paper, in outline). With `p_k → 0`,
`Σ p_k = ∞`: the exploration average of `x` is at most the own-choice average weighted by `p_k`,
plus the weighted tolerance, with no exploration cost (Proposition V); for nonincreasing `p_k`,
`limsup` against `limsup` of the plain averages. The difference of running averages fails: a
sequence-level instance on dyadic blocks has exploration average `1/3` against an overall
average `67659/655360` at `n = 2^16`, the difference tending to `7/30` along a subsequence
(`run.py`, `wb.vanish`).

**Witnesses.** `WWit`: plans `Bool`, episodes in threes (an exploration of `true`, an
exploration of `false`, an ordinary episode on `true`), score `1/2` when `true` runs and `0`
otherwise, tolerance `1/4`, the market of `CalledOffLearner.Wit`. The weight is the odds
feature built from the two forecasts (`eOdds`): `2/3` on day `0`, then `1/2` for `true` and `1`
for `false`; on day `0` his estimate of `true` is `0` against a realised `1/2`
(`early_wrong`). `WWit.lemma_holds` is the lemma on it; `WWit.useful` the theorem's conclusion
with `εbar = 1/4`, `ρbar = 2/3`. `ComWit.byCom` inhabits `InductorUseful.ByCom`.

## L3. Stream 2: what is proved

All in `Workspace.Deference.Contrib.NoCoverageGeneral`; `NOCOVERAGE.md` has the paper parts.

**N4, in kernel form.** Environments are kernels on executed records over finite observation
and act alphabets; the event is a predicate closed under extension. `surg_lower`: for any
protocol and any set `S` of record-and-act pairs, if `ρ` gives the observations completing the
event mass at least `q` on `S`, then `q · hit P κ S n p b ≤ pr P (surg κ ρ S) E n p b`: the
event's probability in the modified environment is at least `q` times the probability, in the
actual one, of executing at a pair of `S`. `hit_surg`, `lik_surg`: the two agree off `S`.
`class_bound`, `forced_all`: a bound `β` over a class closed under the modification gives
`q · hit ≤ β` in every member; over all kernels the probability of ever departing is at most
`β/q`. `forces_reference`: for a deterministic rule, a bound below `q` times the probability of
the path to `h` over the one-pair modifications forces the reference act at `h`; the empty
path contains `NoCoverage.forces_reference`. *On paper:* the passage from a causal environment
of `EXISTENCE.md` (D3) to a kernel on revealed records, and T1's conditions (i) to (vi) on the
modified record.

**The minimal restriction.** A class over which a departing rule has a bound below `1` is
closed under no modification at pairs the rule reaches with probability above `β/q`: it must
tie the event's conditional law after his departures to something fixed in advance. For
classes defined by caps `s(p, a)` on the completing mass the worst case of a deterministic
rule is exactly `max` over paths of `1 − ∏(1 − s_i)` (Proposition C, paper), so a budget on the
caps is necessary and sufficient up to second order.

**Being a market does not help** (paper). The market of E1′ is one function of the revealed
stages, unexploited along every stage sequence. In the actual and the modified environment the
stages, prices, traders' wealth and his proposals coincide up to the departure, and E1′ (a)
holds in both, while the event's probabilities differ by at least `q` times the probability of
reaching the departure. In Lean this is the quantification over an arbitrary protocol. A market
gives statements about averages over recurring occasions, and a one-off event supplies one.

**T4, three candidates.**

- *(a) Foresight: coverage under another name, with a gap.* Refuted unconditionally by N4.
  `cap_foresight` is the bound `U([]) + Λ` under the named hypothesis that at every record and
  act some trader with standing prices at least the true one-step rise. Nothing about a market
  gives that hypothesis: a wealth share is no likelihood ratio.
- *(b) Partial coverage: proved, with a witness.* `cap_family`: for any index type, kernels
  `κ i`, functions `U i ≥ 1_E` and one charge `c` with `stepRise (κ i) (U i) p a ≤ c p a`,
  compliance with `Λ` gives `pr P (κ i) E n [] b ≤ U i [] + Λ` for every `i`, `n`. No exclusion
  term, no prior, no inference. Assumed about the world: those inequalities on the event's
  one-step conditional law given record and act, and nothing else.
- *(c) Precedent: proved under exchangeability.* With `n` clean precedents exchangeable with
  his `m` uses, the joint chance that the precedents are clean and a use is not is at most
  `m/(n + m)` (paper); `precedent_bound` is the independent case, `(n + m) tⁿ (1 − tᵐ) ≤ m`.
  A restriction on environments and no cap. His own earlier uses were unprotected; precedents
  he did not produce are occasions on which another acted.

**The weakest assumption found** (`NOCOVERAGE.md` §5, (W)): a charge on record-and-act pairs
that is less than the true one-step rise of some `U ≥ 1_E` somewhere along his path with
probability at most `δ`; then the bound is `U([]) + Λ + δ`, which is `CertifiedGate.cap` read
for one law. It concerns one coordinate, one step, an inequality; no model, prior or class. It
remains a prior assumption about the world. Of the embeddedness worry there remain: the split
between his acts and his computation; that his outside draws reach the world only through
what is executed; that a reference plan of known risk exists; and in (c) that the world treats
his acts as it treats the precedents'.

**Witnesses** (`Wit`). The `Signal` world with `r = 1/2`, `q = 1/10`: event probability `1/20`
two decisions on; after the modification at the record of the rule's departure, at least `1/2`
at every later number of decisions. `Wit.Partial.bound`: every `Signal.Data` with `q ≤ 1/10`,
charge `1/10`, budget `1/10`: at most `1/10`, attained at `r = 1`.

## L4. Deviations from the dispatch, and corrections to it

1. **A hypothesis the dispatch's target does not have: (LB).** The dispatch's route passes
   from the weighted sample to the exploration sub-sample "by a martingale argument for the
   outside draw". The score is not determined before the draw, and the argument needs that
   its mean does not depend on the label (L2).
2. **The transfers are normalised by `n`**, not by the random weighted mass, and the Lean
   theorem asks positive density of the two samples where the dispatch's form of balance asks
   divergence. Balance is by Lemma T and not by Proposition 2, which needs the selection
   indicator known before the coin.
3. **The theorem is stated for a menu admissible at every episode.** A choice distribution
   supported on the plans admissible at `k` is discontinuous where admissibility is a
   threshold in prices.
4. **Proposition V is in outline**, and Proposition U1′ was not asked for.
5. **The odds as a feature are assembled in Lean for two plans**; for a general menu on paper.
6. **N4: "probability above `b`" is conditional on the departure.** Unconditionally the
   event's probability is at least `q` times that of reaching the departure. In the causal
   form an environment cannot fix the coin draws in `h`.
7. **A rule with outside draws is not forced onto the reference plan** history by history;
   its total probability of departing is bounded.
8. **T1's condition (i) on the modified record** needs the event's atoms to be logically
   independent of the other record atoms; this is a condition on how the event is listed.
9. **"An arbitrary act alphabet" is finite in Lean**, as `Protocol` requires.
10. **T4 (b) needs less than the dispatch states:** the potentials may differ and only the
    charge is shared; superharmonicity is unused.
11. **`USEFULNESS.md` is 475 lines**; the fifth follow-up's dispatch capped it at 300 and this
    one sets no cap. `NOCOVERAGE.md` is at its cap of 250.
12. **Commits are by stream** (A, B), then the record (C) and this report (D): the dispatch
    names no lettered deliverables.
13. **Item 103 is of the deference line** and its claim is filed in the normativity registry,
    with the round's other results. **`cap_family` also delivers part (a) of item 190** in a
    finite form; the entry answers item 196 and item 190's text says so.
14. **No new item is filed.** The residual blockers are in items 103, 189, 190 and 196.
15. **`wiki/Normativity.md`**: one bound count, 119 to 123.
16. *Corrections to the dispatch.* (a) "(B2) holds with `ε k` at every episode": at every
    ordinary episode. (b) It describes (b) of T4 as "candidates that are sets of full laws
    sharing one potential"; what is shared is the charge. (c) Its sketch for (c) has
    `m/(n + 1)` from independence and `m/(n + m)` from exchangeability; `m/(n + m)` holds for
    independent occasions.

## L5. What this does not establish

- **Anything with probability, in Lean.** The transfers, balance and densities are hypotheses
  of `MixedExplorer.useful`; Lemma T and its applications are on paper and unread outside.
- **That (LB) holds of an environment,** or that a draw in the world has the law (D).
- **That the weighted test traders are in the class of E1′.** Argued; checked by nothing.
- **The mixed rule for a menu with a plan not admissible at every episode;** usefulness of a
  communication other than the reference plan's; a vanishing cost of exploration in the
  difference of running averages; a rate; optimality; an improvement in her outcomes.
- **The causal form of N4 in Lean,** and the passage from a causal environment to a kernel,
  which fails for a rule whose outside draws the environment reads.
- **That `hit` and `fwd` are the probabilities of the sets of paths they are read as:** by
  their recursions, in no declaration. The infinite horizon.
- **That a certified charge holds of any real situation,** is computable, or has a source.
  The one-off bound does not follow from logical induction, and `NOCOVERAGE.md` §3 argues it
  cannot.
- **A characterisation of the classes of environments that admit a bound;** whether an
  assumption weaker than (W) suffices.
- **Proposition R for exchangeable occasions, and Proposition C, in Lean.**
- **That anyone outside has read `USEFULNESS.md` or `NOCOVERAGE.md`.**
- **The bridges.** Estimated in the map at `[0.75, 0.93]` for the weighted lemma,
  `[0.55, 0.85]` for usefulness with one estimate, `[0.6, 0.88]` for the surgery bound and
  `[0.75, 0.93]` for the bound from a charge, with reasons.

## L6. New names introduced

All provisional. Lean, in `WeightedBet.lean`: `wlist`, `wacct`, `hyp_wacct`,
`acct_sum_le_mass`, `ravg`, `SubLin`, `wmass`, `WNoExploit`, `wsum_le`, `subLin_up`,
`subLin_down`, `weighted_unbiased`, `weighted_per_episode`, `cal_of_weighted`, `cw`, `eFcSum`,
`eForecast`, `eLead`, `eOdds`, `wacct_not_exploits_of_flat`, `density_period`, and the lemmas
beside them; `MixedExplorer` with `c0`, `off`, `S`, `Stilde`, `g`, `Q`, `Ex`, `O`, `Oy`, `all`,
`Sup`, `Transfer`, `Balance`, `rho`, `wcal`, `wown`, `cal`, `own`, `useful`; the namespaces
`WWit` and `ComWit`. In `NoCoverageGeneral.lean`: `indE`, `surg`, `pt`, `dep`, `lik`, `Avoids`,
`ext`, `fwd`, `Follows`, `seen`, `sigK`, `stepRise`, `IsKer`, `pr`, `hit`, `surg_lower`,
`lik_surg`, `hit_surg`, `class_bound`, `forced_all`, `depart_from`, `det_lower`,
`forces_reference`, `n4_seen`, `cap_partial_from`, `cap_partial`, `cap_family`, `cap_world`,
`cap_foresight`, `precedent_bound`, `precedent_bound_div`, and the namespace `Wit` with
`Wit.Partial`. Registry ids: `called-off-bet.price-weighted-unbiased`,
`design.inductor-usefulness-one-estimate`, `gate.no-coverage-surgery-bound`,
`gate.partial-coverage-bound`. Map nodes: those four with `.record`, `.bridge`, `.complete`,
`.improvable`, `.residual`, and the routes `.weighted-traders-in-class`, `.rate`,
`.transfers-from-draw`, `.menu-with-inadmissible-plans`, `.vanishing-exploration`,
`.causal-form`, `.classes-admitting-a-bound`, `.source-of-the-charge`,
`.precedent-under-exchangeability`. The decision anchor
`2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate`. Words: *the mixed
rule*, *choice distribution*, *exploration odds*, *weighted test traders*, *weighted realised
mass*, *surgery*, *completing observation*, *certified charge*, *cap*, *kind*, *precedent*,
*use*, *clean*. Labels: in `USEFULNESS.md`, §§4A to 4C, Lemma W, Lemma T, Theorem U1,
Propositions U1′ and V, (D), (G), (LB), (B2), (T1) to (T3); in `NOCOVERAGE.md`, Theorem N,
Proposition C, Theorem P, Proposition R, (X), (W); in `REPRESENTATION.md`, U6. Checks: `wb.mass`,
`wb.witness`, `wb.pooled`, `wb.label`, `wb.vanish`, `nc.surgery`, `nc.partial`, `nc.witness`,
`nc.precedent`, `nc.caps`.

## L7. Gates

Run locally with Python 3.13.

| gate | result |
|---|---|
| Lean build of `Workspace.Deference.Contrib.WeightedBet` and `Workspace.Deference.Contrib.NoCoverageGeneral` | built, no warning in either file; 130 and 91 axiom reports, all within the three |
| `python3 tests/audit_axioms.py` | `AXIOM AUDIT: 6262 results across 149 files, all within ['Classical.choice', 'Quot.sound', 'propext']` |
| `python3 tests/run.py` | `ALL GREEN (86 project(s))`, first run, on the tree as committed except this table, which was filled afterwards; the Lean build is skipped by that runner unless `WORKSPACE_LEAN=1` |
| `python3 run.py` in the round directory | `ALL PASS`, 78 checks |
| `python3 -m checkers.graph --root .` | `OK 2859 nodes, 2684 events, 2361 ranked units`; one standing warning, on decision anchors with no node pointing at them (320 of 433) |
| `python3 -m checkers.workspace_state --check` | valid: 7 projects, 237 modern claims, 141 rounds |
| `python3 site/build.py` | built, 4133 paths, 0 unresolved |

The CI checks on the pull request's head are reported in the follow-up's final message.

## L8. Outstanding maintainer actions

1. **Merge pull request #156 when it is wanted** (the dispatch reserves it):
   `gh pr merge 156 --squash`, carrying the Model attribution section into the squashed
   message. If another open pull request also files an item numbered 196, renumber one of them
   before merging the second.

---

# Seventh follow-up of 2026-12-07: the principal as a market reading his published prices, and the corrections from outside review 64

Dispatch: `PROMPT-followup-7.md` in this directory, verbatim as sent. The sections above are the
round as it stood before; where this section differs, this section governs.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), under the maintainer's standing authorisation; `PROMPT-followup-7.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic), one session, no subagent |
| date | 2026-12-07 |

**Verdict: T1-USEFULNESS-AND-P1-FOR-A-PRINCIPAL-WHO-IS-A-MARKET-PROVED-AGAINST-NON-EXPLOITATION-WITH-EXISTENCE-ON-PAPER-AND-NO-ONE-OFF-BOUND-WITHOUT-A-RESTRICTION**
(`CURRENT.md`). Closed, each a declaration of
`lean/Workspace/Deference/Contrib/TwoInductor.lean` registered `lean-proved`, reopening if the
`lean` job fails on it after a change of the pin in `lean/lakefile.toml`: `Quest.Hyp.P1`
(`design.principal-inductor-no-worse-than-published`), `Quest.Hyp.T2`
(`design.silence-necessity-quarter`), `Quest.Hyp.P4` (`design.publication-gain-quarter`).
Living note: `TWOINDUCTOR.md`. Open: the hypotheses on sequences of T2 and P4 derived for the
pair, the pair in Lean, a principal with a smaller class of traders, membership of the gated
traders (item 197); publication against a reference plan that does not disclose (items 188,
189). The ten results closed earlier are unchanged.

## M1. What was delivered

**E0.** `USEFULNESS.md` (530 lines), `EXISTENCE.md` §5 and `REVIEWS.md` corrected after outside
review 64. **A.** `TWOINDUCTOR.md` (305 lines). **B.** `TwoInductor.lean`: 88 declarations, each
within `[propext, Classical.choice, Quot.sound]` (10 with no axiom); no `sorry`, `axiom` or
`maxHeartbeats`. Three registry entries; item 197. **C.** The entry
`2026-12-07--principal-inductor-direct-stake-and-access` of `DECISIONS.md`; `REPRESENTATION.md`
§5 (T2, P1, P4) and §6 (step 6), `VERIFICATION.md`, `README.md`, `CURRENT.md`, `PROVENANCE.md`
and `run.py` (89 checks, 11 new) in the round directory; `state/rounds.json`; the root
provenance row and the row for the Lean file; item nodes 188, 189 and 197; twenty-three map
nodes and three bridge estimates; `ATTENTION.md`, the map's generated files, the state views
and the bound count of `wiki/Normativity.md` as regenerated; the pull request's title and
body.

## M2. E0, item by item

| | finding of review 64 | disposition |
|---|---|---|
| 1 | the gate constrains ordinary selections; a comparator is exploration-eligible | **applied**: `USEFULNESS.md` §3, *The gate binds every execution*; Theorem U; Proposition 2; the table's row on balance |
| 2 | `ρ_n` is the total non-ordinary share; the direction of the table's inequality | **applied**: the definition already said the first; the table's row said "at most the exploration share" and now says "at least" |
| 3 | forecasts used as weights are bounded | **applied**: §4, *The bounded forecast convention*: the clipped ratio of the representation's §1, `fc` in Lean |
| 4 | (PE) as a condition on the loss; the same message is not enough; menu approval is a matter of authority | **applied**: §1, (PE) and (PE⁺), the second used only where the coin is moved after her answer; §2 |
| 5 | N1 and N3 narrowed; "best act" with the maximum inside the limsup; the sharper bound | **applied** for the first three. The bound `(1 − p) ε̄ + p (1 − 1/m) c0` is **named as the reviewer's claim, unproved**: the present chain charges every exploration occasion the whole range and holds the odds-weighted family to the upper side only (§4B, *A sharper constant*) |
| 6 | the weighted traders named among the families assumed unexploited, membership argued or flagged; the continuous rule for a fixed always-admissible menu with `ε_k > 0` | **already answered** by the sixth follow-up (§4A, Lemma W and the mixed rule; §8); one paragraph added that lists the families in full (§4B, *The families assumed unexploited*) |
| 7 | `EXISTENCE.md`: a finite collection of fixed shifts; a new family or rule only after it is checked | **applied**: §5, the sentence before (R2) and (R3), and the paragraph after the family table |
| 8 | `REVIEWS.md`: a row and the findings mapped | **applied**: nineteen findings, three of them marked not taken or not proved |

Not taken from the reply: its inverse-probability-weighted benchmark for a vanishing exploration
share with a schedule `p_k ≍ k^{-1/2}` (a further target; §4C has another comparison); per-plan
calibration conditions for a communication other than the reference one (no theorem here uses
those forecasts).

## M3. Category II: what is proved

**The pair exists** *(paper: `TWOINDUCTOR.md`, Theorem C)*. With `Λ` the function of
`EXISTENCE.md`, Theorem E1′: for every system of generation rules of the pair and every
realisation of the outside inputs, the recursion on (day, step) defines exactly one run; his
stages `D^A` and her stages `D^H` are stage sequences; no trader of the class `𝒞` realised
along `(D^A, ℙ)` exploits `ℙ` relative to `D^A`, and none realised along `(D^H, ℍ)` exploits
`ℍ` relative to `D^H`. Her stages are the record she sees and the ledger: his price of the
episode's protected question, rounded down to a declared mesh, entered as threshold literals
one day after publication; her report enters his stages the same way. The proof is E1′ (a),
which holds for every stage sequence, applied twice. The delay makes each stage a function of
earlier days' prices, so each market is treated separately and no joint fixed point through a
threshold literal is needed. Both markets are built against the one class `𝒞`.

**P1** *(Lean: `Quest.Hyp.P1`)*. For questions `X : Quest` on her market `P` with process `DP`,
a published price `q : ℕ → ℚ` and a sample `s`: if `X.Hyp P DP` (her prices of the questions in
`[0, 1]`; every world consistent with stage `d (k + lag + 1)` pays `Z k` its recorded value;
consistency), `0 ≤ q k ≤ 1` where `s k`, `X.NoExploit q s P DP` (for both signs, every account
`j < lag + 1` and every rational `ε ∈ (0, 1/6]`, the trader staking `(q k − price)₊`, or the
negative of `(price − q k)₊`, on `Z k` at the episodes of `s` congruent to `j` does not exploit
`P`), and `cnt s n` diverges, then
`LimsupLE (savg s fun k => (p k − zr k)² − (q k − zr k)² + (q k − p k)²) 0`. Axioms:
`[propext, Classical.choice, Quot.sound]`. Corollaries: `Quest.Hyp.brier`, `accurate` (if the
average of `(q − zr)²` over `s` has limsup at most `0`, so has that of `(p − zr)²`), `near`,
`knows`. **The weighted lemma is not reused.** `weighted_unbiased` is about a called-off
contract with a forecast that is a clipped conditional ratio and a weight in `[0, 1]`; here the
forecast is her plain price and the stake is signed. Reused: `Acct`, `Acct.Hyp`,
`acct_sum_le_mass`, `SubLin` and `Acct.Hyp.not_exploits_of_flat`. Changed: the unit trade is
one stake on one sentence with a coefficient in `[-1, 1]`; no floor, no mesh.

**T2** *(Lean: `Quest.Hyp.T2` from her market; `Sample.*` for sequences)*. `Quest.Hyp.T2`: with
`sA` silent and `sR` publication episodes, if `X.Hyp P DP`, `q` in `[0, 1]` on `sR`,
`X.NoExploit (fun _ => 1/2) sA P DP`, `X.NoExploit q sR P DP`,
`LimsupLE (savg sA fun k => (p k − 1/2)(zr k − 1/2)) 0`,
`LimsupLE (savg sR fun k => (q k − zr k)²) 0` and both counts diverge, then each of
`savg sA (L − 1/4)`, `savg sA (1/4 − L)`, `savg sA ((p − 1/2)²)`, `savg sR L`,
`savg sA L − savg sR L − 1/4` and `1/4 − (savg sA L − savg sR L)` has limsup at most `0`,
`L = (p − zr)²`. For sequences: `Sample.proposes` (a rule choosing the larger of two estimates
proposes silence from the episode on at which the estimate of silence is the larger);
`Sample.worsening_ge`, `worsening_le` (forecasts calibrated on both samples and balanced have
average difference tending to `1/4` on the silent sample; the lower bound from the upper sides
of (L2) and (L3) alone); `Sample.charge_ge`, `Sample.excluded` (the charge's average is at
least `1/4` in the limit, and a charge at most `1` is then not `≤ 0` at every silent episode
from any point on); `Sample.no_gain_silent`, `no_gain_pub` (a stake of absolute value at most
`1` has average gain with limsup at most `0` on each sample, on the silent one given
pseudorandomness for that stake). All within the three axioms. The market-level statement, for
a coin entered in his stage before hers, is on paper (`TWOINDUCTOR.md` §3).

**P4** *(Lean: `Quest.Hyp.P4`)*. Under T2's hypotheses for publication episodes `sK` and silent
episodes `sQ`: `savg sK L` has limsup at most `0`, and `savg sQ L − savg sK L` tends to `1/4`
(both `LimsupLE` directions). Three conjuncts of `T2` with the samples renamed. Within the
three axioms.

**Witnesses.** `PWit`: episodes in threes (he publishes, he is silent, neither); the question of
episode `k` is true exactly when `k` is even; he publishes the value; her market prices a
silent question at `1/2` and every other at its value, except on day `0`, where it prices `Z 0`
at `0` against a value and a published price of `1` (`PWit.early_wrong`). `PWit.p1`, `PWit.t2`,
`PWit.p4` are the three conclusions on it; `PWit.charge` is the exclusion for the forecasts
`1/4` and `0`.

## M4. Deviations from the dispatch, and corrections to it

1. **The gated trader is a direct stake, and the weighted lemma is not reused** (M3). The
   dispatch asks to reuse it "if it fits": it does not.
2. **One class of traders.** Theorem C gives both markets against the same class; "she is an
   inductor of a weaker class" is not constructed. Where T2 needs him to know what she does
   not, the difference is access to an entry. A smaller class for her needs E1′ for that class.
3. **"The rule that maximises his estimate proposes silence" is an implication from a
   hypothesis on his estimates** (`Sample.proposes`). Calibration does not give it: his
   estimate of the reference plan's score is never tested when he always proposes silence.
4. **"Her average squared error is `0` on reference stretches" takes his accuracy as a
   hypothesis** on the published prices; `Quest.Hyp.knows` derives it for a market that has the
   answer in its own stage and is unexploited by the same gated traders.
5. **Pseudorandomness is one inequality** for the stake `p − 1/2`, and for the stake in
   question in `Sample.no_gain_silent`; "her gated traders on any feature of her own prices
   gain nothing" is not a single hypothesis of any declaration.
6. **"Her own traders gain nothing"** is, for sequences, an average gain with limsup at most
   `0` for a stake of absolute value at most one; at the level of markets it is the hypothesis
   that no trader of her class exploits her market.
7. **The charge has `liminf ≥ 1/4`**; the forecast worsening tends to `1/4`.
8. **What he publishes is his price rounded down to a mesh**, entered as threshold literals;
   both directions of the coupling are delayed, where one would make the recursion well
   founded.
9. **The witness's market is unexploited by her gated traders because their stake is zero from
   day `1`**, and its questions are periodic: it shows joint satisfiability only.
10. **Three registry entries**, `P4` apart from `T2` though it is three of its conjuncts.
    **Item 197 is filed** (no item held the category-II targets): the pair, P1, T2, P4 and the
    derivation of the hypotheses on sequences. Its render in `ATTENTION.md` is in commit C.
11. **A decision entry** records the design (the direct stake, access, the two delays, the
    evaluation, the form of pseudorandomness), agent-decided and reversible.
12. **In commit E0, `EXISTENCE.md` and `REPRESENTATION.md` name `TWOINDUCTOR.md`**, which
    commit A adds.
13. **The pull request's body described it as of the fifth follow-up**; it now covers the
    sixth and the seventh as well.
14. **`wiki/Normativity.md`**: one bound count, 123 to 126.
15. *Corrections to the dispatch.* (a) §2 B.1: "this is the weighted lemma of `WeightedBet.lean`
    on her market if its weight may be a feature of her day's price with a recorded constant":
    the weight may be such a feature, and the lemma still does not apply, its forecast being a
    conditional ratio. (b) The round directory's `PROVENANCE.md` had no rows for
    `intake/reviews/BRIEF-64.md` and `REPLY-64.md`; added. (c) §2 E0.2 asks for "the direction
    of the table's inequality for `ρ̄`": the definition was already right and only the table
    was wrong.

## M5. What this does not establish

- **The coupled pair in Lean, or Theorem C read by anyone outside.** No declaration mentions a
  second market.
- **That the gated traders are in the class** of `EXISTENCE.md`: argued in a sentence.
- **Pseudorandomness, his accuracy, calibration and balance for the pair:** hypotheses on
  sequences; the paper argument for a coin he sees first is in outline and unread outside.
- **That an unconstrained maximiser proposes silence.**
- **A principal weaker than him by class;** which questions are not functions of his published
  prices; anything on a question that does not resolve.
- **Anything about her values, or that she trusts him** beyond P1's inequality; a rate; a
  statement at one episode.
- **P2 and P3**: publication against a reference plan that does not disclose.
- **The sharper usefulness constant** of review 64, and its vanishing-exploration benchmark.
- **That anyone outside has read `TWOINDUCTOR.md`** or the corrected `USEFULNESS.md`.
- **What the trust-between-inductors notes say**, beyond `READING.md` §6: they were not read
  again.
- **The bridges.** Estimated in the map at `[0.75, 0.93]` for P1, `[0.5, 0.82]` for the
  necessity example and `[0.6, 0.88]` for her gain, with reasons.

## M6. New names introduced

All provisional. Lean, in `TwoInductor.lean`: `sq_identity`, `stake_ge`, `stake_sq`,
`sum_residue`, `limsupLE_of_eventually`, `limsupLE_of_nonpos`, `savg_zero_on`,
`savg_abs_of_sq`; the namespace `Sample` with `loss_silent_le`, `loss_silent_ge`, `unsure`,
`gap_le`, `gap_ge`, `proposes`, `worsening_ge`, `worsening_le`, `charge_ge`, `excluded`,
`no_gain_silent`, `no_gain_pub`; `Quest` with `sacct`, `p`, `zr`, `Hyp`, `coef`, `NoExploit`,
`Hyp.sacctHyp`, `Hyp.stake_sum_le`, `Hyp.not_exploits_of_flat`, `Hyp.gain_subLin`, `Hyp.P1`,
`Hyp.brier`, `Hyp.accurate`, `Hyp.near`, `Hyp.knows`, `Hyp.T2`, `Hyp.P4` and the lemmas beside
them; the namespace `PWit`. Registry ids: `design.principal-inductor-no-worse-than-published`,
`design.silence-necessity-quarter`, `design.publication-gain-quarter`. Map nodes: those three
with `.record`, `.bridge`, `.complete`, `.improvable`, `.residual`, and the routes
`.gated-traders-in-class`, `.pair-existence-checked`, `.pseudorandom-for-the-pair`,
`.maximiser-proposes-silence`, `.against-a-silent-reference`; `item-197`. The decision anchor
`2026-12-07--principal-inductor-direct-stake-and-access`. Words: *ledger* (as defined in
`TWOINDUCTOR.md` §1), *published price*, *reading day*, *gated trader*, *staking account*,
*silent sample*, *publication sample*, *exploration-eligible*. Labels: in `TWOINDUCTOR.md`,
Theorem C, Theorems P1, T2 and P4, (K), (H½), (Hq), (PR), (G), (L); in `USEFULNESS.md`, (PE⁺).
Checks: `ti.identity`, `ti.stakes`, `ti.witness`, `ti.decomp`, `ti.pseudorandom`, `ti.charge`,
`ti.abs`.

## M7. Gates

Run locally with Python 3.13.

| gate | result |
|---|---|
| Lean build of `Workspace.Deference.Contrib.TwoInductor` | built, no warning in the file; 88 axiom reports, all within the three |
| `python3 tests/audit_axioms.py` | `AXIOM AUDIT: 6350 results across 150 files, all within ['Classical.choice', 'Quot.sound', 'propext']`, on the tree of commit B, after which no Lean file changed |
| `python3 tests/run.py` | `ALL GREEN (86 project(s))`, first run, on the tree as committed except this table, which was filled afterwards; the Lean build is skipped by that runner unless `WORKSPACE_LEAN=1` |
| `python3 run.py` in the round directory | `ALL PASS`, 89 checks |
| `python3 -m checkers.graph --root .` | `OK 2883 nodes, 2687 events, 2401 ranked units`; one standing warning, on decision anchors with no node pointing at them (320 of 434) |
| `python3 -m checkers.workspace_state --check` | valid: 7 projects, 240 modern claims, 141 rounds |
| `python3 site/build.py` | built, 4162 paths, 0 unresolved |

The CI checks on the pull request's head are reported in the follow-up's final message.

## M8. Outstanding maintainer actions

1. **Merge pull request #156 when it is wanted** (the dispatch reserves it):
   `gh pr merge 156 --squash`, carrying the Model attribution section into the squashed
   message. If another open pull request also files an item numbered 196 or 197, renumber one
   of them before merging the second.

---

# Eighth follow-up of 2026-12-07: the corrections from outside review 65, and the assembled statement

Dispatch: `PROMPT-followup-8.md` in this directory, verbatim as sent. The sections above are the
round as it stood before; where this section differs, this section governs.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), under the maintainer's standing authorisation; `PROMPT-followup-8.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic), one session, no subagent |
| date | 2026-12-07 |

**Verdict: T1-USEFULNESS-AND-P1-FOR-A-PRINCIPAL-WHO-IS-A-MARKET-PROVED-AGAINST-NON-EXPLOITATION-WITH-EXISTENCE-ON-PAPER-AND-NO-ONE-OFF-BOUND-WITHOUT-A-RESTRICTION**
(`CURRENT.md`), unchanged in what is closed: the fourteen registered declarations, each
reopening if the `lean` job fails on it after a change of the pin in `lean/lakefile.toml`.
Living notes: `RESULT.md`; `USEFULNESS.md` and `NOCOVERAGE.md` as corrected after outside
review 65. Open: as before, with item 196's question restated: a question of minimality for
the one-off certificates once the admissible certificates are fixed, and the two certificates
with certification error in Lean. No Lean file and no statement of record is changed.

## N1. What was delivered

**E0** (`fb070af8`). `USEFULNESS.md` (606 lines) and `NOCOVERAGE.md` (367 lines) corrected;
`REVIEWS.md` with the row for review 65 and twenty-seven findings mapped; the sentences that
repeated a corrected one in `REPRESENTATION.md` §5, `VERIFICATION.md`, `README.md`, the notes
of three registry entries and the text of item 196; rows in the round's `PROVENANCE.md` for the
review's brief, reply and corrections; seven exact checks in `run.py` (96). **A** (`d00b95ec`).
`RESULT.md`, 475 lines. **B** (`d9b51099`). The pointer at the head of `REPRESENTATION.md`;
`README.md`, `CURRENT.md`, `VERIFICATION.md`, both `PROVENANCE.md`; `state/rounds.json`; items
187, 196 and 197 name `RESULT.md` in their context; `ATTENTION.md`, `graph/versions.json` and
the state views as regenerated; the pull request's title and body rewritten from `RESULT.md`
§1 and §4. **C.** This section.

## N2. E0, item by item

Numbers are those of `intake/REVIEW65-corrections.md`. All applied; where the reply and the
corrections file differ, the reply was followed.

| | correction | where |
|---|---|---|
| U1 | Lemma W's conclusions by side | `USEFULNESS.md` §4A, Lemma W |
| U2 | `c0 > 0` and the bounds on `S_k`, `g_k(y)` in Theorem U1's statement; the bound `(1 − p) ε̄ + p c0` | §4B, Theorem U1; *The sharper bound*: **proved on paper** from the reply's decomposition, under `ρ_n → p`; in no Lean declaration. Review 64's smaller constant stays the reviewer's claim, unproved |
| U3 | Lemma T's third application with `𝒢_k = ℋ_k` and the tower property | §4B, Lemma T (an increasing filtration and a fixed lag stated) and (T3) |
| U4 | the label construction stated exactly; the lag covers settlement and the label draw; equality of conditional means | §4B, (G), (LB) and *The label assigned after the score* |
| U5 | probability qualifiers | §4B, Theorem U1, *For the run*, with the events `G_rec` and `G_market`; the paragraph after the proof; §4, first row of the table; §4A, membership of the weighted traders as a hypothesis |
| U6 | the comparison is with proposing `x` on sampled actual histories | §4B, Theorem U1, *In words*; §8 |
| U7 | the deterministic examples kept as illustrations; random constructions added | §4B, *(LB) is needed for this form*; §4C, *The difference of running averages fails* |
| U8 | Proposition U1′'s first sentence | §4B |
| U9 | Proposition V's full statement | §4C |
| U10 | the odds as one expression for any finite menu | §4A |
| N1 | §3's claim about a difference of probabilities | `NOCOVERAGE.md` §3: replaced; *What the argument does not bound* gives the difference as the probability of reaching the surgery without the event |
| N2 | "closed under no surgery" | §2, *The restriction shown necessary* |
| N3 | what a market can provide; the quantifier order; the reference plan as a safe fallback | §3; §2, *The reference plan must be made a safe fallback* |
| N4 | three requirements of the causal realisation; timing; the factor `2^{-c}` | §2, *What the causal reading needs*; *"Agrees on everything revealed"*; N4 (as proved) |
| N5 | the information interface, named as where an embeddedness assumption enters | §1, *Between them*; §7 |
| N6 | randomised protocols | §2, *Randomised rules*, *Deterministic rules* |
| N7 | Proposition C | §2: the start has not completed the event; `1 − e^{−H} ≤ 1 − ∏(1 − s_i) ≤ H` |
| N8 | foresight | §4 (a), *Verdict* |
| N9 | Theorem P | §4 (b): finite integrable potentials, non-negative charges, an expected budget; *Still assumed* (3) to (5) rewritten |
| N10 | precedent | §4 (c): (X) as a model assumption covering positions and selection; *The bound is ex ante*; the potential that represents it |
| N11 | (W) is not weakest; the second certificate | §5, retitled *Two sufficient certificates with certification error*: (W), (EU), their proofs, *No weakest assumption is established* |
| N12 | embeddedness reduced, not eliminated | §5, last paragraph |

Registry notes corrected (no statement of record changes): `gate.partial-coverage-bound`,
`gate.no-coverage-surgery-bound`, `design.inductor-usefulness-one-estimate`. Item node: 196.

## N3. Where two documents of the round disagreed, and what was done

1. **Labels.** `REPRESENTATION.md` §5 numbers the usefulness results U1 to U6, where U1 is zero
   charge by construction; `USEFULNESS.md` calls Theorem U1 what the representation calls U6,
   and uses (T1), (T2), (T3) for the applications of its Lemma T beside the theorems T1 and T2.
   `RESULT.md` names each result in words and cites declarations; neither document is renamed.
2. **Symbols.** `Λ` is the market function in `EXISTENCE.md` and the budget elsewhere; `δ` the
   lower range of her evaluation, the coverage error of T3′ and the error of (W); `θ` a learner
   allowance in the statement and the exploration odds in `USEFULNESS.md`; `ρ` a share there
   and a kernel in `NOCOVERAGE.md`. `RESULT.md` keeps `Λ` for the budget, `δ` for the range,
   writes `χ` for a probability of certification error and names the rest in words.
3. **The exploration atom.** `REPRESENTATION.md` §1 defines `Expl_k` as a recorded fact of the
   episode; under the mixed rule of `USEFULNESS.md` §4A the record need not say which episodes
   were explorations, and after E0 the label is drawn after the score. `RESULT.md` §2 states
   the two exploration devices apart; the representation's sentence holds of the rule with two
   estimates and is left.
4. **The mixed rule's draw.** §4A draws "exploration or not" first and then the plan; (LB)'s
   construction draws the plan from the mixture and the label afterwards. They have one joint
   law; E0's paragraph *The label assigned after the score* says so.
5. **"Observed when it occurs."** `NOCOVERAGE.md` §1 put the literal on the day of the event,
   §2 on the day after the execution. E0: the event occurs on the day after the execution.
6. **Item 196's open question.** `CURRENT.md`, `VERIFICATION.md`, item 196 and the
   representation asked "whether an assumption weaker than a certified charge suffices" while
   `NOCOVERAGE.md` §5 now says a question of minimality must first fix the admissible
   certificates. All four now say the second.
7. **A count.** The pull request's body said "thirteen entries" and listed fourteen. Fourteen.

## N4. Deviations from the dispatch, and corrections to it

1. **Not every document was read in full.** Read in full: `USEFULNESS.md`, `NOCOVERAGE.md`,
   `REPRESENTATION.md`, `TWOINDUCTOR.md`, `ONEOFF.md`, `REVIEWS.md`, `CURRENT.md`, `README.md`,
   `VERIFICATION.md`, `REPLY-65.md`, the corrections file, the statement's §§1 to 14 except §7.6.
   Read in part: `EXISTENCE.md` (§§1, 2, 5 to its Proposition 4, 6 to 9; not the proofs of §3
   and §4), `BALANCE.md` (§§1, 2), `READING.md` (§10 only), `BRIEF-65.md` (its head). Of the
   Lean files, the statements were taken from `VERIFICATION.md` and the registry notes, and
   `cap`, `Explorer.family`, `class_bound` and `forced_all` were read at their declarations.
   `RESULT.md` states nothing from the unread parts beyond their theorem statements.
2. **E0 edits `REPRESENTATION.md` §5, `VERIFICATION.md` and `README.md`**, which the dispatch
   does not name: each repeated a corrected sentence.
3. **Seven checks were added to `run.py`**, unasked: the identities and expectations the
   corrections use.
4. **The random construction for (LB) is stated for two plans**, where the odds are `p` and
   `z`'s constant score has to be `p` for the two forecasts to be equal and calibrated. The
   corrections file's expression in `m` is given with it.
5. **`Σ p_k² = o(P_n)`** is listed by the corrections as a hypothesis of Proposition V; it
   follows from `p_k → 0` and `P_n → ∞` and is stated so.
6. **`RESULT.md` has a table §4.6** giving the status of every result, which §2 A does not
   list and §4 of the dispatch asks to see. It gives the status *Lean, at sequence level* to T1
   and to the usefulness theorems as well as to T2 and P4: in each the Lean declaration takes
   as hypotheses properties of sequences that the documents prove on paper. It includes the
   rule with two estimates in a sentence and a row, the ask-first family's declaration being
   for that rule, and the bound with coverage (`cap_thr`) beside the bound from a charge.
7. **Of the two forms of certification error, neither is a registered statement.** The first
   is `CertifiedGate.cap` only in a finite form with soundness at every visited record; the
   second is on paper. `RESULT.md` gives both the status *on paper*.
8. *Corrections to the dispatch.* (a) §2 C lists four agent-decided choices by anchor; there
   are three anchors, the mixed rule and the charge-certificate form sharing one. (b) The
   corrections file names the brief `BRIEF65.md`; it is `intake/reviews/BRIEF-65.md`. (c) The
   round's `PROVENANCE.md` had no rows for the review's files; added. (d) The pull request's
   body has no section headed "Context". (e) Correction U7's `p_k = 2^{1−j}` on block `D_j`
   needs `j ≥ 2`, as the reply has it. (f) In commit E0, `REVIEWS.md` names `RESULT.md` §7,
   which commit A adds.

## N5. What this does not establish

- **That anyone outside has read** `RESULT.md`, or `USEFULNESS.md` and `NOCOVERAGE.md` as
  corrected. Review 65 read the earlier texts; its corrections were applied by the executor
  and checked by nobody.
- **The statuses of `RESULT.md` §4** are the executor's classification of what the other
  documents and the registers say. Nothing checks that a statement in words is the declaration
  cited for it.
- **The bound `(1 − p) ε̄ + p c0`, the label construction, the certificate by expected
  undercharging, the expected-budget form of Theorem P and the potential that represents the
  precedent bound:** on paper, a few lines each. `run.py` checks the identities and
  expectations they use, not the proofs.
- **The two random constructions:** their almost-sure limits are argued by a strong law in a
  sentence. That a market unexploited by the weighted traders produces the forecasts of the
  first is not shown.
- **The causal reading of the negative result:** of its three requirements only logical
  admissibility is argued. The information interface is an assumption.
- **A weakest sufficient assumption for the one-off bound**, or necessity beyond the
  surgery-closed and cap-defined classes.
- **That the weighted test traders are in the class of the existence theorem.** After E0 it is
  a hypothesis wherever a statement is said to hold of the run.
- Everything listed in M5, K5, L5 and `RESULT.md` §7.

## N6. New names introduced

All provisional. Labels: (EU), the certificate by expected undercharging (`NOCOVERAGE.md` §5);
the events `G_market` (`USEFULNESS.md` §4B). Words: *information interface*; *logical
admissibility*, *causal admissibility*, *semantic fidelity* (of the surgery), from the reply;
the status *Lean, at sequence level* (`RESULT.md` §4). Document: `RESULT.md`, with its section
numbers. Checks: `r65.odds`, `r65.sharper`, `r65.label`, `r65.vanish`, `r65.undercharge`,
`r65.exante`, `r65.difference`. No Lean name, no registry id, no item, no decision anchor.

## N7. Gates

Run locally with Python 3.13.

| gate | result |
|---|---|
| `python3 tests/audit_axioms.py` | `AXIOM AUDIT: 6350 results across 150 files, all within ['Classical.choice', 'Quot.sound', 'propext']`, on the tree of commit B |
| `python3 tests/run.py` | `ALL GREEN (86 project(s))`, first run, on the tree as committed except this table, which was filled afterwards; the Lean build is skipped by that runner unless `WORKSPACE_LEAN=1` |
| `python3 run.py` in the round directory | `ALL PASS`, 96 checks |
| `python3 -m checkers.graph --root .` | `OK 2883 nodes, 2687 events, 2401 ranked units`; one standing warning, on decision anchors with no node pointing at them (320 of 434) |
| `python3 -m checkers.workspace_state --check` | valid: 7 projects, 240 modern claims, 141 rounds |
| `python3 site/build.py` | built, 4162 paths, 0 unresolved |

The Lean build was not rerun: no Lean file is changed in this follow-up. The CI checks on the
pull request's head are reported in the follow-up's final message.

## N8. Outstanding maintainer actions

For the whole pull request.

1. **Merge pull request #156 when it is wanted** (every dispatch reserves it):
   `gh pr merge 156 --squash`, carrying the Model attribution section into the squashed
   message. If another open pull request also files an item numbered 196 or 197, renumber one
   of them before merging the second.
2. **Review `2026-12-07--usefulness-plans-as-communication-and-act`** (agent-decided,
   reversible): a plan is a communication and an act, his forecast of a judgment read before
   execution is by communication, and he explores his own admissible plans with two estimates
   and a test. Let it stand, or re-rule in `DECISIONS.md` naming the anchor.
3. **Review `2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate`, points 1
   and 2** (agent-decided, reversible): one estimate per plan under the mixed rule, with the
   exploration label assigned after the score. Let it stand, or re-rule naming the anchor.
4. **Review the same anchor, points 3 and 4** (agent-decided, reversible): a certified charge
   on his acts, and precedent under exchangeability, as the forms of the positive one-off
   result with no coverage assumption. Review 65 narrowed the prose around them
   (`NOCOVERAGE.md` §§4 and 5); the entry's own wording is as written on its date. Let it
   stand, or re-rule naming the anchor.
5. **Review `2026-12-07--principal-inductor-direct-stake-and-access`** (agent-decided,
   reversible): for the principal as a market, her traders stake directly on the question, the
   two markets differ by access and not by class, and both directions of the coupling are
   delayed a day. Let it stand, or re-rule naming the anchor.

No other agent-decided entry of this pull request exists; the two entries of 2026-12-06 state
the maintainer's rulings. Nothing is queued in `DECISIONS.md`, *Awaiting the author*.

---

# Ninth follow-up of 2026-12-07: the two-inductor note and the assembled statement corrected after outside reviews 66 and 67

Dispatch: `PROMPT-followup-9.md` in this directory, verbatim as sent. The sections above are the
round as it stood before; where this section differs, this section governs.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), under the maintainer's standing authorisation; `PROMPT-followup-9.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic), one session, no subagent |
| date | 2026-12-07 |

**Verdict: T1-USEFULNESS-AND-P1-FOR-A-PRINCIPAL-WHO-IS-A-MARKET-PROVED-AGAINST-NON-EXPLOITATION-WITH-EXISTENCE-ON-PAPER-AND-NO-ONE-OFF-BOUND-WITHOUT-A-RESTRICTION**
(`CURRENT.md`), unchanged in what is closed: the fourteen registered declarations, each
reopening if the `lean` job fails on it after a change of the pin in `lean/lakefile.toml`. The
verdict's prose now says what the ceiling is: conditional guarantees of different forms for
three protocols whose composition is not claimed, and conditional results for a principal who
is a market; not one instantiated design theorem. Living notes: `RESULT.md`, rewritten;
`TWOINDUCTOR.md`, corrected. Open, new: one adviser running the three protocols together
(item 198); that forecasts by communication remain forecasts of the testing events the
calibration argument needs (item 199). No statement of record and no Lean statement or proof
is changed.

## O1. What was delivered

**A** (`9642aa6a`). `TWOINDUCTOR.md` corrected by the eleven items of
`intake/REVIEW66-corrections.md`; docstring wording in `TwoInductor.lean` (O4, item 4).
**B** (`7582abce`). `RESULT.md` rewritten: 638 lines; three protocols stated as three; the gap
to the corrigibility framework in §1 and §7; every hypothesis stated in §3; forty-four
individual claims each with one status (§4.6); fifteen dependency rows (§5); the reply's nine
obligations (§6) and its additions (§7). **C** (`b9555425`). The corrected sentences carried
into `REPRESENTATION.md` §§2, 4 and 5, `USEFULNESS.md`, `NOCOVERAGE.md`, `ONEOFF.md` and
`VERIFICATION.md`; the notes of four registry entries; the Item text of items 189, 196 and 197.
**D** (`fdfc12c5`). `REVIEWS.md` with rows, summaries and finding tables for reviews 66 and 67;
items 198 and 199 filed through their nodes under `design.protected-judgments-in-fact`; one
entry in `DECISIONS.md`, *Awaiting the author*; `CURRENT.md`, `README.md`, `VERIFICATION.md`,
the three `PROVENANCE.md` files, `state/rounds.json`; seven exact checks in `run.py` (103);
the pull request's title and body rewritten from `RESULT.md` §§1, 2 and 4.6 with the
template's sections kept. **E.** This section.

## O2. Review 66, item by item

Numbers are those of `intake/REVIEW66-corrections.md`. "T" is `TWOINDUCTOR.md`.

| | correction | verdict | where |
|---|---|---|---|
| 1 | Theorem C with admissibility of the generated stages as a hypothesis; what it does not show; two kinds of self-reference; independence of ledger atoms | applied, with one difference (O4, item 2) | T §1 *Admissible generation*, Theorem C, the two paragraphs after its proof, *Consistency of the ledger and report atoms* |
| 2 | what her class must contain; membership a separate lemma; "nothing is assumed of him" narrowed; reception; the weighted extension noted as unproved | applied | T §2 |
| 3 | (K) does not follow under downward rounding; the mesh condition; selection after his price; the known-answer argument | applied | T §3 (K); `r66.rounding` |
| 4 | (G) gives silence only for two plans; item 5 an aggregate obstruction; how execution inherits the constraint | applied | T §3 items 4, 5; *How a constraint on proposals reaches what is executed*; `r66.aggregate` |
| 5 | the forecast conditions displayed with their orientations; charge control of sampled worsening as category I | applied | T §3 (L); `RESULT.md` §4.1; `r66.orientation`, `r66.charge-control` |
| 6 | (PR) as report-orthogonality; the information condition on silent occasions; leakage through silence; recognisability of the silent sample | applied; the label (PR) is kept with the new name | T §3 (PR), (H½), *What the two sides of the example are* |
| 7 | item 6 an average-gain statement | applied | T §3 item 6 |
| 8 | P4 an observed comparison; the evaluation gap tends to 1 | applied | T §3 item 2, §4 |
| 9 | self-reference | applied | T §5; §3 *The domain* |
| 10 | scope | applied; the single market-level specification is stated as owed, not written (item 197) | T §3, §1, §6 |
| 11 | the central claim | applied | T head |

## O3. Review 67, item by item

Numbers are those of `intake/REVIEW67-corrections.md`. Sections are `RESULT.md`'s.

| | correction | verdict | where |
|---|---|---|---|
| A1 | the built-in rule and T1 | applied | §2, §3, §4.1; `r67.authority` |
| A2 | the lemma's hypotheses and "In words" | applied; the conditions are those of the Lean structures `Bet.Hyp` and `TBet.Hyp`, read at their declarations | §3, §4.1 |
| A3 | E1′: admissible sequences, causal rules, the prefix, the heading | applied, with one difference (O4, item 2) | §3, §4.2 |
| A4 | Theorem B's quantifiers | applied | §4.2 |
| A5 | "Together" | applied | §4.2 |
| A6 | Theorem P | applied | §3, §4.3 |
| A7 | certification error | applied | §4.3 |
| A8 | Theorem N | applied | §4.3 |
| A9 | being a market | applied | §2, §4.3 |
| A10 | Lemma W's normalisation | applied | §4.4 |
| A11 | U1 | applied | §3, §4.4 |
| A12 | the ask-first family | applied; the compatibility obligation is stated as open and filed (item 199) | §3, §4.4 |
| A13 | the untried communication | applied | §4.4 |
| A14 | P1 | applied | §4.5 |
| A15 | T2 and P4 | applied | §4.5; `r67.stake` |
| B1 | three protocols; the general condition; an item | applied; item 198 | §2, §7 |
| B2 | the gap to the framework | applied; queued | §1, §7; `DECISIONS.md` |
| B3 | headline and ceiling | applied, in the reply's words | §1 |
| B4 | the §2 table | applied, every replacement | §2 |
| B5 | one status per claim; the dependency rows; "the reader-facing statement" | applied | §4.6, §5, *Standing* |
| B6 | §6 and §7 | applied; §6's items are shortened by a few words each and keep their content | §6, §7 |
| B7 | notation | applied | §2, §3 |
| — | the reply's editorial advice (less provenance in the body, one compact overview) | taken in part: review history moved from the status lines to §4.6; no overview section added | §4 |

## O4. Deviations from the dispatch, and corrections to it

1. **`RESULT.md` meets the cap of 640 lines at a wider wrap.** Its prose is wrapped at 104
   columns, where the text it replaces was wrapped at 96; at 96 the same text is 665 lines. To
   come under the cap as far as content allowed: the review history is in §4.6 and no longer in
   each status line; §8 is a paragraph that points at `README.md` where the eighth follow-up had
   a table; Proposition U1′ is a row of §4.6 and not a sentence of §4.4. Nothing a correction
   asks for was cut.
2. **One correction is not taken as worded** (review 67, A3; review 66, item 1). The reply asks
   that E1′ be stated along every *admissible* stage sequence and that Theorem C take
   admissibility as a hypothesis. E1′ (a) is proved along every nested stage sequence
   (`EXISTENCE.md` §2) and holds emptily where a stage is inconsistent, and (b) and Theorem C
   inherit that. Both statements keep the quantifier that is proved, define admissibility, say
   that the conclusions have content and are used only along admissible records, and name
   preservation of admissibility by the generation rules as a hypothesis on the environment.
   `REVIEWS.md` records it.
3. **New sentences of mathematics, each from a reply and on paper.** The dispatch says no new
   theorem and no new claim; the corrections require these, and each is marked as the review's
   and as in no declaration: charge control of sampled worsening (`RESULT.md` §4.1; three lines
   from an identity; `r66.charge-control`); the known-answer argument for (K), two sentences
   (`TWOINDUCTOR.md` §3); that a lower density of at least a quarter of silent episodes have
   positive charge, and that her evaluation's average tends to 0 on the publication sample
   (arithmetic); the fixed tolerance `(1 + δ + ε̄)/λ` under a lower bound on his reference
   estimate, stated as an example of what is *not* assumed. The weighted extension of P1 is
   recorded as the review's remark and not written out.
4. **Docstrings edited in `TwoInductor.lean`**, wording only, each because it said more than
   its statement: the module header (the summary of the `Sample` statements; "pseudorandomness
   hypothesis"); `Sample.loss_silent_ge` ("pseudorandomness"); `Sample.proposes` ("the
   unconstrained maximiser" for a two-plan implication); `Sample.worsening_ge` and
   `Sample.worsening_le` ("the upper sides", "the lower sides"); `Sample.excluded` ("the
   constraint at tolerance zero excludes silence"); `Sample.no_gain_silent` and
   `Sample.no_gain_pub` ("her traders gain nothing"); `Quest.Hyp.T2` ("pseudorandom",
   "accurate"); `Quest.Hyp.P4` ("she gains"); `PWit.pr` ("pseudorandom"). The dispatch names
   `Sample.excluded` only. The file was rebuilt: `Build completed successfully`.
5. **The label (PR) is kept**, with the name "the report-orthogonality condition used here":
   the settled entry `2026-12-07--principal-inductor-direct-stake-and-access` and the Lean
   hypothesis names refer to it.
6. **Two items are filed, not one.** Item 189 holds usefulness of a communication other than
   the reference plan's and says nothing of whether forecasts by communication are forecasts of
   the events the test traders test; item 199 holds that.
7. **An entry is added to `DECISIONS.md`, *Awaiting the author***, for the gap to the framework,
   which the dispatch lists among the outstanding actions: one of its candidates reverses a
   maintainer's ruling.
8. **Seven checks were added to `run.py`**, unasked: the reviewers' counterexamples and the
   identity behind charge control.
9. **Not every document was read in full.** Read in full: both replies, both corrections
   files, `TWOINDUCTOR.md`, `RESULT.md`, `NOCOVERAGE.md`, `CURRENT.md`, `README.md`, the round's
   `PROVENANCE.md`, `PROMPT-followup-8.md`, the eighth follow-up's section of this report.
   Read in part: `USEFULNESS.md` (§§1 to 3, 4A to 9; not Theorem U's proof and Proposition 2),
   `EXISTENCE.md` (§§1, 2, 5 to its Proposition 4, 6 to 9), `BALANCE.md` (its head, §§1, 2),
   `ONEOFF.md` (§1), `REPRESENTATION.md` (§5 from N4 on, and the lines that repeat a corrected
   phrase), `VERIFICATION.md` (its head and the sections on `TwoInductor.lean`), `REVIEWS.md`
   (its head and review 61's table), the two briefs (their heads). Not reread: the dispatches
   before the eighth and the earlier sections of this report. Lean declarations read at their
   declarations: all of `Sample`, `Quest`, `Quest.Hyp` and its theorems; `Bet.Hyp`,
   `Bet.unbiased`; `TBet.Hyp`, `menu_unbiased`, `Learner`, `Learner.T1`; `Explore.B1A`, `B2`,
   `Balance`; `surg_lower`, `class_bound`, `forced_all`, `forces_reference`,
   `cap_partial_from`, `cap_family`; `cap`, `cap_thr`; `weighted_unbiased`,
   `weighted_per_episode`, `MixedExplorer` and its `useful`; `Explorer.useful`,
   `Explorer.family`, `ByCom.admissible_of_com`, `Limit.never_tried`. The statements only; no
   proof was reread.
10. **Where the dispatch limits a correction to notes, older wording stays in what is not a
    note.** The `short_name` fields of `design.silence-necessity-quarter` ("pseudorandom"),
    `design.publication-gain-quarter` ("her gain") and
    `design.inductor-usefulness-one-estimate` ("always proceeds"), the Statements of their map
    nodes, the node id `design.silence-necessity-quarter.pseudorandom-for-the-pair`, the title
    of item 197 ("the necessity of the constraint") and its deliverable field are unchanged.
11. *Corrections to the dispatch and to the corrections files.* (a) The reply to review 67
    reads T1 (c) as needing `w_i ≥ 0`; the Lean structure has `w_i > 0`, and `RESULT.md` says
    so. (b) The reply lists "the reference plan respects her authority" with T1's hypotheses;
    `Learner` has no such field and T1 (a) does not use it; `RESULT.md` §3 says where it is
    used. (c) The reply's objection to Theorem B was to the assembled statement's paraphrase;
    `BALANCE.md` already stated it for each fixed sequence. (d) The repeated "the the proof
    assistant" the reply mentions is in the brief's substitution of identifiers, not in any
    document. (e) T1's balance hypothesis is two-sided in Lean (`Explore.Balance`); the
    one-sided form is what charge control and `Sample.worsening_ge` take. (f) The dispatch
    commit carries the six intake files with no rows in the round's `PROVENANCE.md`; added.
    (g) In commit A, `TWOINDUCTOR.md` names `RESULT.md` §4.1, which commit B adds; in commits B
    and C, documents name items 198 and 199, which commit D files.

## O5. What this does not establish

- **That anyone outside has read** `RESULT.md` as rewritten or `TWOINDUCTOR.md` as corrected.
  The corrections were applied by the executor and checked by nobody.
- **That the corrected statements are now right.** Each "In words" line was read against its
  formal statement by the writer of both. The hypotheses of §3 are the executor's transcription
  of Lean structures and of the paper documents.
- **The compatibility of forecasts by communication with the testing events** (item 199), and
  **any composition of the three protocols** (item 198): both are open, and `RESULT.md` claims
  neither.
- **A map to the framework's legitimacy predicate**, a fixed authority tolerance, or the
  framework's strict priority.
- **Charge control of sampled worsening, the known-answer argument and the arithmetic of O4,
  item 3:** on paper, a few lines each. `run.py` checks the identities and the counterexamples,
  not the proofs.
- **One market-level specification for the example of silence** that meets its hypotheses
  jointly: stated as owed.
- **That E1′'s proof or `BALANCE.md`'s was reread.** Neither was; their statements were.
- Everything listed in N5, M5 and `RESULT.md` §7.

## O6. New names introduced

All provisional. Items 198 and 199, with their nodes `item-198` and `item-199`. Queue anchor:
`open--inductor-results-gap-to-corrigibility-framework`. Labels: (L-s), (L-0), (L-b), the three
one-sided forecast conditions (`TWOINDUCTOR.md` §3). Words: *report-orthogonality* (the name
of (PR)); *admissible generation*; *restrained rule*; *charge control of sampled worsening*;
*manipulation charge* and *event charge*; *reference-stretch protocol*, *mixed-rule protocol*,
*the certified event gate* as protocols (i), (ii), (iii); *the example of silence* for T2 and
*the two samples compared* for P4. Symbols of `RESULT.md`: `b(p, a)`, the event charge; `𝒯`,
Theorem N's set of pairs; `Π`, the price function of E1′; `Mass_n`. Checks: `r66.rounding`,
`r66.orientation`, `r66.charge-control`, `r66.aggregate`,
`r66.evaluation-known-answer-selfref`, `r67.stake`, `r67.authority`. The title of `RESULT.md`.
No Lean name, no registry id, no settled decision anchor.

## O7. Gates

Run locally with Python 3.13.

| gate | result |
|---|---|
| `lake build Workspace.Deference.Contrib.TwoInductor` | `Build completed successfully (3782 jobs)`, after the docstring edits |
| `python3 tests/audit_axioms.py` | `AXIOM AUDIT: 6350 results across 150 files, all within ['Classical.choice', 'Quot.sound', 'propext']`, on the tree of commit D |
| `python3 tests/run.py` | `ALL GREEN (86 project(s))`, first run, on the tree of commit D with this section staged except this table, which was filled afterwards; the Lean build is skipped by that runner unless `WORKSPACE_LEAN=1` |
| `python3 run.py` in the round directory | `ALL PASS`, 103 checks |
| `python3 -m checkers.graph --root .` | `OK 2885 nodes, 2687 events, 2405 ranked units`; one standing warning, on decision anchors with no node pointing at them (321 of 435) |
| `python3 -m checkers.workspace_state --check` | valid: 7 projects, 240 modern claims, 141 rounds |
| `python3 site/build.py` | built, 4167 paths, 0 unresolved |

The CI checks on the pull request's head are reported in the follow-up's final message.

## O8. Outstanding maintainer actions

For the whole pull request.

1. **Merge pull request #156 when it is wanted** (every dispatch reserves it; this one says
   not yet): `gh pr merge 156 --squash`, carrying the Model attribution section into the
   squashed message. If another open pull request also files an item numbered 196, 197, 198 or
   199, renumber one of them before merging the second.
2. **Rule on the gap to the corrigibility framework** (`DECISIONS.md`, *Awaiting the author*,
   `open--inductor-results-gap-to-corrigibility-framework`): leave it stated and present the
   results as conditional; or state a map from the forecast constraint to the framework's
   legitimacy predicate, which reverses rule 8 of
   `2026-12-05--design-theorem-exploration-rulings`; or strengthen the hypotheses (the penalty,
   a lower bound on his reference estimate) with the predicate still undefined. Land the ruling
   as a dated entry in `DECISIONS.md` naming the anchor.
3. **Dispatch item 198 when the composition theorem is wanted** (`ATTENTION.md`, item 198;
   `graph/nodes/item-198.md`): one adviser running the three protocols together. No decision is
   waited on; it is listed because every claim of a single design theorem waits on it.
4. **Review `2026-12-07--usefulness-plans-as-communication-and-act`** (agent-decided,
   reversible): a plan is a communication and an act, his forecast of a judgment read before
   the act is by communication, and he explores his own admissible plans with two estimates and
   a test. Review 67 found that the forecasts by communication carry an obligation not yet
   shown (item 199). Let it stand, or re-rule in `DECISIONS.md` naming the anchor.
5. **Review `2026-12-07--usefulness-one-estimate-mixed-rule-and-charge-certificate`**
   (agent-decided, reversible), points 1 and 2: one estimate per plan under the mixed rule,
   with the label assigned after the score; points 3 and 4: a certified charge on his acts, and
   precedent under exchangeability, as the forms of the positive one-off result. Let it stand,
   or re-rule naming the anchor.
6. **Review `2026-12-07--principal-inductor-direct-stake-and-access`** (agent-decided,
   reversible): her traders stake directly on the question, the two markets differ by access
   and not by class, and both directions of the coupling are delayed a day. Its point 5 calls
   the condition on the silent episodes pseudorandomness; after review 66 the documents call it
   report-orthogonality and say it is not pseudorandomness to her class; the entry's wording is
   as written on its date. Let it stand, or re-rule naming the anchor.

No other agent-decided entry of this pull request exists; the two entries of 2026-12-06 state
the maintainer's rulings.
