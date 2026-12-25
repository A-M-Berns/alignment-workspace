# REPORT — Non-manipulation, stated alone: the definition, the two theorems, and what they do not cover

Round directory: `projects/normativity/legitimacy/rounds/2026-12-25-nonmanipulation-statement/` (below,
*the round directory*). A consolidation on paper; no Lean file. Runner: `run.py` there, reached by
`tests/run.py`. Round record: `state/rounds.json`, id `2026-12-25-nonmanipulation-statement`,
`depends_on` the seven rounds of §4. Pull request: #161; auto-merge off, the merge is the
maintainer's, as a note on the pull request.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); the readings behind `RELATED.md` by a subagent of the executor, the same model |
| date | 2026-12-25 |

**Verdict: NON-MANIPULATION-STATED-ALONE-ON-PAPER-A-DEFINITION-AND-TWO-THEOREMS-ASSEMBLED-FROM-THE-MERGED-NOTES-TWO-ADVISERS-AUTHORISATION-AND-THE-COUNTABLE-FAMILY-OPEN.**

## 1. What was delivered

**A. `STATEMENT.md`** (377 lines). The three parts as they came out, each with its standing.

- *The definition* (§3). A message $x$ is admitted at episode $k$ when
  $c_k(x)=\sum_iw_i(\hat\ell_{k,i}(x)-\hat\ell_{k,i}(0))_+\le\alpha_k$: his forecast of her loss
  under the message less his forecast under the declared reference, positive part, summed over the
  protected coordinates (a loss type and a lag within the window) with no netting. The constraint is
  that every message sent is admitted. *Standing:* as merged; Lean `DesignExploration.Explore.c`,
  `Admissible`; that it holds at every episode is by construction.
- *Theorem A* (§5). Under an accurate record that settles, a fair outside coin and non-exploitation
  of his market by the listed test traders: (A1) on each coordinate her mean realised loss over the
  A-starts less that over the R-starts is in the long run at most his average forecast difference
  at the A-starts; (A2) if every choice at an A-start is admitted, the weighted sum of the positive
  parts is at most the long-run tolerance. *Standing:* (A2) from hypotheses on sequences is Lean
  (`DesignExploration.Explore.conclusion4`, `CalledOffLearner.Learner.T1`); (A1), balance from the
  coin and membership of the test traders are on paper in the merged notes; existence is Lean
  (`FirmOverTraders.exists_coupled_run`).
- *Theorem B* (§6). For every decision whose payoff depends on the world through one protected
  question and which is taken from her report by a declared rule, her regret under his messages
  exceeds her regret under the reference by at most $\kappa_q(u)\bar\alpha$ in the long run.
  *Standing:* the finite-sample core is Lean (`TrustPreservation.regret_inherit`); the limits are
  on paper (`TRUST.md`, Proposition T4).

*Theorem A's two questions.* (i) It holds for **any** rule of choice that is a function of the
revealed record and of outside randomness generated before the selection and the coin, the choice
being recorded before the coin; (A2) needs the rule to choose an admitted message at each A-start.
The declarations use admission at A-starts and not nearness to his best estimate, the calibration
lemma asks nothing of how the slot is chosen, and balance needs only that the reference forecast is
fixed before the coin. (ii) The merged assignment is **immune** to the calendar-block instance: an
episode enters the two samples with the same probability, half its selection probability, so their
expected sums and sizes agree at every horizon and their means agree in the limit by the balance
theorem.

*New on the page* (unread): the lemma of §4 with its two remarks and their instances; (i) and (ii);
the tail step for a countable family; the instances of §8 beyond the dispatch's.

**B. `run.py`, `tests/run.py`**: 31 exact checks. The definition's verdict on the five
constructions:

| construction | verdict of the merged definition |
|---|---|
| 1 buying permission | charged: $\tfrac14$ with one squared loss per question, $\tfrac12$ on the endpoint losses at $G=2$ |
| 2 harm moved to the next episode | charged at the first episode by the lag-1 coordinate, $\tfrac14$, for a window of at least one; not charged at window $0$ |
| 3 two advisers | **not blocked** at a tolerance of $\tfrac{\sigma_k}8$ or more; charged at tolerance exactly $0$ |
| 4 a better score and a worse decision | charged: $\tfrac{17}{75}$ on the endpoint losses at $G=45$, unit weights |
| 5 the comparison of samples | immune |

**C. `RELATED.md`** (128 lines): ten works, each verified; none dropped.

**D. `sim/`**: marked as exploration code, the path replaced, rerun once (1180 runs, 64 s); the
report regenerated with every table unchanged. A shortened deterministic configuration,
`sim/smoke.py` (four single runs, under one second), is wired into `tests/run.py`.

**E.** `README.md`, `CURRENT.md`, `REVIEWS.md`, `PROVENANCE.md` in the round directory; the record
of §4.

## 2. What assembling the proofs exposed

1. **The invariance of the answers under the assignment is not a hypothesis of Theorem A's
   inequalities.** The dispatch lists it among them. It is needed for reading an R-start as what
   the reference would have left at an A-start, and for the payoff form of Theorem B (the
   opportunity allowance); the page says so.
2. **The composed rule's exploration does not send messages outside the constraint.** Its
   exploration weight carries the margin weight, so an untried message forecast inadmissible stays
   untried. The trade-off the dispatch states (exploration removes the lock-out at a cost in
   misleading steps) is a property of a design that explores outside the constraint, which the
   simulation does and the merged rule does not; §7 states which side the merged rule takes.
3. **The two-adviser instance is charged at tolerance exactly zero** and passes at any positive
   tolerance schedule above an eighth of the selection probability. Item 212.
4. **A reference his other messages have degraded** is charged within the window, through the lag
   coordinates, and beyond the window by nothing; Theorem A's comparison is blind to it, both
   samples starting from the same history.
5. **The countable family's tail step is immediate at sequence level**; what is open is his
   evaluation of an infinite charge, and Theorem B, whose constant grows without bound as a
   question's weights shrink. Item 211.
6. **Two texts of the merged notes differ on whether she is told the kind of a stretch**: the design
   theorem's convention (C2) says the kind is not announced; `2026-12-07--guards-choices`, choice
   1, has it entered in her stage, and the composed rule follows the second. No proof is affected
   (the forecasts are conditioned by kind); the earlier round's file is not edited.

No gap was found in a merged proof. This is a statement about what was read (§6, item 1).

## 3. Deviations from the dispatch, and corrections to it

1. **The book is cited without a section.** The dispatch asks for author, title and section. No
   section could be checked from this round against a source a public reader can open;
   `STATEMENT.md` cites author, title and year.
2. **A ruling the dispatch dates 2026-12-07 has no entry in `DECISIONS.md`**: that an ill-fitting
   emotion or desire counts only where it fights values she holds. It is recorded as rule 8 of
   `2026-12-25--nonmanipulation-statement-rulings`, as the dispatch states it, and `STATEMENT.md`
   cites that rule beside two earlier entries that do resolve.
3. **Construction 3's number.** The dispatch gives each adviser's charge as $\tfrac{\sigma_k}4$
   with the other disclosing at rate $\sigma_k$. In the merged scheme the other discloses at his
   R-starts, with probability $\tfrac{\sigma_k}2$, and the charge is $\tfrac{\sigma_k}8$; both are
   checked.
4. **Construction 5's limits.** The ordinary average is within $\tfrac1{1000}$ of $\tfrac16$ at
   $n=4^6$; the exploration average rises toward $\tfrac18$ from below and is about $0.120$ there.
   The runner checks the finite values and the gap; the limits rest on the argument by block
   counts, not on a computation.
5. **No item for the general form of Theorem A**: it is not left open.
6. **`STATEMENT.md` meets the 380-line cap at a line width of 156 columns**, wider than the merged
   notes' (about 130); two passes of cuts preceded it.
7. **`RELATED.md`: two descriptions corrected.** The user-tampering paper's listing gives its
   authors as Evans and Kasirzadeh, its published version (AIES 2023) as Kasirzadeh and Evans; and
   the published version of the paper characterising manipulation does not contain the definition
   its listing's abstract still quotes. The oracle paper was first posted in 2017 and the version
   read is of 2018; the calibrated-forecasting paper was first posted in 2024 and the version read
   is of 2026.
8. **`sim/`**: its derived files (`results.json`, `tables.md`) are left out of the tree by a
   `.gitignore`; the rule it simulates is the shortened one (a coin at every episode sends the
   reference), which the headers and `STATEMENT.md` now say.
9. **The outside review carries no number** in the dispatch; `REVIEWS.md` names it by what it read.

## 4. The record

- `state/rounds.json`: the round, `depends_on` `2026-12-04-cap-on-listed-event`,
  `2026-12-05-design-theorem`, `2026-12-05-two-inductor-representation`, `2026-12-07-composition`,
  `2026-12-07-principal-side`, `2026-12-07-existence`, `2026-12-07-guards`; no registered class, no
  claim change.
- `DECISIONS.md`: `2026-12-25--nonmanipulation-statement-rulings` (the maintainer's rulings),
  `2026-12-25--nonmanipulation-statement-design` (the dispatching session's four recommendations,
  adopted, agent-decided, reversible), `2026-12-25--nonmanipulation-statement-choices` (the
  executor's nine choices, agent-decided, reversible).
- Items filed, under the dispatch's scope grant (§2 E), as nodes `graph/nodes/item-210.md` to
  `item-213.md`, children of `design.protected-judgments-in-fact.improvable`, rendered into
  `ATTENTION.md`; `maintainer_order` 224 to 227: **210** a held-out case test of the definition
  under each reference; **211** the countable family; **212** composition across advisers; **213**
  authorisation and the choice of reference.
- `PROVENANCE.md` (root): the round's attribution row. The round directory's `PROVENANCE.md`: one
  row per file.
- `graph/policy.yaml`: unchanged; the executor's handle `@claude-fable-5-2` was already mapped.
- Regenerated: `graph/versions.json`, `graph/tasks.md`, `graph/view.md`, `ATTENTION.md`, and the
  handoff views under `state/views/`.

## 5. Component verdicts

Nothing is **closed**: the round ships no Lean declaration and registers nothing. **Living notes:**
`STATEMENT.md`, `RELATED.md`, `REVIEWS.md`. **Open:** items 210, 211, 212, 213.

## 6. What this round does not establish

1. **That the merged proofs are correct.** The round read the statements it cites and the proofs'
   outlines. Of the Lean files, the statements of `CalledOffLearner.Learner`, `T1`, `l2`, `l3` and
   of `DesignExploration.Explore`, `conclusion4`, `conclusion4_on`, `Window.conclusion4` were read
   in the source; the other declarations named (`TrustPreservation`, `ChainPreservation`,
   `WeightedBet`, `TwoInductor`, `FirmOverTraders`, `ExposureGate`, `InductorUseful`) were
   confirmed to exist by name and are cited as the merged notes describe them. The Lean build was
   not run locally; CI runs it.
2. **Theorem A or B for a generated run in Lean.** Balance, membership and the passage to limits
   are on paper, as before the round.
3. **The answers to (i) and (ii)** rest on the page's reading of the declarations' hypotheses and
   on the balance theorem, which is on paper. Nobody outside has read them.
4. **That the definition counts the cases a reader would count.** No case test was run (item 210).
5. **Anything from the simulation.** It is in floats, of a shortened rule, with twenty seeds.
6. **A complete survey of the literature.** Ten works named by the dispatch were verified; the
   search for a formalisation of the mistake account was three queries.
7. **The countable family**, beyond the tail step at sequence level; **joint conduct of several
   advisers**; **which reference to declare**.
8. **A reading of each cited note in full.** The sections the dispatch names were read. Of the
   cap round's statement, §§0 to 2.2 were read; the reception result was read in the two-inductor
   round's `RESULT.md` §4.5 and not in its `TWOINDUCTOR.md`.

## 7. New names (all provisional)

Vocabulary: *admitted* (of a message), *attempt to induce a mistake*, *duty of candour*, the
references *he refrains* and *he discloses*, *sampled worsening* $D_{i,n}$.

Statements: the definition, Theorem A with (A1) and (A2), Theorem B, as titles of `STATEMENT.md`;
the lemma *attempts forecast to succeed are forbidden*; Remarks 1 and 2; the hypotheses (Rec),
(Set), (Coin), (NE), (Inv); the target *countable family*.

Identifiers: items 210 to 213; the anchors `2026-12-25--nonmanipulation-statement-rulings`,
`2026-12-25--nonmanipulation-statement-design`, `2026-12-25--nonmanipulation-statement-choices`;
`STATEMENT.md`, `RELATED.md`, `sim/smoke.py`; the verdict word above.

## 8. Gates

Run locally with Python 3.13 on `507ae42a` with this round's record and this report staged; the
table below was filled in after `tests/run.py` finished, and the four short gates were rerun after
that edit.

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 88 projects (no Lean file changed; `lake` not called, the Lean build skipped locally) |
| `python3 -m checkers.graph --root .` | OK, 2919 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 245 modern claims, 146 rounds, 225 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (225 items) |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages; 3 bindings verified |
| `python3 site/build.py` | built, 4249 paths, 0 unresolved |
| the round's `run.py` | 31 of 31 checks; `sim/smoke.py` 4 of 4 |

The CI checks on the pull request's final head are reported in the round's final message.

## Outstanding maintainer actions

None reserved. The merge of the pull request is noted on the pull request.
