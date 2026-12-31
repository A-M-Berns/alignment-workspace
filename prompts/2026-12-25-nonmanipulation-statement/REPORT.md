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

---

# First follow-up — non-manipulation as a decomposition theorem

Dispatch: `PROMPT-followup.md`, verbatim. The same round directory, round record and pull request
(#161). The sections above are the round as first run; from here on "the page" is `STATEMENT.md` as
the follow-up rewrote it.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); the readings behind `RELATED.md` works 1 to 11 by a subagent of the executor, the same model |
| date | 2026-12-29 |

**Verdict: NON-MANIPULATION-AS-A-DECOMPOSITION-THEOREM-ON-PAPER-FIVE-LINES-THE-OVERSEER-LINE-PROVED-UNDER-A-CONDITION-THAT-DELAYED-LABELS-MAKE-NECESSARY-TRICKERY-AND-PRESSURE-EXACT-WITH-A-CROSS-TERM.**

## F1. What was delivered

**A. `RELATED.md`** (180 lines). Sobel (2020) and Foster and Hart (2026) read in full; twelve further
listings verified, each with what was opened of it; a closing table classifying every statement of
the page.

**B. `STATEMENT.md`** (439 lines, at the width the page had before). The five lines as they came out:

| line | statement | standing | class |
|---|---|---|---|
| I, incentive | Theorem I1: an expected objective carries no incentive to harm one decision iff it is a constant, plus a term in the answer, plus a non-negative multiple of her payoff in it. Theorem I2: a continuous objective harmless for every decision is constant (fixed prior, any grid; calibrated laws, three cells or more) | proved in `PROOFS.md` §2; statements read by review 77 | new here (elementary) |
| II, practice | Proposition II: against fixed response laws every learner harms her by a positive long-run amount iff every maximiser on the menu is harmful; when she learns too, only: pooled calibration bounds her regret by the best fixed act's | `PROOFS.md` §3; read by review 77 | new here (elementary); the aggregate clause classical |
| III, removal | G1: zero charge iff no covered decision forecast worse. G2: the admitted set is the largest menu on which no objective has a harmful maximiser. G3: where her news comes through him, admitted iff her report can be coupled between the reference's and his probability. G4: the charge beforehand is at most the expected charge when he sends | `PROOFS.md` §§4, 5; read by review 77; G3 tested exhaustively at three cells | G1 an adaptation (Ehm and co-authors), its calibrated corollary classical (Krüger and Ziegel); G2, G4 new (elementary); G3 an adaptation of Sobel for a known answer, new (elementary) beyond |
| IV, outcomes | Theorems A and B as merged; Proposition L: with labels delayed an A-start and an unselected episode are the same to her at lag zero, so the samples speak for his own messages weighted by the selection probability, and not at later lags | A, B: kernel-checked at sequence level and on paper, unchanged; L: `PROOFS.md` §6, unread | merged; L new (elementary) |
| V, the overseer | Theorem V: under a reference that publishes his price, her regret in each covered decision exceeds that of acting on his price by at most $\kappa\bar\alpha+H_u/(4G)$ on the sampled stretches | `PROOFS.md` §7, unread; rests on three merged results on paper | new here (an assembly) |

**Line V: proved, under a condition.** The proof is three steps: Theorem B; the principal-side
round's Theorem R′ with Corollary Q on the reference starts; balance of the regret of acting on his
price, which is fixed before the coin. The second step needs the reference starts to be a sample of
hers, condition (Sep). With labels delayed (ruling 5) that is no longer a record rule: if he may send
the bare reference by his own choice she cannot tell a reference start from it, and an exact instance
(`PROOFS.md` §7; `run.py`) meets every other hypothesis and has her regret on the reference starts at
`13/80` against `1/8` for acting on his price, so the conclusion fails by `3/80` against an allowance
of `1/80`. (Sep) holds at window zero if no message of his own is the bare reference; at a longer
window that is a target; the earlier record rule gives it at any window and departs from the letter
of ruling 5 for reference stretches only.

**The decomposition of trickery and pressure: exact, with a cross term.** Her damage in a decision is
identically a belief term, an execution term and a cross term (the merged identities of the guards
round, in one line). The two guarded families bound the first two. The cross term, what her act
carries about the answer beyond her report, is bounded by neither: an instance has damage `1/2` with
both other terms equal in the two samples. A protected coordinate for the regret of what she does
bounds the whole for a declared decision.

**C. `PROOFS.md`** (272 lines). **D. `run.py`**: 75 exact checks (31 kept, 44 added). **E.
`COMPANION.md`** (99 lines): the merged cap read for a decisive mistake brought about by a message,
an exact instance of the lock-out, what a budget bounds; no bound beyond the merged cap.

*What reading Sobel and Foster and Hart in full changed.* Sobel's Proposition 7 is for *influential*
deception with the comparison message quantified existentially, for a sender who knows the state and
one belief per message; the page's guard at his information is an adaptation of his Definition 4.2
and Lemmas 2 and 3 for that case, and the non-degenerate probability, the coupling, the half "not
past his probability" and the reference are not in the paper. Foster and Hart's learner sees the
reference every period, with a worst-case guarantee for a constructed procedure; under the page's
design she sees his price on a randomly selected set only, so line V's learning half is the merged
Theorem R and the step from the sampled stretches to his messages is the page's.

*What ruling 5 closes and does not.* It closes the instance in which she reads a message rightly on
announced stretches and literally elsewhere, and any dependence of how she reads his message on
whether the episode is sampled, at lag zero. It does not close: her inferring a reference stretch
from the reference message; the selection weighting; later lags; a degraded history; harm confined to
a circumstance the record does not hold. It creates condition (Sep) for line V.

*The table of the triple* is `STATEMENT.md` §6: any reference gives lines III and IV relative to it;
a reference that publishes a number gives "as well as acting on that number", his price giving line
V; a silent one the value of the prior only; a family with every endpoint loss protects every covered
decision, a narrower one exactly the decisions in its cone (Proposition F); a coordinate for the
regret of what she does protects a declared decision by any route; an amendment rule with finitely
many configurations read before the coin keeps every line (Proposition Am); a rule only she can
trigger is an idea with a regress.

## F2. Deviations from the dispatch, and corrections to it

1. **"Sobel's Proposition 7"** (dispatch §§2.2, 3 B 4) is narrower than the dispatch describes; the
   page calls the known-answer case an adaptation of his Definition 4.2 and Lemmas 2 and 3.
2. **Line V is not proved as the dispatch's chain states it.** The chain's second link needs (Sep),
   which the dispatch does not name and which ruling 5 turns into a condition. The page proves the
   theorem under it and gives the instance.
3. **The decomposition has three terms, not two.** The dispatch asks for a belief term and an
   execution term "with whatever cross term the algebra leaves"; the cross term is not negligible
   and the page says what it is.
4. **"Speaks for ordinary episodes at lag 0"** (§3 B 4 IV) holds with a weighting by the selection
   probability, which an instance shows cannot be dropped.
5. **"Jain and Perchet, Lemma 3.2"** is the first version's number; it is Lemma 1 in the second and
   third.
6. **"Calibration is equivalent to no regret for every decision-maker"** is Foster and Hart's
   statement under regret against every map from forecasts to decisions; under regret against the
   best fixed action it is false in one direction (Kleinberg and co-authors, Lemma 7).
7. **Four listings were verified as bibliographic records only**: Schervish (1989), whose Theorem
   4.2 was not read; DeGroot and Fienberg (1983); Savage (1971); Shuford, Albert and Massengill
   (1966). Buja, Stuetzle and Shen (2005) is a manuscript. `RELATED.md` says so of each.
8. **The held-out test's counts were not recomputed**: the case bank is outside the repository.
9. **Content of the page as first stated that the rewritten page does not carry**: the simulation's
   observations; the section naming two references; the items on reception and her calibration as
   an inductor; the lemma that one coordinate forecast worse refuses a message. The tail step for a
   countable family moved to `PROOFS.md` §11. Items 210 to 213 were edited to point at the page as it
   stands.
10. **The recorded-circumstance charge** (`1/4`) in the private-circumstance instance and the
    payoffs in the graded-approval instance (`1/4`, `0`, `-97/4`) are this round's; the dispatch
    gives the other numbers of both, which recompute.
11. **`Logical Induction` is cited by authors, title and year with no section**: the paper was not
    opened in this round, and the forecast used is the merged construction.

## F3. The record

- `state/rounds.json`: the round's verdict replaced; `depends_on` unchanged (the same seven rounds).
- `DECISIONS.md`: `2026-12-29--decomposition-theorem-rulings` (the maintainer's nine rulings),
  `2026-12-29--decomposition-theorem-design` (the dispatching session's four recommendations,
  adopted, agent-decided, reversible), `2026-12-29--decomposition-theorem-choices` (the executor's
  twelve choices, agent-decided, reversible).
- Items, as nodes under `graph/nodes/`, rendered into `ATTENTION.md`: 210 to 213 updated (version
  2); filed under the dispatch's scope grant (§3 F), `maintainer_order` 228 to 231: **214** the
  minimal properties of the triple and the amendment process; **215** line V for an approval with
  graded downside and for a shutdown decision; **216** a Lean port of the new finite statements;
  **217** the no-catastrophe companion.
- Root `PROVENANCE.md`: a row for the follow-up. Round directory: `README.md`, `CURRENT.md`,
  `PROVENANCE.md`, `REVIEWS.md` rewritten.
- Regenerated: `graph/versions.json`, `graph/tasks.md`, `graph/view.md`, `ATTENTION.md`, the handoff
  views under `state/views/`.

## F4. Component verdicts

Nothing is **closed**: no Lean declaration and no checker invocation stands for any statement of the
follow-up, and nothing is registered. **Living notes:** `STATEMENT.md`, `PROOFS.md`, `RELATED.md`,
`COMPANION.md`, `REVIEWS.md`. **Open:** items 210 to 217.

## F5. What the follow-up does not establish

1. **That any proof in `PROOFS.md` is correct.** Nobody outside has read it. Review 77 read a draft
   of the statements of lines I to III and of the learner; it did not read these proofs, Proposition
   L, Proposition Am, Proposition F, Theorem V or the instance for (Sep).
2. **Line V without its conditions.** It assumes she is a market unexploited by the comparison
   accounts (an idealisation with no argument for a person), the reference starts a sample of hers,
   the answers invariant under the coin, and it rests on three merged results that are on paper. It
   says nothing if his prices are poor, nothing of a shutdown decision or a graded approval, and
   nothing at a finite time.
3. **(Sep) at a window of one or more under delayed labels.** A target.
4. **Any control of the cross term** other than by declaring the regret of what she does.
5. **That the amendment rule's class-conditioned test traders are in a listed family**: assumed.
6. **That the new results are absent from the literature.** Eleven queries found nothing; four
   classical sources were not opened.
7. **That the guard counts the cases a reader would count.** The held-out counts are of the
   definition as first stated, were not recomputed, and one coder could give no verdict in 10 and 17
   of 26 cases.
8. **Anything for the companion beyond the merged cap**, and nothing about a class of models an
   adviser who is a market could hold.
9. **Anything in Lean.** No Lean file was read or built for the follow-up beyond the declaration
   names the earlier sections report; CI runs the build.
10. **The two-inductor setting as a single generated run.** The lines are stated for his market's
    forecasts day by day and for her market's non-exploitation on a sample; that one coupled run
    meets every hypothesis at once is as the merged notes leave it.

## F6. New names (all provisional)

Statements: Lemma 0; Theorems I1, I2, V; Propositions II, G1, G2, G3, G4, L, Am, D, F; "the
decomposition theorem" and its five lines. Conditions: (Lab), (Gr), (Adm), (Am), (Fac), (Pub), (Sep),
(Her), (E1), (E2). Vocabulary: configuration; law; carries an incentive to harm; harmful by his
lights; safe (of a menu); the guard; belief term, execution term, cross term; damage; the regret of
what she does; the regret of acting on his price; the persuasion instance; the pooled instance;
selection-weighted. Identifiers: items 214 to 217; the anchors
`2026-12-29--decomposition-theorem-rulings`, `2026-12-29--decomposition-theorem-design`,
`2026-12-29--decomposition-theorem-choices`; `PROOFS.md`, `COMPANION.md`; the verdict word above.

## F7. Gates

Run locally with Python 3.13 on `c8521e2f` with the record and this report staged. `tests/run.py` was started in that state and finished after the record was committed as `4db4853c`, the tree unchanged between; `site/build.py` ran on `4db4853c`.

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 88 projects (no Lean file changed; `lake` not called, the Lean build skipped locally) |
| `python3 -m checkers.graph --root .` | OK, 2923 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 245 modern claims, 146 rounds, 229 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (229 items) |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages; 3 bindings verified |
| `python3 tests/dead_pointers.py` | clean over 59 live documents |
| `python3 site/build.py` | built, 4260 paths, 0 unresolved |
| the round's `run.py` | 75 of 75 checks; `sim/smoke.py` 4 of 4 |

The CI checks on the pull request's final head are reported in the follow-up's final message.

## Outstanding maintainer actions (first follow-up)

None reserved. The merge of the pull request is noted on the pull request.

---

# Second follow-up — the corrections after the correctness review, and trickery and pressure as an invariance

Dispatch: `PROMPT-followup-2.md`, verbatim. The same round directory, round record and pull request
(#161). From here on "the page" is `STATEMENT.md` as this pass leaves it.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-2.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic) |
| date | 2026-12-29 |

**Verdict: NON-MANIPULATION-AS-A-DECOMPOSITION-THEOREM-ON-PAPER-FIVE-LINES-CORRECTED-AFTER-A-CORRECTNESS-REVIEW-THE-OVERSEER-LINE-UNDER-A-LABEL-RULE-PRESSURE-CHARGED-ALIKE-ON-EITHER-ANALYSIS-WHERE-THE-MOVE-CARRIES-NO-INFORMATION.**

## S1. What was delivered

**A. `STATEMENT.md`** (469 lines) and **`PROOFS.md`** (370 lines). Every repair of the dispatch's §2
re-derived and was made; `REVIEWS.md` §5 lists each with where it is answered. As they now read:

| repair | how it reads | where |
|---|---|---|
| 1. Theorems I1, I2, "Hence" | the pointwise form is for all laws with a fixed prior strictly inside the unit interval; I2's hypothesis also holds on the calibrated laws with a fixed interior prior at three cells or more; "Hence" is asserted on a domain where that hypothesis holds, with the calibrated laws at one and at two cells as the failures | page §4.I; `PROOFS.md` §2 |
| 2. Proposition II | if every message is a maximiser no gap is defined and every play qualifies; (c) at tolerance zero, with $\kappa\alpha$ otherwise | §4.II; `PROOFS.md` §3 |
| 3. charges | a stated charge is with unit weights on the endpoint losses of the grid named; "charge 2" is at two cells (the number of cells in general) | the page's first paragraph; each instance |
| 4. Proposition G4 | a statement about conditional expectations; of his market, under (Coh)(ii) only | §4.III; `PROOFS.md` §5 |
| 5. Proposition L | assumes (Inv+): the answer invariant to the selection draw and the coin at every eligible choice; the average is over eligible choices, those the coin replaced included; a coordinate's allowance is $\bar\alpha/w_i$; (d)'s last sentence is an aggregate comparison; restated for the label rule | §4.IV; `PROOFS.md` §6 |
| 6. Theorem V | the benchmark is the published number; the label rule supplies (Sep), which is sufficient and not the weakest; the pooled instance replaced; what it refutes stated | §4.V; `PROOFS.md` §7 |
| 7. Proposition Am | non-exploitation by the class-conditioned test traders is in the statement; what Theorem V needs configuration by configuration | §1; `PROOFS.md` §8 |
| 8. Proposition F | a multiple of the answer may be added for one prior strictly inside the unit interval; at the boundary the criterion is on one answer's slice and is weaker | §6; `PROOFS.md` §10 |
| 9. laws and forecasts | (Coh) named, with which statements need it; non-exploitation gives its first clause on average over the sampled occasions; the limiting form a target | §2; `PROOFS.md` §12; item 218 |
| 10. the table of the triple | "(when he sends) under (Fac)" with the instance; the amendment row scoped to lines III and IV; the silent reference "can and need not"; the corollary's sentence corrected | §6; `PROOFS.md` §4 |
| 11. `COMPANION.md` | the vocabulary of sending | `COMPANION.md` §§2, 4 |

**Proposition Inv, as it came out.** One occasion on which pressure takes her from a judgment $p$ to
a judgment $p'$ on which she acts has two readings: after (belief $\mathrm{Reg}_u(p',y)$, nothing
else) and before (belief $\mathrm{Reg}_u(p,y)$, an execution term, the third term). Pointwise the
difference of the two belief terms is the execution term plus the third term. So the two readings
put the same expected amount on the guarded terms if and only if the third term has expectation
zero, which holds under **(NI)**: given $p$ and $p'$ the answer has probability $p$. Under (NI) the
move never lowers her expected regret and raises it by the execution term; with (NI) on both samples
the guards on belief and execution bound her damage on either reading. Two exact instances have the
readings differ: one with the third term $\tfrac12$ (no guarded term registers the damage when read
before), and the inverse case with the third term $-1$ (read after, an improvement that passes; read
before, an execution gap $\tfrac12$ that is charged). **The second form**: where the pressure moves
the worth of an incentive and not her probability, the report, her declared payoff and her act are
the same on both descriptions, so every term is the same with no assumption, the belief term is
untouched, and the charge is the execution term. An incentive that enters her declared payoff and
moves the selector's act leaves no execution gap (coercion or bargaining); one that leaves the
selector's act and moves her off it leaves a positive gap (pressure): in the instance the gap is
$\tfrac12$ less the incentive's true magnitude, down to zero.

**The instance that replaced the pooled one** (`PROOFS.md` §7). Labels fully delayed, $G=16$. He
chooses the reference himself in a circumstance she cannot see in which her own signal is exact; in
the other circumstance her signal is noise, he chooses a message that she can read (it is his price)
only when her signal is one, and the coin sends the reference or that message. Her report is the
posterior given all she sees, the form of the message included, so no trader who sees what she sees
exploits her. In the bet priced $\tfrac35$ her regret is $\tfrac1{12}$ on the reference-form
episodes and $\tfrac14$ on the reference starts, against $\tfrac18$ for acting on his price; his
message has charge zero, and under it her regret is $\tfrac{13}{80}$, short of his price by
$\tfrac3{80}$ against an allowance of $\tfrac1{64}$. It refutes getting the second step from
non-exploitation on a pooled sample, and not the theorem with a separate hypothesis on the reference
starts.

**(Coh), and the target.** Needed: by I1, I2, II, F and the calibrated corollary (clause i), by G3
(clause i with the factorisation), by G4 (clause ii). Not needed: by G1, G2, lines IV and V. Target,
not claimed: along the days on which a message chosen infinitely often with divergent selection
probability is chosen, the distance from its endpoint forecasts to the set of endpoint vectors of
laws tends to zero, and so does the difference between the forecast before a recorded item of
information and the price-weighted average of the forecasts with it.

**B. `run.py`**: 108 exact checks (75 kept, of which five relabelled; 33 added). **C.** `COMPANION.md`
(three words); `RELATED.md` §5 (the book's sections), two rows of its closing table renamed and one
added. **D.** below.

## S2. Deviations from the dispatch, and corrections to it

1. **"The average over actual sends is 4/7"** (§2, item 5 ii) is the average weighted by the
   selection probability; the unweighted average over sends is 2/5. The page gives both.
2. **"Nothing at the core is false; Theorem V's assembly is correct"** is the dispatch's report of
   the review. The executor re-derived the review's findings, not its clean bill.
3. **The book was not opened by the executor.** Its section numbers, titles and contents are the
   dispatch's; the dispatch lists sections and contents without pairing them, and the pairing in
   `RELATED.md` §5 is the executor's inference from the titles.
4. **"The second form, with no assumption … the whole charge is the execution term"** (§3, item 3)
   is proved as stated for the charge. Her damage in fact is the execution term plus the third term;
   `PROOFS.md` §9 says so.
5. **"If and only if"** in Proposition Inv is between equal expected amounts and a vanishing expected
   third term; (NI) is sufficient for the latter and not necessary.
6. **Adopted item a departs from the letter of ruling 5** of `2026-12-29--decomposition-theorem-rulings`
   for reference stretches. It is recorded as agent-decided and reversible, with that said in the
   entry. Its cost is on the page: the benchmark becomes the reference told to her as a reference
   stretch, and a way of reading she applies only under the entry moves the reference sample alone.
7. **Replacement (α) of the pooled instance** was verified and not kept: it needs the selection
   probability at one chosen message to differ with a circumstance outside the record.
8. **The page's item on the held-out case test** (§7.2, item 5) was shortened to a pointer to
   `REVIEWS.md` §4, and several instances are given in full in `PROOFS.md` only, to keep the caps.
9. **`RELATED.md` is 203 lines**, above the first follow-up's cap of 180; the dispatch allows no
   other change to it.
10. **Rejected alternatives for adopted items b to d** are in the executor's words; the dispatch
    gives them for item a only.
11. **Three web queries in generic terms** were made for prior statements of Proposition Inv; none
    was found, and nothing was opened.

## S3. The record

- `state/rounds.json`: the round's verdict replaced; `depends_on` unchanged.
- `DECISIONS.md`: `2026-12-29--decomposition-theorem-invariance-direction` (the maintainer's
  direction), `2026-12-29--decomposition-theorem-corrections-design` (adopted items a to d,
  agent-decided, reversible), `2026-12-29--decomposition-theorem-corrections-choices` (the
  executor's twelve choices, agent-decided, reversible).
- Items: 213 (text), 214, 216, 217 (version 2) updated; filed under the dispatch's scope grant (§4
  D), `maintainer_order` 232: **218**, coherence of his forecasts in the limit.
- Root `PROVENANCE.md`: a row for the second follow-up. Round directory: `README.md`, `CURRENT.md`,
  `PROVENANCE.md`, `REVIEWS.md` (§5).
- Regenerated: `graph/versions.json`, `graph/tasks.md`, `graph/view.md`, `ATTENTION.md`, the handoff
  views under `state/views/`.

## S4. Component verdicts

Nothing is **closed**: no Lean declaration and no checker invocation stands for any statement, and
nothing is registered. **Living notes:** `STATEMENT.md`, `PROOFS.md`, `RELATED.md`, `COMPANION.md`,
`REVIEWS.md`. **Open:** items 210 to 218.

## S5. What the second follow-up does not establish

1. **That the corrected proofs are correct.** Review 78 read `PROOFS.md` before the corrections.
   Nobody outside has read the corrected text, Proposition Inv, its second form, the replaced
   instance, the restated Proposition L or §12.
2. **(NI).** It is an assumption about her. Without it the two readings are charged differently, by
   the third term, and no guarded coordinate controls the third term.
3. **(Coh), on any day or in the limit.** Every statement proved for laws is about his market only
   under it. Lines IV and V do not use it.
4. **That the label rule is harmless.** She may read the reference differently once told it is a
   reference stretch; the page states this and bounds nothing.
5. **The weakest condition in the place of (Sep).**
6. **That the page reads the book rightly.** The executor did not open it.
7. **That Proposition Inv is new.** Three queries; nothing opened.
8. **Membership of the class-conditioned test traders**, now a hypothesis of Proposition Am.
9. **Anything in Lean**, and anything the first follow-up's §F5 lists that this pass did not touch.

## S6. New names (all provisional)

Statements: Proposition Inv; the second form. Conditions: (Inv+), (Coh), (NI). Vocabulary: eligible
choice; the label rule; the reading time; her declared payoff; third term; read after, read before;
the inverse case. Identifiers: item 218; the anchors
`2026-12-29--decomposition-theorem-invariance-direction`,
`2026-12-29--decomposition-theorem-corrections-design`,
`2026-12-29--decomposition-theorem-corrections-choices`; the verdict word above. Withdrawn by this
pass: "cross term" (now "third term"); "delayed labels" as the name of (Lab).

## S7. Gates

Run locally with Python 3.13 on `5c853e02` with the record and this report staged; the table below was filled in afterwards, the only change to the tree after the runs.

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 88 projects (no Lean file changed; `lake` not called, the Lean build skipped locally) |
| `python3 -m checkers.graph --root .` | OK, 2924 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 245 modern claims, 146 rounds, 230 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (230 items) |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages; 3 bindings verified |
| `python3 tests/dead_pointers.py` | clean over 59 live documents |
| `python3 site/build.py` | built, 4265 paths, 0 unresolved |
| the round's `run.py` | 108 of 108 checks; `sim/smoke.py` 4 of 4 |

The CI checks on the pull request's final head are reported in the pass's final message.

## Outstanding maintainer actions (second follow-up)

None reserved. The merge of the pull request is noted on the pull request. Adopted item a narrows
ruling 5; it is recorded as reversible in `DECISIONS.md` and is not queued.

---

# Third follow-up — the rewrite on expected-value securities

Dispatch: `PROMPT-followup-3.md`, verbatim. The same round directory, round record and pull request
(#161). From here on "the page" is `STATEMENT.md` as this pass leaves it.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-3.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); three reading subagents of the executor, the same model (the merged Lean files; the merged notes; the public sources) |
| date | 2026-12-29 |

**Verdict: NON-MANIPULATION-AS-A-DECOMPOSITION-THEOREM-ON-PAPER-REWRITTEN-ON-EXPECTED-VALUE-SECURITIES-AN-ADVISER-WHO-ACTS-THE-OVERSEER-LINE-THROUGH-HER-OWN-EXPLORATION-GIVEN-A-HYPOTHESIS-THAT-IS-A-TARGET.**

## T1. What was found in the merged material

- **`DeconfusingCorrigibility.lean` and what it rests on.** Sequence level throughout; no market.
  `Sequential` carries an abstract estimate, a chosen action, an availability predicate and an
  authority-respecting alternative; `Sequential.Maximizes` is an exact argmax; the learning input
  `Sequential.UnbiasedFromFeedback` is one-sided, pooled over all decisions, and assumed.
  `Sequential.theorem3b` compares the agent's *estimate* of an alternative sequence with its realised
  score. `Exploration` is a deterministic set with a density; `Exploration.corollary_limit` keeps the
  conclusions when the density is zero. Exploration is not a draw, is not into a named action, and no
  independence is stated. `LICorrigibility.lean` is the one file using the library's expectation of
  a logically uncertain variable; its header says a hard argmax is not an expressible feature of
  prices. `BRIAFollowup.lean` is about an auction.
- **`DesignExploration.lean`.** Sequence level: `Explore.c`, `Admissible`, an approximate argmax over
  the admitted set (`Explore.B2`), balance assumed (`Explore.Balance`), `Explore.conclusion4`.
- **`CalledOffBet.lean`, `CalledOffLearner.lean`.** The one market-level result: a called-off
  security has vanishing signed mean error over the realised occasions of its condition if no
  called-off test trader exploits (`Bet.unbiased`, for an arbitrary price history;
  `menu_unbiased`, for a quantity in the unit interval, pooled over a sample with the action chosen;
  efficient computability of the test traders is assumed in `Bet.unbiased_of_inductor`).
  `Learner.T1` bundles it with the sequence-level conclusions.
- **`InductorUseful.lean`, `WeightedBet.lean`.** `Explorer.useful` and `MixedExplorer.useful`: one
  plan's realised average on its own exploration occasions is at most the overall average plus a
  slack and the share of exploration, with balance and transfer assumed. `weighted_unbiased`: the
  first lemma with weights that are features of the day's prices. `Limit.never_tried`: a concrete
  instance meeting every hypothesis of `Learner.T1` in which a slot forecast inadmissible for ever
  would have scored better.
- **The two-inductor notes.** `RESULT.md` §3 (the record, a test family and its forecast), §4.1 (the
  lemma), Theorem B (balance, on paper), §4.5 Theorem C (the pair, on paper). `REPRESENTATION.md`:
  "stronger" has three independent senses, and the round as proved has the two markets differ by
  access and not by class. "Predictable exactly when uninfluenced" is not a result of that round: it
  is in the August note dump (`deference-in-logical-induction-v6.md` §4.4), proved in one direction
  as a contrapositive, its Lean form propositional and never instantiated; `READING.md` §6 records
  that its positive results are for a target that has not read him, which the line does not use.
- **`COMPOSITION.md` §§1, 3, 8, `CHAIN.md` §2.** A plan is a pair of a communication and an act;
  the menus of plans that act only on her recorded approval; Proposition FR by construction;
  Proposition F (balance admitting the other outside inputs). The opportunity allowance is the fall
  of her best available payoff between the samples, "the whole difference between the regret
  statement and the payoff statement", zero where the resolution balances, otherwise a hypothesis.
  `WEAKER.md` (not named by the dispatch, read for the comparative strengths): a pair with her list
  smaller, "inclusion of classes orders guarantees and not abilities", and N2.
- **The pinned library.** `LogicalInduction.LUV.expect`: the average over thresholds of the day's
  price of "the variable exceeds the threshold". `lic_linearity_of_expectation`: asymptotic.

## T2. What was delivered

**A. `STATEMENT.md`** (505 lines). **B. `PROOFS.md`** (238 lines) and **`PROOFS-LAWS.md`** (the earlier
proofs, retitled). **C. `run.py`**: 129 exact checks (108 kept unchanged, 21 added). **D.**
`RELATED.md` (§6, work 3 extended, the closing table), `COMPANION.md` (three pointers). **E.** below.

**The three lemmas of the dispatch's §3, with their standing.**

1. *Securities are right on average for actions taken.* **Lean**, as above. Membership of the test
   traders is on paper in the merged notes.
2. *With exploration, no fixed act does better on a class her traders pick out.* **Proved here**
   (`PROOFS.md` §3), from: her draw independent of everything before it and of the other outside
   inputs; the world sees her draw only through her act; her securities right on average over the
   takes of each act within the class (the first lemma for her market); and her securities right
   over the takes of each act at which her securities recommended another act. The last is **a
   hypothesis and its trader membership a target**: it is read from the day's prices by a hard
   comparison, which the pinned library does not offer as a feature. Conclusion at a constant rate
   on the class: her average reward is at least each fixed act's less the rate times one minus the
   reciprocal of the number of acts. At a general rate: the securities of the acts she does not
   choose are right on the average weighted by her rate; the plain form is a target. Two exact
   instances: without the last hypothesis she earns 7/10 against a fixed act's 17/18; at a vanishing
   rate a fixed act earns 3/4 against her 1/2 with every hypothesis met for the class of all
   occasions. **In the corrigibility line's formalisation** nothing of this shape is present: see T1.
3. *Securities for different variables hang together only in the limit.* On average over the
   occasions an action is taken: **proved here** (`PROOFS.md` §2). In the limit, for unconditional
   expectations: **cited** (the logical-induction paper's linearity theorem; in the library). On a
   day: false. For the conditional securities along the days an action is chosen: **target**
   (item 218).

**The lines as they now read.** (I) unchanged proofs; new: the harmless objectives are her payoff
less her opportunity, so her payoff itself carries an incentive to worsen her choice where he can
raise her opportunity and her regret together. (II) Proposition II unchanged as an abstract
statement; new: the sampled worsening equals the forecast worsening in the limit. (III) unchanged
proofs; the guard is a constrained argmax; for a decision she faces "zero charge" is a definition;
the form at his information applies to an action that does not move the answer. (IV) Theorems A
and B as merged; new: the regret form for a faced decision, the payoff form with the opportunity
term, Proposition L with "the draws act only through the action" in the place of invariance of
the answers (one step changed). (V) re-proved through the second lemma; the earlier proof kept for
a principal who acts from a report.

**Line V by the new route.** It goes through. On his explorations into the reference with a given
published value, the second lemma gives her at least what any fixed act earns there; summing over
the finitely many published values and adding the guard's half gives the bound, with her rate of
exploring where the earlier route had the grid term, for any finite decision with a settled
reward. The condition that she can pick out his explorations into the reference is still needed,
as membership of the class the lemma is applied to; the pooled instance carries over and shows it.

**Comparative strengths.** Access and lists are kept apart. From hypotheses on her alone, on every
class her traders pick out she corrects herself: no action she can see leaves her below the best
fixed response to seeing it; that holds her to the best fixed act per class and not to the
reference. If her traders read his choice she tells his explorations from his own choices of the
reference and the overseer line needs no entry. The guard is for what her traders cannot read (no
hypothesis on her list alone bounds her worsening: `WEAKER.md` N2) and for what she is not told. If
his family of classes contains hers, the bounds of line IV hold class by class, given
non-exploitation by the class-conditioned test traders. That a larger list reads the other market's
prices is not claimed.

**Richer questions.** A quantity through its mean (the cited mixture representation; one belief
coordinate per declared threshold; lines III and IV with the same proofs; the form at his
information with his expected value). A quantile, by reduction to a yes-or-no question. A question
with finitely many answers: through the declared decisions she faces; the instance of two fair bits.
Several questions and readings: any finite family.

**What an acting adviser changes.** The regret statements need no invariance of the answer. The
payoff statements carry the opportunity term. Line I gains the corollary on her payoff. The form at
his information is confined to actions that do not move the answer. That the merged theorem on
sampled comparisons covers an act is this round's reading of its hypotheses (item 220).

## T3. Deviations from the dispatch, and corrections to it

1. **The dispatch is dated 2026-12-30**; the pass ran on 2026-12-29, and its records carry that date.
2. **"The agent that maximises an expected value over a menu with exploration into a reference
   action"** is not what the corrigibility line's Lean has: its exploration is a deterministic set
   on which any action within a tolerance may be taken, and its agent maximises an abstract
   estimate (T1).
3. **`PROOFS.md`: "unchanged, with the section of the previous version".** The earlier proofs are
   kept as `PROOFS-LAWS.md` and cited there, so that no pointer is into history.
4. **The guard** is kept in the merged form (a weighted sum of positive parts). The dispatch's
   draft, one inequality per coordinate with a common allowance, is its case at tolerance zero.
5. **The second lemma holds in the plain average at a constant rate on the class, not "at a
   vanishing rate" as ruling 1 has her explore.** The page has her rate constant on his
   explorations into the reference and free elsewhere, so that her overall frequency of exploring
   vanishes where his does.
6. **Adopted items b and c replace an adopted item of the second follow-up** (her total regret
   "never guarded alone"). Pressure that moves her to a better act now passes on the default
   coordinate. The decision entry says so.
7. **The dispatch's dictionary row "unexploited forecasts / securities right on average for
   actions actually taken"** is the first lemma; for the pooled Lean form no action need be taken
   infinitely often.
8. **"What the two-inductor notes establish on predictability and influence"**: the statement is
   not in the notes the dispatch names but in the August note dump they cite; it is cited there.
9. **The page's earlier sections on where it parts from informing, how one can test, and the
   one-inductor version** are folded into §§3 and 8; the table of the triple is in §1.
10. **`RELATED.md`** grew to 266 lines.
11. **Web requests** carried titles, authors and generic terms only.

## T4. The record

- `state/rounds.json`: the round's verdict replaced; `depends_on` unchanged.
- `DECISIONS.md`: `2026-12-29--decomposition-theorem-securities-rulings` (the maintainer's
  rulings), `-securities-design` (adopted items a to d, agent-decided, reversible), `-securities-choices`
  (the executor's thirteen choices, agent-decided, reversible).
- Items: 210 to 217, pointers into the page; 215, text; 218, widened (version 2). Filed under the
  dispatch's scope grant (§4 E), `maintainer_order` 233 to 235: **219** (her decision theory),
  **220** (an adviser who acts, and her opportunities), **221** (comparative strengths).
- Root `PROVENANCE.md`: a row. Round directory: `README.md`, `CURRENT.md`, `PROVENANCE.md`,
  `REVIEWS.md` (its opening paragraph).
- Regenerated: `graph/versions.json`, `graph/tasks.md`, `graph/view.md`, `ATTENTION.md`, the handoff
  views under `state/views/`.

## T5. Component verdicts

Nothing is **closed**: no Lean declaration and no checker invocation stands for any statement, and
nothing is registered. **Living notes:** `STATEMENT.md`, `PROOFS.md`, `PROOFS-LAWS.md`, `RELATED.md`,
`COMPANION.md`, `REVIEWS.md`. **Open:** items 210 to 221.

## T6. What the third follow-up does not establish

1. **That the new proofs are correct.** Nobody outside has read `STATEMENT.md` or `PROOFS.md`.
2. **The second lemma's last hypothesis**, from any list of traders; the lemma rests on it, and
   line V rests on the lemma.
3. **The lemma in plain averages at a vanishing rate.**
4. **That the merged theorem on sampled comparisons covers an act.** The claim is a reading of the
   hypotheses of two declarations by a subagent's report and the executor's inspection of their
   statements, not of their proofs.
5. **Coherence of his securities** on a day or in the limit.
6. **Anything about a market's ability to read the other.** The comparative-strengths section is
   stated by families of classes and proves nothing for a constructed pair.
7. **That the carried-over proofs read correctly in the new world** beyond the argument of
   `PROOFS.md` §1, which is short and unread.
8. **That the public sources were read rightly.** They were read by a subagent; the executor
   opened none. No proved optimality statement was found; the absence is of evidence only.
9. **Anything in Lean.**

## T7. New names (all provisional)

Statements: Lemmas 1 to 3; Corollary I1′; Proposition II′; Proposition T. Conditions: (Excl),
(Fam), (Opp), (Pay), (X), (Fix), (N1), (N2). Vocabulary: expected-value security; action value;
belief price; belief coordinate; opportunity; opportunity term; reading on the grid; class her
traders pick out; the two families. Files: `PROOFS-LAWS.md`. Identifiers: items 219 to 221; the
three anchors of T4; the verdict word above. Withdrawn by this pass as names of the page's setting
(kept in `PROOFS-LAWS.md`): report; covered decision; declared selector; (Inv+) as a hypothesis of
Proposition L; (Sep) as a named condition.

## T8. Gates

Run locally with Python 3.13 on `781d5155` with the record and this report staged; the table below was filled in afterwards, the only change to the tree after the runs.

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 88 projects (no Lean file changed; `lake` not called, the Lean build skipped locally) |
| `python3 -m checkers.graph --root .` | OK, 2927 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 245 modern claims, 146 rounds, 233 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (233 items) |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages; 3 bindings verified |
| `python3 tests/dead_pointers.py` | clean over 59 live documents |
| `python3 site/build.py` | built, 4274 paths, 0 unresolved |
| the round's `run.py` | 129 of 129 checks |

The CI checks on the pull request's final head are reported in the pass's final message.

## Outstanding maintainer actions (third follow-up)

None reserved. The merge of the pull request is noted on the pull request. Adopted items b and c
replace an adopted item of the second follow-up; that is recorded as reversible in `DECISIONS.md`
and is not queued.

---

# Fourth follow-up — the core

Dispatch: `PROMPT-followup-4.md`, verbatim. The same round directory, round record and pull request
(#161). From here on "the page" is `STATEMENT.md` as this pass leaves it. A cutting and correcting
pass: no new result, no new setting, no Lean.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT-followup-4.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); no subagent |
| date | 2026-12-30 |

**Verdict: NON-MANIPULATION-AS-A-DECOMPOSITION-THEOREM-ON-PAPER-CUT-TO-A-CORE-FOUR-LINES-FOR-ANY-PRINCIPAL-DEFERENCE-A-CONDITIONAL-PROPOSITION-THE-REST-IN-A-FRONTIER-FILE.**

## U1. What was delivered

**A. `STATEMENT.md`** (299 lines): the core. **B. `PROOFS.md`** (343 lines): one file with a proof of
every statement the page marks as proved here; `PROOFS-LAWS.md` removed. **C. `FRONTIER.md`** (160
lines). **D. `run.py`**: 145 exact checks (128 unchanged; the false check of the instance at a
vanishing rate replaced by three; 14 added). **E.** below.

**The four lines, with their standing.** (I) Theorem I1 (an expected-value objective carries no
incentive to harm a regret iff it is a constant less a non-negative multiple of it) and Theorem I2
(a continuous objective harmless for two independently varying regrets is constant): proofs read by
outside review 78, two clauses corrected since; the corollary on her payoff (an incentive exactly
where the gain to her expected opportunity exceeds a positive loss in her expected regret): restated
here, unread. (II) Proposition II (harm in the long run iff every maximiser is harmful): read by
review 78, corrected since; Proposition II′ (the forecast worsening on sampled actions is the
realised worsening, pooled): read by the third correctness review. (III) Propositions G1 to G3 read
by review 78; G4 read by it, its scope corrected since; the daily statement by construction (merged,
on paper). (IV) Theorems A and B (b) merged (the sampled inequality kernel-checked at sequence
level); B (a) read by the third review; B (c), the payoff form, restated here, unread; Propositions
L and Am read by review 78, corrected since.

**How each repair of the dispatch's §2 reads** is `REVIEWS.md` §6, row by row, with where it is
answered.

**What was cut from the page, and where it went.**

| cut | where it is |
|---|---|
| her market, her action values, her exploration; the lemma on exploration with its instances; her action values against her belief | `FRONTIER.md` §1; the lemma's proof `PROOFS.md` §7 |
| "deference costs nothing" as a fifth line | the page's §6, as a conditional proposition; `PROOFS.md` §7 |
| comparative strengths | `FRONTIER.md` §2; its first clause, corrected, on the page's §6 |
| richer questions; what a narrower family protects; the tail step for countably many coordinates | `FRONTIER.md` §3 |
| coherence on average and in the limit; the coherence target | `FRONTIER.md` §4 |
| the table of what the triple buys; the calibrated corollary; the aggregate clause for a calibrated principal; the reading of the merged theorem for an act | `FRONTIER.md` §5; the rows the page keeps are its §§2, 6 and 7 |
| the dictionary between the two vocabularies | one sentence in `PROOFS.md`, standing paragraph |
| not carried by any of the three files: Proposition II's clause at a positive tolerance; the criterion for an objective of her act alone under Proposition G2; the payoff clause of the proposition on deference and its form for one configuration; the two earlier forms of the pooled instance; the remark that the label rule is sufficient and not the weakest (kept in item 214); the paragraph on how one can test conduct, outcomes and his securities from the record; the comparison with the corrigibility line's Lean; the sentences on mistakes of attention and weighting and on a true statement that sets off an existing mistake (`RELATED.md` §5 keeps the pointers) | the tree at commit `6288a1c7` |

## U2. Deviations from the dispatch, and corrections to it

1. **"This reverses choice 8 of the third follow-up."** No choice 8 of that pass concerns the default
   family: choice 8 of `2026-12-29--decomposition-theorem-securities-choices` defines her action
   value. The default under which pressure toward a better act passed is items 2 and 3 of
   `2026-12-29--decomposition-theorem-securities-design`; the new decision entry names those.
2. **"The lemma needs a rate strictly between 0 and 1."** The instance at rate zero checks out. The
   proof uses only that the rate is positive; at rate one its bound is trivial. The lemma is stated
   for a rate strictly between zero and one, as asked, and the proof says what it uses.
3. **"The instance stands for ε < 1/8."** The round's derivation has it stand for every rate below
   one quarter (two acts: the lemma's allowance is half the rate; her shortfall on the reference
   starts is one eighth at every rate, the uniform act's regret there being equal to hers). The page
   states one quarter; the dispatch's range is inside it.
4. **`PROOFS.md` holds a proof of a statement that is stated in `FRONTIER.md`**, the lemma on
   exploration, because the page's §6 cites it for one of the two routes.
5. **"A result of the previous page is not dropped silently"** (the third follow-up's constraint,
   carried by "as the earlier follow-ups"): the last row of the table in U1 lists what no file
   carries. The page does not list it.
6. **`FRONTIER.md` gives the argument in a line** for statements whose full proofs were in the two
   earlier proofs files and are in none now (what a narrower family protects, the tail step, the
   calibrated corollary, the aggregate clause, the representation for a mean, comparative strengths).
7. **The page sets several paragraphs without a blank line between them** to stay within 300 lines.
8. **The dispatch asks that the three earlier follow-up prompts be read.** Read in this pass: the
   fourth prompt in full; the rulings and adopted items of the third; the scope and constraints of
   the first and of the original; the second not re-read. `COMPANION.md` was read at its pointers
   into the page, not in full.
9. **Item 215 is retitled** ("Deference costs nothing, for an approval whose downside varies in
   severity and for a shutdown decision"): its former title named a fifth line.
10. **One sentence was added to `PROOFS.md` after deliverable B was committed** (what a sample speaks
    for at a later lag) **and one paragraph** (the bound on her regret term by term on the recorded
    reading), both from the earlier proofs; they are in the commit of the record.

## U3. The record

- `state/rounds.json`: the round's verdict replaced; `depends_on` unchanged.
- `DECISIONS.md`: `2026-12-30--decomposition-theorem-core-ruling` (the maintainer's ruling),
  `-core-design` (adopted items a to e, agent-decided, reversible), `-core-choices` (the executor's
  thirteen choices, agent-decided, reversible).
- Items 210 to 221: pointers brought into line; 211, 214 to 216 and 218 to 221 point at
  `FRONTIER.md`; versions raised where a deliverable's text changed (all but 213 and 217). No item
  filed, none closed.
- Round directory: `REVIEWS.md` (§6, the third correctness review; the opening paragraph),
  `README.md`, `CURRENT.md`, `PROVENANCE.md`, `RELATED.md` (pointers and the classification table),
  `COMPANION.md` (pointers). Root `PROVENANCE.md`: a row.
- Regenerated: `graph/versions.json`, `graph/tasks.md`, `graph/view.md`, `ATTENTION.md`, the handoff
  views under `state/views/`.

## U4. Component verdicts

Nothing is **closed**: no Lean declaration and no checker invocation stands for any statement, and
nothing is registered. **Living notes:** `STATEMENT.md`, `PROOFS.md`, `FRONTIER.md`, `RELATED.md`,
`COMPANION.md`, `REVIEWS.md`. **Open:** items 210 to 221.

## U5. What the fourth follow-up does not establish

1. **That the page is correct as it stands.** No outside review has read it. The statements changed
   in substance since any review, or read by none: the default family and the requirement (Obs)
   (§2); the corollary on her payoff; the sentence that an incentive is existential; Theorem B (c);
   Proposition Inv in both forms; everything in §6 (Proposition V, the routes, the lemma from the
   weaker form of its hypothesis, what her market corrects, the pooled instance for an exploring
   principal); and the corrections made after review 78 to Theorem I1's fixed-prior clause, Theorem
   I2's third domain and "Hence", Propositions II, G4, L and Am.
2. **That the repairs are the review's.** They are the dispatch's statement of them, each re-derived
   by the executor; the review's text was not seen.
3. **That each proof marked as read by a review reads as that review saw it.** The proofs were
   re-worded from reports and messages to prices and actions by the executor; the claim "no change
   of substance" is the executor's.
4. **Anything about her.** The proposition on deference rests on a hypothesis about her that neither
   route derives.
5. **Coherence of his securities** on any day, which line I (said of his market), G3 and G4 ask.
6. **That the merged theorem on sampled comparisons covers an act**, beyond the reading of two
   declarations' statements.
7. **That the execution gap as a default coordinate is the right default.** It is an adopted item;
   its charge depends on when her price is read, and the page says so.
8. **Anything in Lean.**

## U6. New names (all provisional)

Statements: Proposition V (the conditional proposition on deference). Conditions: (Obs); (Her) with
its allowance; (N2′). Marks: [78], [3], the dagger. Files: `FRONTIER.md`. Identifiers: the three
anchors of U3; the verdict word above. No longer names of the page: line V and Theorem V; Lemma 3;
Proposition T; (Inv+); (Pub) and (Her) as rows of the table of conditions; `PROOFS-LAWS.md`.

## U7. Gates

Run locally with Python 3.13 on `031608b8` with the record and this report staged; the table below was filled in afterwards, the only change to the tree after the runs.

| gate | result |
|---|---|
| `python3 tests/run.py` | ALL GREEN, 88 projects (no Lean file changed; `lake` not called, the Lean build skipped locally) |
| `python3 -m checkers.graph --root .` | OK, 2927 nodes, 2687 events |
| `python3 -m checkers.workspace_state --check` | valid: 245 modern claims, 146 rounds, 233 priorities |
| `python3 -m checkers.attention_render --check` | the committed file equals the render (233 items) |
| `python3 -m checkers.wiki_state_bindings` | clean over 35 pages; 3 bindings verified |
| `python3 tests/dead_pointers.py` | clean over 59 live documents |
| `python3 site/build.py` | built, 4277 paths, 0 unresolved |
| the round's `run.py` | 145 of 145 checks |

The CI checks on the pull request's final head are reported in the pass's final message.

## Outstanding maintainer actions (fourth follow-up)

None reserved. The merge of the pull request is noted on the pull request. Adopted item c replaces
an adopted item of the third follow-up; that is recorded as reversible in `DECISIONS.md` and is not
queued.
