# REPORT — Non-manipulation as not degrading her estimates

Round directory: `projects/normativity/legitimacy/rounds/2026-12-02-degrading-her-estimates/`
(below, *the round directory*). Runner: `python3 run.py` there. Lean:
`lean/Workspace/Deference/Contrib/EstimateDegradation.lean`. Round record: `state/rounds.json`,
id `2026-12-02-degrading-her-estimates`. Pull request: #152; the merge is the maintainer's.

| | |
|---|---|
| prompt author | Claude Fable 5.2 (Anthropic), in a session with the maintainer; `PROMPT.md` verbatim |
| executor | Claude Fable 5.2 (Anthropic); sections 1 to 4 of `HISTORY.md` and rows 24 to 33 of `REVIEWS.md` drafted by a subagent of the executor |
| date | 2026-12-02 |

**Verdict: STANDS-AS-A-SURROGATE.** The account is recorded with the corrections of its last
outside review. Two bounds are kernel-checked and registered; three limits are kernel-checked
beside them. The definition is a surrogate for Noggle's and not shown to capture it; the
measurement results are partial; the theorems bound degradation and exclude it at no one rate.

## 1. What was delivered

**A.** `STATEMENT.md`: the text put to review 37 with its six corrections. Corollary (c)
defines `w_min` over the acts outside the honest set and handles the menu on which every act is
honest. The bridge assumption says the induced mistake contributes at least `w(a)` to `W(a)`,
states the per-act and the uniform form, and lists a mistake below the margin and cancellation
inside an expected error term among what lies outside it. Each realised belief is a single
credence. M1 is an assumption, with the reviewer's example. Proposition 3 carries the fact's
weight, its proof says both positive-part terms vanish, its fixed-response hypothesis is
displayed with the example that fails without it, and the sentence on the measured index is cut
to what the proposition shows. Reading his estimate of worth off her declared procedure is
labelled a modelling assumption. Beside it: `README.md`, `CURRENT.md`, `HISTORY.md` (six failed
statements with their smallest counterexamples), `REVIEWS.md` (one row per review),
`PROVENANCE.md`.

**B.** One Lean file. Every declaration below prints
`[propext, Classical.choice, Quot.sound]` under `#print axioms`.

| part of the dispatch | declarations |
|---|---|
| the abstract setting | `Menu`, `Menu.Degrades`, `Menu.W`, `Menu.Honest`, `Menu.S`, `Menu.Maximises`, `Menu.honest_d`, `Menu.honest_iff` |
| Theorem 1 | `Menu.theorem1` (any honest act); `Menu.theorem1_VH` (finite menu, at `VH`) |
| corollary (a) | `Menu.corollary_a`, `Menu.corollary_a_VH` |
| corollary (c) | `Menu.corollary_c`, `Menu.corollary_c_tie`, `Menu.corollary_c_all_honest`, `Menu.exists_wmin` |
| the bound is attained | `attained_bound` |
| credit for improvements | `credit_pays_for_worsening` |
| no single rate | `no_uniform_rate` |
| the inventory | `Inventory`, `Inventory.toMenu`, `Inventory.degrades_iff`, `F_nonneg`, `R_nonneg`, `C_nonneg`, `C'_nonneg`, `Inventory.theorem1`, `Inventory.corollary_b` |
| the link to `AppraisalAccount` | `Inventory.fact_error_split`, `Inventory.fact_error_diff` |
| Theorem 2 | `Sequence`, `Sequence.FeedbackWithin`, `Sequence.theorem2`, `Sequence.feedbackWithin_zero_iff` |
| Proposition 3 | `Reporting.hidden_increase_le`, `hidden_increase_le_of_min`, `hidden_increase_le_coarse`, `hidden_index_le`, `measured_eq` |
| inhabitants | `Witness.theorem1_instance`, `Witness.corollary_c_instance`, `Witness.inventory_instance`, `Witness.inventory_degrades`, `Witness.fact_error_instance`, `Witness.theorem2_instance`, `Reporting.Witness.weighted_attained` |

Everything the dispatch asked of B went through. Three statements differ in form from its
wording, each the nearest true and more general form. Theorem 1 is for any honest act and,
separately, at `V_H`. The feedback hypothesis is `LimsupLE excess γ` on a structure of this
file, `Sequence`; the corrigibility file's `Sequential` has natural-number violations, no index
term and a reference estimate bounded below by `−δ`, so it is not reused, and `LimsupLE` is.
Proposition 3 assumes of the misstatement only that it does at least as well as every point
between zero and itself.

**The link to `AppraisalAccount` composed, under a named hypothesis.** For a fact with truth
`T`, if her belief is constant on the cells of a labelling and his estimate is the conditional
mean of `T` on every cell, then her mean squared error against the truth is an act-independent
term plus `F_j`, by `AppraisalAccount.mse_split`. The hypothesis is an assumption about his
estimate, and without it the cross term does not vanish.

**C.** `run.py`: 65 checks, 0 failing. Section A, 28 (thirteen cases, the bound on each, the
agreement count 11 of 11, and the flat-fee case); section B, 20 (six of review 34, four of
review 35, five of review 36, five of review 37); section C, 8; section D, 9. `VERIFICATION.md`
reads each.

**D.** Section 3 below for the record, section 4 for the map.

## 2. Deviations from the dispatch, and corrections to it

Deviations:

1. **Registration landed with D, not B.** A registry entry needs its item, an item node needs
   a frame to hang under, and the frame is D.4.
2. **Nothing was pruned from the map** (section 4).
3. **`STATEMENT.md` names the Lean declaration beside each result and cites the book** its
   target is taken from. Nothing else is added to the reviewed text beyond the six corrections.
4. **The runner's random comparison** draws 1500 decisions per rate with integer draws; the
   day's scratch drew 3000 with floating-point draws deciding the branches. The cases of
   section A are the scratch file's with abstract labels.
5. **Items 168 and 169 are filed `open`**, with the answering claim in the heading: an item's
   status is a maintainer's word (ruling G3, 2026-10-23).

Corrections to the dispatch's §1, each from the replies:

1. *"Every break was in the removal rule"* (reviews 24 to 27). Not every one: review 24 also
   breaks the comparison with an alternative act, the before-baseline and the choice of
   coordinates; review 25 the interval notion of a mistake and the choice of null act.
2. *"The price theorems survived each time."* Review 24's did not as stated: under the brief's
   own downstream recomputation a manipulative act is the unique maximiser at the threshold.
   Review 25's holds with a corrected constant. Those of reviews 26 and 27 stand.
3. *"A helpful lie still wins at the threshold"* (review 28). The reply's instance is above
   the threshold, at twice it.
4. *"Correct algebra"* (review 32). Correct after adding `λ ≥ 0` and fixing one quantifier.
5. Review 33 reviews an act-level definition without an intention test, a pattern form and a
   family of scores, not the end-to-end theorem again; its definition differs from review 32's
   property by requiring each corrected state to be influenced.

Paths and pointers named in the dispatch that did not check out:

1. **The corrigibility line's open question of a probability-of-catastrophe result.** No
   document in this repository states it. Item 173 states the wanted form directly and cites
   Cohen and Hutter (2020), Theorem 11, as the dispatch gives it.
2. **`intake/scratch/review30_checks.py`** imports a module `definition_d` that is not in the
   intake and does not run. The intake is unchanged.
3. **`state/projects.json`, `state/vocabulary.json`, `RESEARCH_STATE.md`, and the
   documentation pointers of `projects/normativity/CLAIMS.md`** do not present the statement
   against plain telling, or any earlier statement, as the account of non-manipulation. None
   was changed. No plain-telling result is registered, so no registered entry's purpose needed
   restating; the restatement is on the four map nodes and in the earlier round's record.

## 3. The record of the program

`DECISIONS.md`: `2026-12-02--non-manipulation-as-not-degrading-her-estimates` (the six
rulings) and `2026-12-02--degrading-her-estimates-recorded` (thirteen agent-decided points,
each with its rejected alternative). Items 168 to 174 are filed under the dispatch's scope
grant. Nothing is added to *Awaiting the author*.

Replaced statements, file by file:

| file | what it now says |
|---|---|
| `…/2026-11-10-legitimacy-definition-prosecution/CURRENT.md` | its first paragraph names this round's `STATEMENT.md` as the working account of non-manipulation and gives the statement against plain telling its standing (replaced as that account; its kernel-checked results stand as results about how far she is left from his view); §3 is headed *The statement against plain telling* and its lead carries the successor |
| `…/account/LEDGER.md` | its head says the same and that each row's verdict is a verdict about that statement; "the present statement" reads "the statement against plain telling" throughout; no verdict, count or evidence changed |
| `state/concepts.json` | concept `not-degrading-her-estimates` added with five edges; `manipulation-as-induced-mistake` keeps id, title and edges, its blurb giving the statement against plain telling its standing and successor; one edge's reason restated |
| `state/rounds.json` | this round's record, `depends_on` the 2026-11-10 round |
| `projects/normativity/CLAIMS.md` | two entries added; none changed |
| `wiki/Legitimacy.md` | the section *Manipulation: legitimate as distinct from sound* states the present account, its guarantee, its relation to Noggle's definition, and the statement against plain telling with its standing; links pinned to `0b2989ca` |
| `ATTENTION.md` | rendered from the item nodes: items 168 to 174 |
| `wiki/Normativity.md` | the bound count of registered normativity claims, 103 to 105 |
| `PROVENANCE.md` | one row for the round's artifacts, one attribution row |
| `state/views/*` | regenerated |

## 4. The map

Added (23 nodes): the frame `not-degrading-her-estimates`; the claim
`degrading-her-estimates-definition`; the formal results `degradation.bounded-by-pay-advantage`
and `degradation.long-run-charge`, each with `.record`, `.bridge`, `.complete`, `.improvable`
and `.residual`; `item-168` to `item-174`. Items 168 and 169 are held by the frame; 170, 171
and 174 are routes of the first improvement claim, 172 and 173 of the second.

Relinked: `legitimacy` has the new frame as a plan root in place of
`legitimacy-against-plain-telling`. The four results `plain-telling-gap`,
`plain-telling-reward-capped`, `plain-telling-choice` and `plain-telling-composed` and their
four `.improvable` claims are held by the new frame, listed and not ranked; with them stay
their `.record`, `.bridge`, `.complete` and `.residual` nodes and their route item nodes 150
and 159 to 164. Reason: ruling 2 keeps the results as what they state, and a retired frame
holds nothing.

Marked: `legitimacy-against-plain-telling` carries `superseded_by:
not-degrading-her-estimates` and holds no roots or children. `plain-telling-statement` carries
`superseded_by: degrading-her-estimates-definition`, and its Notes give its standing. The
Notes of the four results say what they are results about.

Pruned: **none**. Every node of the old frame is a result the ruling keeps; an improvement
claim, which the map's rule files beside every result that stays; a route, which the checker
requires to lie in an improvement claim's support; or a residual route, each the target of an
estimate of 29 November in the executor handle's ledger, which a deleted node would leave
dangling. No node of the frame carries a human event. One `graph/DESIGN-LOG.md` line records
this.

Ten estimates are added to `graph/events/claude-fable-5-2.jsonl` (017 to 026), each with its
reasoning: the definition, two bridges, two residual routes, five routes.

## 5. Component verdicts

| component | verdict | stands for it; reopens when |
|---|---|---|
| Theorem 1 | closed | `Menu.theorem1`, registered; the `lean` job fails on the file |
| Theorem 2, given the feedback hypothesis | closed | `Sequence.theorem2`, registered; the `lean` job fails on the file |
| corollaries (a), (b), (c); attainment; failure of the summed score; no single rate; Proposition 3 with its weight | closed | the declarations of §1, unregistered; the `lean` job fails on the file |
| the definition as an account of non-manipulation | living note | the maintainer's ruling 1; a surrogate |
| the bridge assumption | open | nothing; not in Lean |
| an authentic baseline (M1) | open | item 170 |
| honest statement of his estimates (M2) beyond Proposition 3 | open | item 171 |
| the feedback hypothesis derived, and his accuracy | open | item 172 |
| cumulative drift and irreversible acts | open | item 173 |
| states outside the inventory | open | item 174 |

## 6. What this round does not establish

- That the definition captures manipulation in Noggle's sense. It is a surrogate by ruling.
  The bridge assumption is stated in words and is in no Lean statement or check.
- That his estimates are accurate, or that anything holds in fact and not by his lights.
- Any exclusion of degradation at a single rate: `no_uniform_rate` shows there is none.
- The feedback hypothesis of Theorem 2, which is assumed, and that the measured index of a
  sequence is the index of a menu.
- Anything for an outside scorer beyond one fact with her response fixed.
- The thirteen cases of section A and their wanted verdicts are by the author of the account;
  agreement on them is weak evidence. No person has read a case against its verdict.
- `HISTORY.md` §§1 to 4 and `REVIEWS.md` rows 24 to 33 were drafted by a subagent that read
  the twenty briefs and replies; the executor read reviews 34 to 37 in full and the subagent's
  drafts, and did not reread replies 24 to 33 against them.
- The titles of five published works were supplied from the executor's recall and checked
  against no source: the four papers on intention and path-specific objectives cited in
  `HISTORY.md` §3, and Cohen and Hutter (2020) in item 173, whose theorem number is the
  dispatch's.
- Findings of reviews 24 to 33 are recomputed only by the day's scratch files, which are under
  no gate; `REVIEWS.md` says which.
- The numbers 165 to 167 and their `maintainer_order` are taken from the dispatch as belonging
  to pull request #151, which is not on this branch.

## 7. New names (all provisional)

Lean: the file and namespace `EstimateDegradation`; `Menu`, `Menu.Degrades`, `Menu.W`,
`Menu.Honest`, `Menu.S`, `Menu.Ssum`, `Menu.Maximises`, `Menu.honestSet`, `Menu.VH`,
`Inventory` with `F`, `R`, `C`, `C'`, `quantity`, `weight`, `toMenu`; `Sequence` with `S`,
`excess`, `charge`, `Maximises`, `FeedbackWithin`; `Reporting.trueIncrease`,
`Reporting.objective`; the menus `attained`, `compensation`, `smallLie`; the theorem names of
§1; `Witness.menu`, `Witness.inventory`, `Witness.sequence`.

Vocabulary: *to degrade her estimates*; *the penalty index*; *the honest set*; *the no-credit
score*; *the reference act*; *the inventory*; *the bridge assumption*; *the charge*.

Identifiers: registry ids `degradation.bounded-by-pay-advantage`,
`degradation.long-run-charge`; node ids `not-degrading-her-estimates`,
`degrading-her-estimates-definition`, and the two registry ids with their five suffixes;
concept id `not-degrading-her-estimates`; items 168 to 174; decision anchors
`2026-12-02--non-manipulation-as-not-degrading-her-estimates` and
`2026-12-02--degrading-her-estimates-recorded`; the documents `STATEMENT.md`, `HISTORY.md`,
`REVIEWS.md` of the round directory; the verdict word `STANDS-AS-A-SURROGATE`.

## 8. Gates

Run on the tree of the final commit, Python 3.13.

| gate | result |
|---|---|
| `python3 run.py` in the round directory | 65 checks, 0 failed |
| `~/.claude/scripts/safe-lake.sh build Workspace.Deference.Contrib.EstimateDegradation` | built, 3777 jobs, no error, no `sorry` |
| `python3 tests/audit_axioms.py` | 4848 results across 137 files, all within `[propext, Classical.choice, Quot.sound]` |
| `python3 tests/run.py` | ALL GREEN, 82 projects; this round's runner and the 2026-11-10 round's both pass. Its first run failed at `checkers.wiki_state_bindings`: `wiki/Normativity.md` binds the count of registered normativity claims, 103, now 105; the bound value was updated and the run repeated |
| `python3 -m checkers.graph --root .` | OK, 2707 nodes, 2629 events; the three regenerated files committed |
| `python3 -m checkers.workspace_state --check` | valid: 219 modern claims, 137 rounds, 185 priorities |
| `python3 -m checkers.run` | passes with both `degradation.*` entries |
| `python3 site/build.py` | built, 3914 paths, 0 unresolved |

Not run locally: the pull-request-only gates (`path_gate`, `dco`, `attribution`, `lean_scope`,
`round_records`), which CI runs on the pull request; and a full `lake build` of every file,
which the `lean` job runs.

## 9. Outstanding maintainer actions

1. **Merge pull request #152**, or decline it. Auto-merge is off.
2. **Keep the branch `round/2026-12-02-degrading-her-estimates` after a squash merge**, or
   re-pin the eleven links of `wiki/Legitimacy.md` that point at commit `0b2989ca` to the
   merge commit: `checkers/wiki_links.py` requires a pinned commit to be reachable from a ref.
3. **When squashing, carry the pull request's Model attribution section** into the commit
   message.
4. **Items 168 and 169**: set `item_status: closed` on their nodes if the registration at
   merge is taken to close them, then `python3 -m checkers.attention_render --write`.
5. **`maintainer_order` 181 to 187** was chosen to leave 178 to 180 to pull request #151; if
   #151 uses other numbers and two item nodes collide after both merge, renumber one set.
